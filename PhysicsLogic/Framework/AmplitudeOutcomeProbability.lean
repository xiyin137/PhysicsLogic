import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.ProbabilityRoles
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic

/-!
# Amplitude-Derived Outcome Probability

Born 1926 and Kennard 1927 independently use the same narrow technical
inference. A selected physical state has an admissible amplitude associated
with it in a selected representation and declared regime. A paper-local
calculation derives a selected weight from that amplitude for a selected
outcome. A separate paper-local interpretation bridge identifies the
calculated weight as the probability of that outcome.

The neutral shared inference does not require complex amplitudes, norms,
squaring, normalization, scattering, exact measurement, objective chance,
ensemble frequency, or ontic indeterminism. Separate source-valued witnesses
below instantiate Born's and Kennard's actual formulas without adding those
paper-specific assumptions to the common inference contract.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.ProbabilityRoles
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uDescription uSystem uState uRepresentation uAmplitude uOutcome uWeight
  uRegime uTheory uWorld uBasis uDerivation

/--
The proof-free selected amplitude setup used by the ordinary shared
explanation. It contains neither a calculated weight nor a probability
assignment.
-/
structure AmplitudeProbabilityConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Representation : Type uRepresentation)
    (Amplitude : Type uAmplitude)
    (Outcome : Type uOutcome)
    (Regime : Type uRegime) where
  description : Description
  system : System
  state : State
  representation : Representation
  amplitude : Amplitude
  outcome : Outcome
  regime : Regime
  validAt : Description -> Regime -> Prop
  stateSelectedAt : State -> Description -> System -> Regime -> Prop
  representationSelectedAt :
    Representation -> Description -> System -> Regime -> Prop
  outcomeSelectedAt : Outcome -> System -> Regime -> Prop
  amplitudeForStateAt :
    Amplitude -> State -> Representation -> Regime -> Prop
  amplitudeAdmissibleAt :
    Amplitude -> Representation -> Regime -> Prop

/--
The selected amplitude setup together with a typed paper-local derivation.
The constraint contains neither a calculated weight nor a probability
assignment; `derivationObtains` requires separate source evidence.
-/
structure AmplitudeProbabilitySourceConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Representation : Type uRepresentation)
    (Amplitude : Type uAmplitude)
    (Outcome : Type uOutcome)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  description : Description
  system : System
  state : State
  representation : Representation
  amplitude : Amplitude
  outcome : Outcome
  regime : Regime
  validAt : Description -> Regime -> Prop
  stateSelectedAt : State -> Description -> System -> Regime -> Prop
  representationSelectedAt :
    Representation -> Description -> System -> Regime -> Prop
  outcomeSelectedAt : Outcome -> System -> Regime -> Prop
  amplitudeForStateAt :
    Amplitude -> State -> Representation -> Regime -> Prop
  amplitudeAdmissibleAt :
    Amplitude -> Representation -> Regime -> Prop
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The calculated weight and its probability interpretation, kept distinct from
the source-side amplitude setup and derivation that explain them.
-/
structure AssignedOutcomeProbabilityPhenomenon
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Representation : Type uRepresentation)
    (Amplitude : Type uAmplitude)
    (Outcome : Type uOutcome)
    (Weight : Type uWeight)
    (Regime : Type uRegime) where
  description : Description
  system : System
  state : State
  representation : Representation
  amplitude : Amplitude
  outcome : Outcome
  weight : Weight
  regime : Regime
  weightCalculatedFromAmplitudeAt :
    Weight -> Amplitude -> Outcome -> State -> Representation ->
      Regime -> Prop
  weightRepresentsOutcomeProbabilityAt :
    Weight -> Outcome -> State -> Description -> System -> Regime -> Prop

/-- Exact proof-free data used by one selected amplitude-probability route. -/
structure AmplitudeOutcomeProbabilityModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Representation : Type uRepresentation)
    (Amplitude : Type uAmplitude)
    (Outcome : Type uOutcome)
    (Weight : Type uWeight)
    (Regime : Type uRegime) where
  description : Description
  system : System
  state : State
  representation : Representation
  amplitude : Amplitude
  outcome : Outcome
  weight : Weight
  regime : Regime
  validAt : Description -> Regime -> Prop
  stateSelectedAt : State -> Description -> System -> Regime -> Prop
  representationSelectedAt :
    Representation -> Description -> System -> Regime -> Prop
  outcomeSelectedAt : Outcome -> System -> Regime -> Prop
  amplitudeForStateAt :
    Amplitude -> State -> Representation -> Regime -> Prop
  amplitudeAdmissibleAt :
    Amplitude -> Representation -> Regime -> Prop
  weightCalculatedFromAmplitudeAt :
    Weight -> Amplitude -> Outcome -> State -> Representation ->
      Regime -> Prop
  weightRepresentsOutcomeProbabilityAt :
    Weight -> Outcome -> State -> Description -> System -> Regime -> Prop

namespace AmplitudeOutcomeProbabilityModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {State : Type uState}
  {Representation : Type uRepresentation}
  {Amplitude : Type uAmplitude}
  {Outcome : Type uOutcome}
  {Weight : Type uWeight}
  {Regime : Type uRegime}

/--
The complete inhabited amplitude-to-probability route, stated directly at one
model instead of through implication-valued calculation and interpretation
contracts.

The proposition keeps the valid selected-state setup, selected representation
and outcome, admissible amplitude, calculated weight, and interpreted outcome
probability together at the same physical indices. It does not identify the
meaning of amplitudes, weights, or observations across papers.
-/
def NonvacuousAmplitudeOutcomeProbabilityAt
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.stateSelectedAt
      model.state model.description model.system model.regime ∧
      model.representationSelectedAt
        model.representation model.description model.system model.regime ∧
        model.outcomeSelectedAt model.outcome model.system model.regime ∧
          model.amplitudeForStateAt
            model.amplitude model.state model.representation model.regime ∧
            model.amplitudeAdmissibleAt
              model.amplitude model.representation model.regime ∧
              model.weightCalculatedFromAmplitudeAt
                model.weight model.amplitude model.outcome model.state
                  model.representation model.regime ∧
                model.weightRepresentsOutcomeProbabilityAt
                  model.weight model.outcome model.state model.description
                    model.system model.regime

/-- The ordinary source-side setup selected by one calculation model. -/
def selectedAmplitudeProbabilityConstraint
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) :
    AmplitudeProbabilityConstraint
      Description System State Representation Amplitude Outcome Regime where
  description := model.description
  system := model.system
  state := model.state
  representation := model.representation
  amplitude := model.amplitude
  outcome := model.outcome
  regime := model.regime
  validAt := model.validAt
  stateSelectedAt := model.stateSelectedAt
  representationSelectedAt := model.representationSelectedAt
  outcomeSelectedAt := model.outcomeSelectedAt
  amplitudeForStateAt := model.amplitudeForStateAt
  amplitudeAdmissibleAt := model.amplitudeAdmissibleAt

/-- The source-side setup and derivation selected by one calculation model. -/
def selectedAmplitudeProbabilitySourceConstraint
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    AmplitudeProbabilitySourceConstraint
      Description System State Representation Amplitude Outcome Regime
        Derivation where
  description := model.description
  system := model.system
  state := model.state
  representation := model.representation
  amplitude := model.amplitude
  outcome := model.outcome
  regime := model.regime
  validAt := model.validAt
  stateSelectedAt := model.stateSelectedAt
  representationSelectedAt := model.representationSelectedAt
  outcomeSelectedAt := model.outcomeSelectedAt
  amplitudeForStateAt := model.amplitudeForStateAt
  amplitudeAdmissibleAt := model.amplitudeAdmissibleAt
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The output-side calculated and interpreted probability phenomenon. -/
def selectedAssignedOutcomeProbabilityPhenomenon
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) :
    AssignedOutcomeProbabilityPhenomenon
      Description System State Representation Amplitude Outcome Weight
        Regime where
  description := model.description
  system := model.system
  state := model.state
  representation := model.representation
  amplitude := model.amplitude
  outcome := model.outcome
  weight := model.weight
  regime := model.regime
  weightCalculatedFromAmplitudeAt :=
    model.weightCalculatedFromAmplitudeAt
  weightRepresentsOutcomeProbabilityAt :=
    model.weightRepresentsOutcomeProbabilityAt

/-- Direct occurrence of the selected calculated probability assignment. -/
def SelectedAssignedOutcomeProbabilityPhenomenonAt
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) : Prop :=
  model.weightCalculatedFromAmplitudeAt
      model.weight model.amplitude model.outcome model.state
        model.representation model.regime ∧
    model.weightRepresentsOutcomeProbabilityAt
      model.weight model.outcome model.state model.description
        model.system model.regime

/--
Classify one technically assigned outcome probability as a predictive
probability only through an explicit paper-local role bridge. The assignment
itself does not imply objective chance, ensemble probability, or observed
frequency.
-/
theorem assigned_outcome_probability_with_predictive_role_realizes_predictive_probability
    {Basis : Type uBasis}
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime)
    (predictiveRole :
      PredictiveProbabilityContext Basis Outcome Weight Regime)
    (basis : Basis)
    (assigned :
      model.weightRepresentsOutcomeProbabilityAt
        model.weight model.outcome model.state model.description
          model.system model.regime)
    (roleBridge :
      model.weightRepresentsOutcomeProbabilityAt
          model.weight model.outcome model.state model.description
            model.system model.regime ->
        predictiveRole.predictiveProbability
          basis model.outcome model.weight model.regime) :
    predictiveRole.predictiveProbability
      basis model.outcome model.weight model.regime :=
  roleBridge assigned

end AmplitudeOutcomeProbabilityModel

structure AmplitudeOutcomeProbabilityTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Representation : Type uRepresentation)
    (Amplitude : Type uAmplitude)
    (Outcome : Type uOutcome)
    (Weight : Type uWeight)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    AmplitudeOutcomeProbabilityModel
      Description System State Representation Amplitude Outcome Weight Regime

structure AmplitudeOutcomeProbabilityWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Representation : Type uRepresentation)
    (Amplitude : Type uAmplitude)
    (Outcome : Type uOutcome)
    (Weight : Type uWeight)
    (Regime : Type uRegime) where
  world : World
  model :
    AmplitudeOutcomeProbabilityModel
      Description System State Representation Amplitude Outcome Weight Regime

inductive AmplitudeOutcomeProbabilityClaim where
  | selectedAmplitudeOutcomeSemantics
  | validDescription
  | selectedState
  | selectedRepresentation
  | selectedOutcome
  | amplitudeForState
  | admissibleAmplitude
  | amplitudeWeightCalculation
  | calculatedWeight
  | probabilityInterpretationBridge
  | assignedOutcomeProbability
  | routeApplicable
  | establishedAmplitudeOutcomeProbability
deriving DecidableEq, Repr

structure AmplitudeOutcomeProbabilityInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Representation : Type uRepresentation)
    (Amplitude : Type uAmplitude)
    (Outcome : Type uOutcome)
    (Weight : Type uWeight)
    (Regime : Type uRegime) where
  theoryUsesAmplitudeOutcomeModel :
    Theory ->
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime -> Prop
  amplitudeOutcomeModelRepresentsWorld :
    AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      AmplitudeOutcomeProbabilityModel
          Description System State Representation Amplitude Outcome Weight
            Regime ->
        AmplitudeOutcomeProbabilityClaim -> Prop
  physicalClaim :
    World ->
      AmplitudeOutcomeProbabilityModel
          Description System State Representation Amplitude Outcome Weight
            Regime ->
        AmplitudeOutcomeProbabilityClaim -> Prop

/-- Paper-local relation families together with one exact selection. -/
structure AmplitudeOutcomeProbabilityContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Representation : Type uRepresentation)
    (Amplitude : Type uAmplitude)
    (Outcome : Type uOutcome)
    (Weight : Type uWeight)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedState : State
  selectedRepresentation : Representation
  selectedAmplitude : Amplitude
  selectedOutcome : Outcome
  selectedWeight : Weight
  selectedRegime : Regime
  validAt : Description -> Regime -> Prop
  stateSelectedAt : State -> Description -> System -> Regime -> Prop
  representationSelectedAt :
    Representation -> Description -> System -> Regime -> Prop
  outcomeSelectedAt : Outcome -> System -> Regime -> Prop
  amplitudeForStateAt :
    Amplitude -> State -> Representation -> Regime -> Prop
  amplitudeAdmissibleAt :
    Amplitude -> Representation -> Regime -> Prop
  weightCalculatedFromAmplitudeAt :
    Weight -> Amplitude -> Outcome -> State -> Representation ->
      Regime -> Prop
  weightRepresentsOutcomeProbabilityAt :
    Weight -> Outcome -> State -> Description -> System -> Regime -> Prop

namespace AmplitudeOutcomeProbabilityContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {State : Type uState}
  {Representation : Type uRepresentation}
  {Amplitude : Type uAmplitude}
  {Outcome : Type uOutcome}
  {Weight : Type uWeight}
  {Regime : Type uRegime}
  (context :
    AmplitudeOutcomeProbabilityContext
      Description System State Representation Amplitude Outcome Weight Regime)

def modelAt :
    AmplitudeOutcomeProbabilityModel
      Description System State Representation Amplitude Outcome Weight Regime where
  description := context.selectedDescription
  system := context.selectedSystem
  state := context.selectedState
  representation := context.selectedRepresentation
  amplitude := context.selectedAmplitude
  outcome := context.selectedOutcome
  weight := context.selectedWeight
  regime := context.selectedRegime
  validAt := context.validAt
  stateSelectedAt := context.stateSelectedAt
  representationSelectedAt := context.representationSelectedAt
  outcomeSelectedAt := context.outcomeSelectedAt
  amplitudeForStateAt := context.amplitudeForStateAt
  amplitudeAdmissibleAt := context.amplitudeAdmissibleAt
  weightCalculatedFromAmplitudeAt :=
    context.weightCalculatedFromAmplitudeAt
  weightRepresentsOutcomeProbabilityAt :=
    context.weightRepresentsOutcomeProbabilityAt

def SelectedAmplitudeOutcomeSemanticsAt
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) : Prop :=
  model = context.modelAt

def SelectedAmplitudeOutcomeSetupAt
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) : Prop :=
  context.SelectedAmplitudeOutcomeSemanticsAt model ∧
    model.validAt model.description model.regime ∧
      model.stateSelectedAt
        model.state model.description model.system model.regime ∧
      model.representationSelectedAt
        model.representation model.description model.system model.regime ∧
      model.outcomeSelectedAt model.outcome model.system model.regime ∧
      model.amplitudeForStateAt
        model.amplitude model.state model.representation model.regime ∧
      model.amplitudeAdmissibleAt
        model.amplitude model.representation model.regime

def AmplitudeWeightCalculationAt
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) : Prop :=
  context.SelectedAmplitudeOutcomeSetupAt model ->
    model.weightCalculatedFromAmplitudeAt
      model.weight model.amplitude model.outcome model.state
        model.representation model.regime

def ProbabilityInterpretationBridgeAt
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) : Prop :=
  context.SelectedAmplitudeOutcomeSetupAt model ->
    model.weightCalculatedFromAmplitudeAt
        model.weight model.amplitude model.outcome model.state
          model.representation model.regime ->
      model.weightRepresentsOutcomeProbabilityAt
        model.weight model.outcome model.state model.description
          model.system model.regime

def AmplitudeOutcomeProbabilityRouteApplicableAt
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) : Prop :=
  context.SelectedAmplitudeOutcomeSetupAt model ∧
    context.AmplitudeWeightCalculationAt model ∧
      context.ProbabilityInterpretationBridgeAt model

/-!
The ordinary explanation records only the repeated physical dependency: an
exact amplitude setup yields a calculated weight, which a separate bridge
interprets as the probability of the selected outcome. The source-sensitive
refinement additionally requires one independently realized paper-local
derivation. Born's scattering-asymptotic route and Kennard's
transformation/exact-observation route remain distinct paper tokens.
-/
def toStructuralExplanationContext
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) :
    StructuralExplanationContext
      (AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime)
      (AmplitudeProbabilityConstraint
        Description System State Representation Amplitude Outcome Regime)
      (AssignedOutcomeProbabilityPhenomenon
        Description System State Representation Amplitude Outcome Weight
          Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedAmplitudeProbabilityConstraint ∧
        regime = model.regime ∧
          context.SelectedAmplitudeOutcomeSemanticsAt candidate ∧
            context.AmplitudeOutcomeProbabilityRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedAssignedOutcomeProbabilityPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedAssignedOutcomeProbabilityPhenomenonAt

/-- The complete raw route structurally explains the selected assignment. -/
def DirectStructuralAmplitudeOutcomeProbabilityExplanationAt
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedAssignedOutcomeProbabilityPhenomenon model.regime

def toSourceSensitiveStructuralExplanationContext
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime)
      (AmplitudeProbabilitySourceConstraint
        Description System State Representation Amplitude Outcome Regime
          Derivation)
      (AssignedOutcomeProbabilityPhenomenon
        Description System State Representation Amplitude Outcome Weight
          Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedAmplitudeProbabilitySourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedAmplitudeProbabilityConstraint regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
The selected paper-local derivation and complete shared route structurally
explain the selected calculated and interpreted probability assignment.
-/
def DirectSourceStructuralAmplitudeOutcomeProbabilityExplanationAt
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedAssignedOutcomeProbabilityPhenomenon model.regime

def EstablishedAmplitudeOutcomeProbabilityAt
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) : Prop :=
  context.SelectedAmplitudeOutcomeSemanticsAt model ∧
    model.NonvacuousAmplitudeOutcomeProbabilityAt

theorem established_amplitude_outcome_probability_iff_selected_semantics_and_nonvacuous
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime} :
    context.EstablishedAmplitudeOutcomeProbabilityAt model ↔
      context.SelectedAmplitudeOutcomeSemanticsAt model ∧
        model.NonvacuousAmplitudeOutcomeProbabilityAt := by
  rfl

def ClaimHoldsAt
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) :
    AmplitudeOutcomeProbabilityClaim -> Prop
  | .selectedAmplitudeOutcomeSemantics =>
      context.SelectedAmplitudeOutcomeSemanticsAt model
  | .validDescription => model.validAt model.description model.regime
  | .selectedState =>
      model.stateSelectedAt
        model.state model.description model.system model.regime
  | .selectedRepresentation =>
      model.representationSelectedAt
        model.representation model.description model.system model.regime
  | .selectedOutcome =>
      model.outcomeSelectedAt model.outcome model.system model.regime
  | .amplitudeForState =>
      model.amplitudeForStateAt
        model.amplitude model.state model.representation model.regime
  | .admissibleAmplitude =>
      model.amplitudeAdmissibleAt
        model.amplitude model.representation model.regime
  | .amplitudeWeightCalculation =>
      context.AmplitudeWeightCalculationAt model
  | .calculatedWeight =>
      model.weightCalculatedFromAmplitudeAt
        model.weight model.amplitude model.outcome model.state
          model.representation model.regime
  | .probabilityInterpretationBridge =>
      context.ProbabilityInterpretationBridgeAt model
  | .assignedOutcomeProbability =>
      model.weightRepresentsOutcomeProbabilityAt
        model.weight model.outcome model.state model.description
          model.system model.regime
  | .routeApplicable =>
      context.AmplitudeOutcomeProbabilityRouteApplicableAt model
  | .establishedAmplitudeOutcomeProbability =>
      context.EstablishedAmplitudeOutcomeProbabilityAt model

def amplitudeOutcomeTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) :
    AmplitudeOutcomeProbabilityTheory
      Theory Description System State Representation Amplitude Outcome Weight
        Regime :=
  ⟨theory, model⟩

def amplitudeOutcomeWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) :
    AmplitudeOutcomeProbabilityWorld
      World Description System State Representation Amplitude Outcome Weight
        Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AmplitudeOutcomeProbabilityInterpretation
        Theory World Description System State Representation Amplitude
          Outcome Weight Regime) :
    TheoryModelContext
      (AmplitudeOutcomeProbabilityWorld
        World Description System State Representation Amplitude Outcome
          Weight Regime)
      (AmplitudeOutcomeProbabilityTheory
        Theory Description System State Representation Amplitude Outcome
          Weight Regime)
      (AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime)
      AmplitudeOutcomeProbabilityClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedAmplitudeOutcomeSemanticsAt model ∧
        context.SelectedAmplitudeOutcomeSetupAt model ∧
          interpretation.theoryUsesAmplitudeOutcomeModel theory.theory model
  represents model world _ :=
    model = world.model ∧
      context.SelectedAmplitudeOutcomeSemanticsAt model ∧
        context.SelectedAmplitudeOutcomeSetupAt model ∧
          interpretation.amplitudeOutcomeModelRepresentsWorld model world.world
  modelEntails model claim _ :=
    context.SelectedAmplitudeOutcomeSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesAmplitudeOutcomeModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.amplitudeOutcomeModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AmplitudeOutcomeProbabilityInterpretation
        Theory World Description System State Representation Amplitude
          Outcome Weight Regime)
    (theory : Theory)
    (world : World)
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (amplitudeOutcomeTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (amplitudeOutcomeWorldAt world model) ()

def TheoryModelGroundedAmplitudeOutcomeProbabilityAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AmplitudeOutcomeProbabilityInterpretation
        Theory World Description System State Representation Amplitude
          Outcome Weight Regime)
    (theory : Theory)
    (world : World)
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime) : Prop :=
  context.EstablishedAmplitudeOutcomeProbabilityAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AmplitudeOutcomeProbabilityInterpretation
        Theory World Description System State Representation Amplitude
          Outcome Weight Regime)
    {theory : Theory}
    {world : World}
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (selected : context.SelectedAmplitudeOutcomeSemanticsAt model)
    (setup : context.SelectedAmplitudeOutcomeSetupAt model)
    (theoryUse :
      interpretation.theoryUsesAmplitudeOutcomeModel theory model)
    (worldRepresentation :
      interpretation.amplitudeOutcomeModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (amplitudeOutcomeTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (amplitudeOutcomeWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem inputs_make_amplitude_probability_route_applicable
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (setup : context.SelectedAmplitudeOutcomeSetupAt model)
    (calculation : context.AmplitudeWeightCalculationAt model)
    (bridge : context.ProbabilityInterpretationBridgeAt model) :
    context.AmplitudeOutcomeProbabilityRouteApplicableAt model :=
  ⟨setup, calculation, bridge⟩

theorem applicable_route_establishes_amplitude_outcome_probability
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (route : context.AmplitudeOutcomeProbabilityRouteApplicableAt model) :
    context.EstablishedAmplitudeOutcomeProbabilityAt model := by
  obtain ⟨setup, calculation, bridge⟩ := route
  have weight := calculation setup
  have probability := bridge setup weight
  obtain ⟨selected, valid, selectedState, representation, outcome,
      represents, admissible⟩ := setup
  exact
    ⟨selected,
      valid, selectedState, representation, outcome, represents, admissible,
        weight, probability⟩

/--
Apply the calculation and interpretation bridge in source order to obtain the
output-side phenomenon directly, without passing through the packaged
established result.
-/
theorem applicable_route_exhibits_assigned_outcome_probability_phenomenon
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (route : context.AmplitudeOutcomeProbabilityRouteApplicableAt model) :
    model.SelectedAssignedOutcomeProbabilityPhenomenonAt := by
  obtain ⟨setup, calculation, bridge⟩ := route
  have weight := calculation setup
  exact ⟨weight, bridge setup weight⟩

/-- The raw selected route realizes the ordinary structural explanation. -/
theorem
    applicable_route_realizes_structural_amplitude_outcome_probability_explanation
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime)
    (route : context.AmplitudeOutcomeProbabilityRouteApplicableAt model) :
    context.DirectStructuralAmplitudeOutcomeProbabilityExplanationAt model := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model model.selectedAmplitudeProbabilityConstraint
      model.selectedAssignedOutcomeProbabilityPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, route.1.1, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime,
        _candidateSemantics, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_assigned_outcome_probability_phenomenon
            candidateRoute⟩

/--
An independently realized paper-local derivation plus the applicable shared
route yields source-sensitive structural explanation. Neither output-led
endpoint nor ordinary explanation is an input.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_amplitude_outcome_probability_explanation
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.AmplitudeOutcomeProbabilityRouteApplicableAt model) :
    context.DirectSourceStructuralAmplitudeOutcomeProbabilityExplanationAt
      model sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (model.selectedAmplitudeProbabilitySourceConstraint
        sourceDerivation derivationObtains)
      model.selectedAssignedOutcomeProbabilityPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, route.1.1, route⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryRegime,
          _candidateSemantics, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_assigned_outcome_probability_phenomenon
            candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_amplitude_outcome_probability_explanation_exposes_derivation
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralAmplitudeOutcomeProbabilityExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_amplitude_outcome_probability_explanation_entails_ordinary_explanation
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralAmplitudeOutcomeProbabilityExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralAmplitudeOutcomeProbabilityExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model model.selectedAmplitudeProbabilityConstraint
      model.selectedAssignedOutcomeProbabilityPhenomenon model.regime
  · exact ordinarySatisfies
  · intro candidate candidateSatisfies
    rcases candidateSatisfies with
      ⟨rfl, _constraint, _regime, _semantics, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_assigned_outcome_probability_phenomenon
            candidateRoute⟩

/-- Structural explanation entails the calculated weight and assignment. -/
theorem structural_explanation_entails_assigned_outcome_probability_phenomenon
    (model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime)
    (explanation :
      context.DirectStructuralAmplitudeOutcomeProbabilityExplanationAt model) :
    model.SelectedAssignedOutcomeProbabilityPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedAssignedOutcomeProbabilityPhenomenon
        model.regime explanation
  exact obtains.2.2.2

/--
An established shared result exposes one direct inhabited
amplitude-to-probability model. The implication-valued calculation and
interpretation bridge have already been consumed; every setup relation and
both route outputs now hold together at one selected physical situation.
-/
theorem
    established_amplitude_probability_exhibits_nonvacuous_amplitude_outcome_probability
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (established : context.EstablishedAmplitudeOutcomeProbabilityAt model) :
    model.NonvacuousAmplitudeOutcomeProbabilityAt :=
  established.2

theorem established_amplitude_probability_realizes_every_shared_claim
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (established : context.EstablishedAmplitudeOutcomeProbabilityAt model) :
    forall claim, context.ClaimHoldsAt model claim := by
  obtain ⟨selected, direct⟩ := established
  obtain ⟨valid, selectedState, representation, outcome, represents,
      admissible, weight, probability⟩ := direct
  have setup : context.SelectedAmplitudeOutcomeSetupAt model :=
    ⟨selected, valid, selectedState, representation, outcome, represents,
      admissible⟩
  have calculation : context.AmplitudeWeightCalculationAt model :=
    fun _setup => weight
  have bridge : context.ProbabilityInterpretationBridgeAt model :=
    fun _setup _weight => probability
  have route : context.AmplitudeOutcomeProbabilityRouteApplicableAt model :=
    ⟨setup, calculation, bridge⟩
  intro claim
  cases claim with
  | selectedAmplitudeOutcomeSemantics => exact selected
  | validDescription => exact valid
  | selectedState => exact selectedState
  | selectedRepresentation => exact representation
  | selectedOutcome => exact outcome
  | amplitudeForState => exact represents
  | admissibleAmplitude => exact admissible
  | amplitudeWeightCalculation => exact calculation
  | calculatedWeight => exact weight
  | probabilityInterpretationBridge => exact bridge
  | assignedOutcomeProbability => exact probability
  | routeApplicable => exact route
  | establishedAmplitudeOutcomeProbability =>
      exact
        ⟨selected, valid, selectedState, representation, outcome, represents,
          admissible, weight, probability⟩

theorem established_amplitude_probability_exposes_selected_semantics
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (established : context.EstablishedAmplitudeOutcomeProbabilityAt model) :
    context.SelectedAmplitudeOutcomeSemanticsAt model :=
  established.1

theorem established_amplitude_probability_exposes_complete_route
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (established : context.EstablishedAmplitudeOutcomeProbabilityAt model) :
    context.AmplitudeOutcomeProbabilityRouteApplicableAt model := by
  have setup : context.SelectedAmplitudeOutcomeSetupAt model :=
    ⟨established.1, established.2.1, established.2.2.1,
      established.2.2.2.1, established.2.2.2.2.1,
      established.2.2.2.2.2.1, established.2.2.2.2.2.2.1⟩
  exact
    ⟨setup,
      (fun _setup => established.2.2.2.2.2.2.2.1),
      (fun _setup _weight => established.2.2.2.2.2.2.2.2)⟩

theorem established_amplitude_probability_exposes_complete_setup
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (established : context.EstablishedAmplitudeOutcomeProbabilityAt model) :
    context.SelectedAmplitudeOutcomeSetupAt model :=
  ⟨established.1, established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1,
    established.2.2.2.2.2.1, established.2.2.2.2.2.2.1⟩

theorem established_amplitude_probability_exposes_weight_calculation
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (established : context.EstablishedAmplitudeOutcomeProbabilityAt model) :
    context.AmplitudeWeightCalculationAt model :=
  fun _setup => established.2.2.2.2.2.2.2.1

theorem established_amplitude_probability_exposes_interpretation_bridge
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (established : context.EstablishedAmplitudeOutcomeProbabilityAt model) :
    context.ProbabilityInterpretationBridgeAt model :=
  fun _setup _weight => established.2.2.2.2.2.2.2.2

theorem established_amplitude_probability_exposes_calculated_weight
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (established : context.EstablishedAmplitudeOutcomeProbabilityAt model) :
    model.weightCalculatedFromAmplitudeAt
      model.weight model.amplitude model.outcome model.state
        model.representation model.regime :=
  established.2.2.2.2.2.2.2.1

theorem established_amplitude_probability_assigns_selected_probability
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (established : context.EstablishedAmplitudeOutcomeProbabilityAt model) :
    model.weightRepresentsOutcomeProbabilityAt
      model.weight model.outcome model.state model.description
        model.system model.regime :=
  established.2.2.2.2.2.2.2.2

theorem established_amplitude_probability_with_predictive_role_realizes_predictive_probability
    {Basis : Type uBasis}
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (predictiveRole :
      PredictiveProbabilityContext Basis Outcome Weight Regime)
    (basis : Basis)
    (established : context.EstablishedAmplitudeOutcomeProbabilityAt model)
    (roleBridge :
      model.weightRepresentsOutcomeProbabilityAt
          model.weight model.outcome model.state model.description
            model.system model.regime ->
        predictiveRole.predictiveProbability
          basis model.outcome model.weight model.regime) :
    predictiveRole.predictiveProbability
      basis model.outcome model.weight model.regime :=
  model
    |>.assigned_outcome_probability_with_predictive_role_realizes_predictive_probability
      predictiveRole basis
      (context
        |>.established_amplitude_probability_assigns_selected_probability
          established)
      roleBridge

theorem established_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AmplitudeOutcomeProbabilityInterpretation
        Theory World Description System State Representation Amplitude
          Outcome Weight Regime}
    {theory : Theory}
    {world : World}
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (established : context.EstablishedAmplitudeOutcomeProbabilityAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedAmplitudeOutcomeProbabilityAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_amplitude_probability_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AmplitudeOutcomeProbabilityInterpretation
        Theory World Description System State Representation Amplitude
          Outcome Weight Regime}
    {theory : Theory}
    {world : World}
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (grounded :
      context.TheoryModelGroundedAmplitudeOutcomeProbabilityAt
        interpretation theory world model) :
    context.AmplitudeOutcomeProbabilityRouteApplicableAt model :=
  context.established_amplitude_probability_exposes_complete_route grounded.1

theorem grounded_amplitude_probability_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AmplitudeOutcomeProbabilityInterpretation
        Theory World Description System State Representation Amplitude
          Outcome Weight Regime}
    {theory : Theory}
    {world : World}
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (grounded :
      context.TheoryModelGroundedAmplitudeOutcomeProbabilityAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_amplitude_probability_transfers_all_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AmplitudeOutcomeProbabilityInterpretation
        Theory World Description System State Representation Amplitude
          Outcome Weight Regime}
    {theory : Theory}
    {world : World}
    {model :
      AmplitudeOutcomeProbabilityModel
        Description System State Representation Amplitude Outcome Weight
          Regime}
    (grounded :
      context.TheoryModelGroundedAmplitudeOutcomeProbabilityAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails (amplitudeOutcomeTheoryAt theory model) claim ()) ∧
      (context.toTheoryModelContext interpretation
        |>.trueIn (amplitudeOutcomeWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨context.established_amplitude_probability_exposes_selected_semantics
        grounded.1,
      context.established_amplitude_probability_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (amplitudeOutcomeTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (amplitudeOutcomeWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

end AmplitudeOutcomeProbabilityContext

namespace AmplitudeOutcomeProbabilityCountermodels

def emptySetupContext :
    AmplitudeOutcomeProbabilityContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedState := ()
  selectedRepresentation := ()
  selectedAmplitude := ()
  selectedOutcome := ()
  selectedWeight := ()
  selectedRegime := ()
  validAt := fun _ _ => False
  stateSelectedAt := fun _ _ _ _ => True
  representationSelectedAt := fun _ _ _ _ => True
  outcomeSelectedAt := fun _ _ _ => True
  amplitudeForStateAt := fun _ _ _ _ => True
  amplitudeAdmissibleAt := fun _ _ _ => True
  weightCalculatedFromAmplitudeAt := fun _ _ _ _ _ _ => True
  weightRepresentsOutcomeProbabilityAt := fun _ _ _ _ _ _ => True

def emptySetupModel := emptySetupContext.modelAt

theorem implication_valued_calculation_without_setup_is_not_applicable :
    emptySetupContext.AmplitudeWeightCalculationAt emptySetupModel ∧
      emptySetupContext.ProbabilityInterpretationBridgeAt emptySetupModel ∧
        ¬emptySetupContext.AmplitudeOutcomeProbabilityRouteApplicableAt
          emptySetupModel := by
  constructor
  · intro setup
    exact False.elim setup.2.1
  constructor
  · intro setup
    exact False.elim setup.2.1
  · intro route
    exact route.1.2.1

theorem
    implication_valued_calculation_without_setup_does_not_exhibit_nonvacuous_amplitude_probability :
    emptySetupContext.AmplitudeWeightCalculationAt emptySetupModel ∧
      emptySetupContext.ProbabilityInterpretationBridgeAt emptySetupModel ∧
        ¬emptySetupModel.NonvacuousAmplitudeOutcomeProbabilityAt := by
  refine
    ⟨implication_valued_calculation_without_setup_is_not_applicable.1,
      implication_valued_calculation_without_setup_is_not_applicable.2.1,
      ?_⟩
  simp [
    AmplitudeOutcomeProbabilityModel.NonvacuousAmplitudeOutcomeProbabilityAt,
    emptySetupModel, emptySetupContext,
    AmplitudeOutcomeProbabilityContext.modelAt]

def completeRouteContext :
    AmplitudeOutcomeProbabilityContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedState := ()
  selectedRepresentation := ()
  selectedAmplitude := ()
  selectedOutcome := ()
  selectedWeight := ()
  selectedRegime := ()
  validAt := fun _ _ => True
  stateSelectedAt := fun _ _ _ _ => True
  representationSelectedAt := fun _ _ _ _ => True
  outcomeSelectedAt := fun _ _ _ => True
  amplitudeForStateAt := fun _ _ _ _ => True
  amplitudeAdmissibleAt := fun _ _ _ => True
  weightCalculatedFromAmplitudeAt := fun _ _ _ _ _ _ => True
  weightRepresentsOutcomeProbabilityAt := fun _ _ _ _ _ _ => True

def completeRouteModel := completeRouteContext.modelAt

theorem complete_route_context_is_applicable :
    completeRouteContext.AmplitudeOutcomeProbabilityRouteApplicableAt
      completeRouteModel := by
  apply completeRouteContext.inputs_make_amplitude_probability_route_applicable
  · simp [completeRouteModel, completeRouteContext,
      AmplitudeOutcomeProbabilityContext.SelectedAmplitudeOutcomeSetupAt,
      AmplitudeOutcomeProbabilityContext.SelectedAmplitudeOutcomeSemanticsAt,
      AmplitudeOutcomeProbabilityContext.modelAt]
  · intro _setup
    trivial
  · intro _setup _calculation
    trivial

theorem complete_route_context_establishes_amplitude_probability :
    completeRouteContext.EstablishedAmplitudeOutcomeProbabilityAt
      completeRouteModel :=
  completeRouteContext
    |>.applicable_route_establishes_amplitude_outcome_probability
      complete_route_context_is_applicable

theorem complete_route_context_realizes_ordinary_structural_explanation :
    completeRouteContext.DirectStructuralAmplitudeOutcomeProbabilityExplanationAt
      completeRouteModel :=
  completeRouteContext
    |>.applicable_route_realizes_structural_amplitude_outcome_probability_explanation
      completeRouteModel complete_route_context_is_applicable

def absentAmplitudeProbabilityDerivation : Unit -> Prop :=
  fun _ => False

/--
The complete amplitude-probability route and ordinary explanation do not
reconstruct a missing paper-local derivation. A probability assignment cannot
identify which physical argument produced it.
-/
theorem
    completed_amplitude_probability_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completeRouteContext.EstablishedAmplitudeOutcomeProbabilityAt
        completeRouteModel ∧
      completeRouteContext.DirectStructuralAmplitudeOutcomeProbabilityExplanationAt
        completeRouteModel ∧
        ¬(completeRouteContext
          |>.DirectSourceStructuralAmplitudeOutcomeProbabilityExplanationAt
            completeRouteModel () absentAmplitudeProbabilityDerivation) := by
  refine
    ⟨complete_route_context_establishes_amplitude_probability,
      complete_route_context_realizes_ordinary_structural_explanation,
      ?_⟩
  intro sourceExplanation
  exact
    completeRouteContext
      |>.source_structural_amplitude_outcome_probability_explanation_exposes_derivation
        completeRouteModel sourceExplanation

def absentPredictiveProbabilityRole :
    PredictiveProbabilityContext Unit Unit Unit Unit where
  predictiveProbability := fun _basis _outcome _weight _regime => False

/--
A complete amplitude-to-outcome-probability route can coexist with a
predictive-role context that classifies no assignment as predictive. The
technical probability interpretation therefore does not choose its broader
probability role by itself.
-/
theorem completed_amplitude_probability_does_not_supply_predictive_probability_role :
    completeRouteContext.EstablishedAmplitudeOutcomeProbabilityAt
        completeRouteModel /\
      ¬absentPredictiveProbabilityRole.predictiveProbability () () () () := by
  exact
    ⟨complete_route_context_establishes_amplitude_probability,
      by simp [absentPredictiveProbabilityRole]⟩

def setupWithoutCalculationContext :=
  { completeRouteContext with
      weightCalculatedFromAmplitudeAt := fun _ _ _ _ _ _ => False }

def setupWithoutCalculationModel := setupWithoutCalculationContext.modelAt

theorem amplitude_representation_and_setup_do_not_supply_weight_calculation :
    setupWithoutCalculationContext.SelectedAmplitudeOutcomeSetupAt
        setupWithoutCalculationModel ∧
      ¬setupWithoutCalculationContext.AmplitudeWeightCalculationAt
        setupWithoutCalculationModel ∧
      ¬(setupWithoutCalculationContext
        |>.AmplitudeOutcomeProbabilityRouteApplicableAt
          setupWithoutCalculationModel) := by
  have setup :
      setupWithoutCalculationContext.SelectedAmplitudeOutcomeSetupAt
        setupWithoutCalculationModel := by
    simp [setupWithoutCalculationContext, setupWithoutCalculationModel,
      completeRouteContext,
      AmplitudeOutcomeProbabilityContext.SelectedAmplitudeOutcomeSetupAt,
      AmplitudeOutcomeProbabilityContext.SelectedAmplitudeOutcomeSemanticsAt,
      AmplitudeOutcomeProbabilityContext.modelAt]
  have noCalculation :
      ¬setupWithoutCalculationContext.AmplitudeWeightCalculationAt
        setupWithoutCalculationModel := by
    intro calculation
    have impossible := calculation setup
    exact impossible
  refine ⟨setup, noCalculation, ?_⟩
  intro route
  exact noCalculation route.2.1

def calculatedWithoutInterpretationContext :=
  { completeRouteContext with
      weightRepresentsOutcomeProbabilityAt := fun _ _ _ _ _ _ => False }

def calculatedWithoutInterpretationModel :=
  calculatedWithoutInterpretationContext.modelAt

theorem calculated_weight_does_not_supply_probability_interpretation :
    calculatedWithoutInterpretationContext.SelectedAmplitudeOutcomeSetupAt
        calculatedWithoutInterpretationModel ∧
      calculatedWithoutInterpretationContext.AmplitudeWeightCalculationAt
          calculatedWithoutInterpretationModel ∧
        calculatedWithoutInterpretationModel.weightCalculatedFromAmplitudeAt
            calculatedWithoutInterpretationModel.weight
            calculatedWithoutInterpretationModel.amplitude
            calculatedWithoutInterpretationModel.outcome
            calculatedWithoutInterpretationModel.state
            calculatedWithoutInterpretationModel.representation
            calculatedWithoutInterpretationModel.regime ∧
          ¬(calculatedWithoutInterpretationContext
            |>.ProbabilityInterpretationBridgeAt
              calculatedWithoutInterpretationModel) ∧
            ¬(calculatedWithoutInterpretationContext
              |>.AmplitudeOutcomeProbabilityRouteApplicableAt
                calculatedWithoutInterpretationModel) ∧
              ¬(calculatedWithoutInterpretationContext
                |>.EstablishedAmplitudeOutcomeProbabilityAt
                  calculatedWithoutInterpretationModel) := by
  have setup :
      calculatedWithoutInterpretationContext.SelectedAmplitudeOutcomeSetupAt
        calculatedWithoutInterpretationModel := by
    simp [calculatedWithoutInterpretationContext,
      calculatedWithoutInterpretationModel, completeRouteContext,
      AmplitudeOutcomeProbabilityContext.SelectedAmplitudeOutcomeSetupAt,
      AmplitudeOutcomeProbabilityContext.SelectedAmplitudeOutcomeSemanticsAt,
      AmplitudeOutcomeProbabilityContext.modelAt]
  have calculation :
      calculatedWithoutInterpretationContext.AmplitudeWeightCalculationAt
        calculatedWithoutInterpretationModel := by
    intro _setup
    trivial
  have calculated :
      calculatedWithoutInterpretationModel.weightCalculatedFromAmplitudeAt
        calculatedWithoutInterpretationModel.weight
        calculatedWithoutInterpretationModel.amplitude
        calculatedWithoutInterpretationModel.outcome
        calculatedWithoutInterpretationModel.state
        calculatedWithoutInterpretationModel.representation
        calculatedWithoutInterpretationModel.regime := by
    trivial
  have noBridge :
      ¬(calculatedWithoutInterpretationContext
        |>.ProbabilityInterpretationBridgeAt
          calculatedWithoutInterpretationModel) := by
    intro bridge
    have impossible := bridge setup calculated
    exact impossible
  have noRoute :
      ¬(calculatedWithoutInterpretationContext
        |>.AmplitudeOutcomeProbabilityRouteApplicableAt
          calculatedWithoutInterpretationModel) := by
    intro route
    exact noBridge route.2.2
  refine ⟨setup, calculation, calculated, noBridge, noRoute, ?_⟩
  intro established
  exact established.2.2.2.2.2.2.2.2

def assignedProbabilityWithoutRouteContext :=
  { completeRouteContext with
      validAt := fun _ _ => False
      weightCalculatedFromAmplitudeAt := fun _ _ _ _ _ _ => False }

def assignedProbabilityWithoutRouteModel :=
  assignedProbabilityWithoutRouteContext.modelAt

theorem assigned_outcome_probability_does_not_reconstruct_the_route :
    assignedProbabilityWithoutRouteModel.weightRepresentsOutcomeProbabilityAt
        assignedProbabilityWithoutRouteModel.weight
        assignedProbabilityWithoutRouteModel.outcome
        assignedProbabilityWithoutRouteModel.state
        assignedProbabilityWithoutRouteModel.description
        assignedProbabilityWithoutRouteModel.system
        assignedProbabilityWithoutRouteModel.regime ∧
      ¬(assignedProbabilityWithoutRouteContext
        |>.AmplitudeOutcomeProbabilityRouteApplicableAt
          assignedProbabilityWithoutRouteModel) ∧
        ¬(assignedProbabilityWithoutRouteContext
          |>.EstablishedAmplitudeOutcomeProbabilityAt
            assignedProbabilityWithoutRouteModel) := by
  have assigned :
      assignedProbabilityWithoutRouteModel.weightRepresentsOutcomeProbabilityAt
        assignedProbabilityWithoutRouteModel.weight
        assignedProbabilityWithoutRouteModel.outcome
        assignedProbabilityWithoutRouteModel.state
        assignedProbabilityWithoutRouteModel.description
        assignedProbabilityWithoutRouteModel.system
        assignedProbabilityWithoutRouteModel.regime := by
    trivial
  have noRoute :
      ¬(assignedProbabilityWithoutRouteContext
        |>.AmplitudeOutcomeProbabilityRouteApplicableAt
          assignedProbabilityWithoutRouteModel) := by
    intro route
    exact route.1.2.1
  refine ⟨assigned, noRoute, ?_⟩
  intro established
  exact established.2.1

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def declaredInterpretation :
    AmplitudeOutcomeProbabilityInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesAmplitudeOutcomeModel := fun _ _ => True
  amplitudeOutcomeModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def rejectingInterpretation :
    AmplitudeOutcomeProbabilityInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesAmplitudeOutcomeModel := fun _ _ => False
  amplitudeOutcomeModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem established_amplitude_probability_does_not_supply_theory_model_grounding :
    completeRouteContext.EstablishedAmplitudeOutcomeProbabilityAt
        completeRouteModel ∧
      ¬completeRouteContext.TheoryModelGroundingAt
        rejectingInterpretation .selected .selected completeRouteModel := by
  refine ⟨complete_route_context_establishes_amplitude_probability, ?_⟩
  intro grounding
  exact grounding.1.1.2.2.2

def setupWithoutProbabilityOutputsContext :=
  { completeRouteContext with
      weightCalculatedFromAmplitudeAt := fun _ _ _ _ _ _ => False
      weightRepresentsOutcomeProbabilityAt := fun _ _ _ _ _ _ => False }

def setupWithoutProbabilityOutputsModel :=
  setupWithoutProbabilityOutputsContext.modelAt

def setupWithoutProbabilityOutputs :
    setupWithoutProbabilityOutputsContext.SelectedAmplitudeOutcomeSetupAt
      setupWithoutProbabilityOutputsModel := by
  simp [setupWithoutProbabilityOutputsContext,
    setupWithoutProbabilityOutputsModel, completeRouteContext,
    AmplitudeOutcomeProbabilityContext.SelectedAmplitudeOutcomeSetupAt,
    AmplitudeOutcomeProbabilityContext.SelectedAmplitudeOutcomeSemanticsAt,
    AmplitudeOutcomeProbabilityContext.modelAt]

def groundingWithoutTechnicalRoute :
    setupWithoutProbabilityOutputsContext.TheoryModelGroundingAt
      declaredInterpretation .selected .selected
        setupWithoutProbabilityOutputsModel := by
  apply setupWithoutProbabilityOutputsContext
    |>.theory_model_inputs_establish_grounding
    declaredInterpretation
  · rfl
  · exact setupWithoutProbabilityOutputs
  · trivial
  · trivial
  · intro _ _
    trivial
  · intro _ _
    trivial

theorem theory_model_grounding_requires_amplitude_probability_setup :
    ¬emptySetupContext.TheoryModelGroundingAt
      declaredInterpretation .selected .selected emptySetupModel := by
  intro grounding
  have setup :
      emptySetupContext.SelectedAmplitudeOutcomeSetupAt emptySetupModel :=
    grounding.1.1.2.2.1
  exact setup.2.1

theorem theory_model_grounding_does_not_supply_probability_outputs :
    setupWithoutProbabilityOutputsContext.TheoryModelGroundingAt
        declaredInterpretation .selected .selected
          setupWithoutProbabilityOutputsModel ∧
      ¬setupWithoutProbabilityOutputsModel.weightCalculatedFromAmplitudeAt
          setupWithoutProbabilityOutputsModel.weight
          setupWithoutProbabilityOutputsModel.amplitude
          setupWithoutProbabilityOutputsModel.outcome
          setupWithoutProbabilityOutputsModel.state
          setupWithoutProbabilityOutputsModel.representation
          setupWithoutProbabilityOutputsModel.regime ∧
        ¬(setupWithoutProbabilityOutputsModel
          |>.weightRepresentsOutcomeProbabilityAt
            setupWithoutProbabilityOutputsModel.weight
            setupWithoutProbabilityOutputsModel.outcome
            setupWithoutProbabilityOutputsModel.state
            setupWithoutProbabilityOutputsModel.description
            setupWithoutProbabilityOutputsModel.system
            setupWithoutProbabilityOutputsModel.regime) := by
  refine ⟨groundingWithoutTechnicalRoute, ?_, ?_⟩ <;>
    simp [setupWithoutProbabilityOutputsModel,
      setupWithoutProbabilityOutputsContext, completeRouteContext,
      AmplitudeOutcomeProbabilityContext.modelAt]

theorem theory_model_grounding_does_not_supply_amplitude_probability_route :
    setupWithoutProbabilityOutputsContext.TheoryModelGroundingAt
        declaredInterpretation .selected .selected
          setupWithoutProbabilityOutputsModel ∧
      ¬(setupWithoutProbabilityOutputsContext
        |>.AmplitudeOutcomeProbabilityRouteApplicableAt
          setupWithoutProbabilityOutputsModel) := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact theory_model_grounding_does_not_supply_probability_outputs.2.1
    (route.2.1 route.1)

theorem
    theory_model_grounding_does_not_supply_nonvacuous_or_established_amplitude_probability :
    setupWithoutProbabilityOutputsContext.TheoryModelGroundingAt
        declaredInterpretation .selected .selected
          setupWithoutProbabilityOutputsModel ∧
      ¬(setupWithoutProbabilityOutputsModel
        |>.NonvacuousAmplitudeOutcomeProbabilityAt) ∧
        ¬(setupWithoutProbabilityOutputsContext
          |>.EstablishedAmplitudeOutcomeProbabilityAt
            setupWithoutProbabilityOutputsModel) := by
  refine ⟨groundingWithoutTechnicalRoute, ?_, ?_⟩
  · intro direct
    exact theory_model_grounding_does_not_supply_probability_outputs.2.1
      direct.2.2.2.2.2.2.1
  · intro established
    exact theory_model_grounding_does_not_supply_probability_outputs.2.1
      established.2.2.2.2.2.2.2.1

def selectedSemanticsContext :
    AmplitudeOutcomeProbabilityContext
      Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedState := false
  selectedRepresentation := false
  selectedAmplitude := false
  selectedOutcome := false
  selectedWeight := false
  selectedRegime := false
  validAt := fun description regime =>
    description = false ∧ regime = false
  stateSelectedAt := fun state description system regime =>
    state = false ∧ description = false ∧ system = false ∧ regime = false
  representationSelectedAt := fun representation description system regime =>
    representation = false ∧ description = false ∧ system = false ∧
      regime = false
  outcomeSelectedAt := fun outcome system regime =>
    outcome = false ∧ system = false ∧ regime = false
  amplitudeForStateAt := fun amplitude state representation regime =>
    amplitude = false ∧ state = false ∧ representation = false ∧
      regime = false
  amplitudeAdmissibleAt := fun amplitude representation regime =>
    amplitude = false ∧ representation = false ∧ regime = false
  weightCalculatedFromAmplitudeAt :=
    fun weight amplitude outcome state representation regime =>
      weight = false ∧ amplitude = false ∧ outcome = false ∧
        state = false ∧ representation = false ∧ regime = false
  weightRepresentsOutcomeProbabilityAt :=
    fun weight outcome state description system regime =>
      weight = false ∧ outcome = false ∧ state = false ∧
        description = false ∧ system = false ∧ regime = false

def selectedSemanticsModel := selectedSemanticsContext.modelAt

def changedDescriptionModel :=
  { selectedSemanticsModel with description := true }
def changedSystemModel :=
  { selectedSemanticsModel with system := true }
def changedStateModel :=
  { selectedSemanticsModel with state := true }
def changedRepresentationModel :=
  { selectedSemanticsModel with representation := true }
def changedAmplitudeModel :=
  { selectedSemanticsModel with amplitude := true }
def changedOutcomeModel :=
  { selectedSemanticsModel with outcome := true }
def changedWeightModel :=
  { selectedSemanticsModel with weight := true }
def changedRegimeModel :=
  { selectedSemanticsModel with regime := true }

def changedValidAtModel :=
  { selectedSemanticsModel with validAt := fun _ _ => False }
def changedStateSelectedAtModel :=
  { selectedSemanticsModel with stateSelectedAt := fun _ _ _ _ => False }
def changedRepresentationSelectedAtModel :=
  { selectedSemanticsModel with
      representationSelectedAt := fun _ _ _ _ => False }
def changedOutcomeSelectedAtModel :=
  { selectedSemanticsModel with outcomeSelectedAt := fun _ _ _ => False }
def changedAmplitudeForStateAtModel :=
  { selectedSemanticsModel with
      amplitudeForStateAt := fun _ _ _ _ => False }
def changedAmplitudeAdmissibleAtModel :=
  { selectedSemanticsModel with amplitudeAdmissibleAt := fun _ _ _ => False }
def changedWeightCalculatedAtModel :=
  { selectedSemanticsModel with
      weightCalculatedFromAmplitudeAt := fun _ _ _ _ _ _ => False }
def changedProbabilityInterpretationAtModel :=
  { selectedSemanticsModel with
      weightRepresentsOutcomeProbabilityAt := fun _ _ _ _ _ _ => False }

inductive SelectedAmplitudeOutcomeProbabilityIndex where
  | description
  | system
  | state
  | representation
  | amplitude
  | outcome
  | weight
  | regime
deriving DecidableEq, Repr

def mutateSelectedAmplitudeOutcomeProbabilityIndex :
    SelectedAmplitudeOutcomeProbabilityIndex ->
      AmplitudeOutcomeProbabilityModel
        Bool Bool Bool Bool Bool Bool Bool Bool
  | .description => changedDescriptionModel
  | .system => changedSystemModel
  | .state => changedStateModel
  | .representation => changedRepresentationModel
  | .amplitude => changedAmplitudeModel
  | .outcome => changedOutcomeModel
  | .weight => changedWeightModel
  | .regime => changedRegimeModel

inductive AmplitudeOutcomeProbabilityRetainedFamily where
  | validAt
  | stateSelectedAt
  | representationSelectedAt
  | outcomeSelectedAt
  | amplitudeForStateAt
  | amplitudeAdmissibleAt
  | weightCalculatedFromAmplitudeAt
  | weightRepresentsOutcomeProbabilityAt
deriving DecidableEq, Repr

def mutateAmplitudeOutcomeProbabilityRetainedFamily :
    AmplitudeOutcomeProbabilityRetainedFamily ->
      AmplitudeOutcomeProbabilityModel
        Bool Bool Bool Bool Bool Bool Bool Bool
  | .validAt => changedValidAtModel
  | .stateSelectedAt => changedStateSelectedAtModel
  | .representationSelectedAt => changedRepresentationSelectedAtModel
  | .outcomeSelectedAt => changedOutcomeSelectedAtModel
  | .amplitudeForStateAt => changedAmplitudeForStateAtModel
  | .amplitudeAdmissibleAt => changedAmplitudeAdmissibleAtModel
  | .weightCalculatedFromAmplitudeAt => changedWeightCalculatedAtModel
  | .weightRepresentsOutcomeProbabilityAt =>
      changedProbabilityInterpretationAtModel

theorem
    direct_model_realizes_nonvacuous_amplitude_outcome_probability :
    selectedSemanticsModel.NonvacuousAmplitudeOutcomeProbabilityAt := by
  simp [
    AmplitudeOutcomeProbabilityModel.NonvacuousAmplitudeOutcomeProbabilityAt,
    selectedSemanticsModel, selectedSemanticsContext,
    AmplitudeOutcomeProbabilityContext.modelAt]

theorem
    all_eight_amplitude_probability_indices_change_direct_semantics :
    forall index : SelectedAmplitudeOutcomeProbabilityIndex,
      selectedSemanticsModel.NonvacuousAmplitudeOutcomeProbabilityAt ∧
        ¬AmplitudeOutcomeProbabilityModel.NonvacuousAmplitudeOutcomeProbabilityAt
          (mutateSelectedAmplitudeOutcomeProbabilityIndex index) := by
  intro index
  cases index <;>
    simp [
      mutateSelectedAmplitudeOutcomeProbabilityIndex,
      AmplitudeOutcomeProbabilityModel.NonvacuousAmplitudeOutcomeProbabilityAt,
      changedDescriptionModel, changedSystemModel, changedStateModel,
      changedRepresentationModel, changedAmplitudeModel,
      changedOutcomeModel, changedWeightModel, changedRegimeModel,
      selectedSemanticsModel, selectedSemanticsContext,
      AmplitudeOutcomeProbabilityContext.modelAt]

theorem
    all_eight_amplitude_probability_relation_families_change_direct_semantics :
    forall family : AmplitudeOutcomeProbabilityRetainedFamily,
      selectedSemanticsModel.NonvacuousAmplitudeOutcomeProbabilityAt ∧
        ¬AmplitudeOutcomeProbabilityModel.NonvacuousAmplitudeOutcomeProbabilityAt
          (mutateAmplitudeOutcomeProbabilityRetainedFamily family) := by
  intro family
  cases family <;>
    simp [
      mutateAmplitudeOutcomeProbabilityRetainedFamily,
      AmplitudeOutcomeProbabilityModel.NonvacuousAmplitudeOutcomeProbabilityAt,
      changedValidAtModel, changedStateSelectedAtModel,
      changedRepresentationSelectedAtModel, changedOutcomeSelectedAtModel,
      changedAmplitudeForStateAtModel,
      changedAmplitudeAdmissibleAtModel, changedWeightCalculatedAtModel,
      changedProbabilityInterpretationAtModel, selectedSemanticsModel,
      selectedSemanticsContext, AmplitudeOutcomeProbabilityContext.modelAt]

/-- The retained finite model realizes the complete selected route. -/
theorem selected_semantics_model_has_nonvacuous_amplitude_probability_route :
    selectedSemanticsContext.EstablishedAmplitudeOutcomeProbabilityAt
      selectedSemanticsModel := by
  apply selectedSemanticsContext
    |>.applicable_route_establishes_amplitude_outcome_probability
  apply selectedSemanticsContext
    |>.inputs_make_amplitude_probability_route_applicable
  · simp [selectedSemanticsModel, selectedSemanticsContext,
      AmplitudeOutcomeProbabilityContext.SelectedAmplitudeOutcomeSetupAt,
      AmplitudeOutcomeProbabilityContext.SelectedAmplitudeOutcomeSemanticsAt,
      AmplitudeOutcomeProbabilityContext.modelAt]
  · intro _
    simp [selectedSemanticsModel, selectedSemanticsContext,
      AmplitudeOutcomeProbabilityContext.modelAt]
  · intro _ _
    simp [selectedSemanticsModel, selectedSemanticsContext,
      AmplitudeOutcomeProbabilityContext.modelAt]

/-- Every selected physical index changes a route-used predicate. -/
theorem all_eight_selected_amplitude_probability_indices_are_semantically_active :
    (selectedSemanticsModel.validAt
        selectedSemanticsModel.description selectedSemanticsModel.regime ∧
      ¬changedDescriptionModel.validAt
        changedDescriptionModel.description changedDescriptionModel.regime) ∧
    (selectedSemanticsModel.stateSelectedAt
        selectedSemanticsModel.state selectedSemanticsModel.description
        selectedSemanticsModel.system selectedSemanticsModel.regime ∧
      ¬changedSystemModel.stateSelectedAt
        changedSystemModel.state changedSystemModel.description
        changedSystemModel.system changedSystemModel.regime) ∧
    (selectedSemanticsModel.stateSelectedAt
        selectedSemanticsModel.state selectedSemanticsModel.description
        selectedSemanticsModel.system selectedSemanticsModel.regime ∧
      ¬changedStateModel.stateSelectedAt
        changedStateModel.state changedStateModel.description
        changedStateModel.system changedStateModel.regime) ∧
    (selectedSemanticsModel.representationSelectedAt
        selectedSemanticsModel.representation selectedSemanticsModel.description
        selectedSemanticsModel.system selectedSemanticsModel.regime ∧
      ¬changedRepresentationModel.representationSelectedAt
        changedRepresentationModel.representation
        changedRepresentationModel.description changedRepresentationModel.system
        changedRepresentationModel.regime) ∧
    (selectedSemanticsModel.amplitudeForStateAt
        selectedSemanticsModel.amplitude selectedSemanticsModel.state
        selectedSemanticsModel.representation selectedSemanticsModel.regime ∧
      ¬changedAmplitudeModel.amplitudeForStateAt
        changedAmplitudeModel.amplitude changedAmplitudeModel.state
        changedAmplitudeModel.representation changedAmplitudeModel.regime) ∧
    (selectedSemanticsModel.outcomeSelectedAt
        selectedSemanticsModel.outcome selectedSemanticsModel.system
        selectedSemanticsModel.regime ∧
      ¬changedOutcomeModel.outcomeSelectedAt
        changedOutcomeModel.outcome changedOutcomeModel.system
        changedOutcomeModel.regime) ∧
    (selectedSemanticsModel.weightCalculatedFromAmplitudeAt
        selectedSemanticsModel.weight selectedSemanticsModel.amplitude
        selectedSemanticsModel.outcome selectedSemanticsModel.state
        selectedSemanticsModel.representation selectedSemanticsModel.regime ∧
      ¬changedWeightModel.weightCalculatedFromAmplitudeAt
        changedWeightModel.weight changedWeightModel.amplitude
        changedWeightModel.outcome changedWeightModel.state
        changedWeightModel.representation changedWeightModel.regime) ∧
    (selectedSemanticsModel.validAt
        selectedSemanticsModel.description selectedSemanticsModel.regime ∧
      ¬changedRegimeModel.validAt
        changedRegimeModel.description changedRegimeModel.regime) := by
  simp [selectedSemanticsModel, selectedSemanticsContext,
    changedDescriptionModel, changedSystemModel, changedStateModel,
    changedRepresentationModel, changedAmplitudeModel, changedOutcomeModel,
    changedWeightModel, changedRegimeModel,
    AmplitudeOutcomeProbabilityContext.modelAt]

/-- Every retained relation family changes a selected route truth value. -/
theorem all_eight_amplitude_probability_relation_families_change_selected_route_semantics :
    (selectedSemanticsModel.validAt false false ∧
      ¬changedValidAtModel.validAt false false) ∧
    (selectedSemanticsModel.stateSelectedAt false false false false ∧
      ¬changedStateSelectedAtModel.stateSelectedAt false false false false) ∧
    (selectedSemanticsModel.representationSelectedAt false false false false ∧
      ¬changedRepresentationSelectedAtModel.representationSelectedAt
        false false false false) ∧
    (selectedSemanticsModel.outcomeSelectedAt false false false ∧
      ¬changedOutcomeSelectedAtModel.outcomeSelectedAt false false false) ∧
    (selectedSemanticsModel.amplitudeForStateAt false false false false ∧
      ¬changedAmplitudeForStateAtModel.amplitudeForStateAt
        false false false false) ∧
    (selectedSemanticsModel.amplitudeAdmissibleAt false false false ∧
      ¬changedAmplitudeAdmissibleAtModel.amplitudeAdmissibleAt
        false false false) ∧
    (selectedSemanticsModel.weightCalculatedFromAmplitudeAt
        false false false false false false ∧
      ¬changedWeightCalculatedAtModel.weightCalculatedFromAmplitudeAt
        false false false false false false) ∧
    (selectedSemanticsModel.weightRepresentsOutcomeProbabilityAt
        false false false false false false ∧
      ¬(changedProbabilityInterpretationAtModel
        |>.weightRepresentsOutcomeProbabilityAt
          false false false false false false)) := by
  simp [selectedSemanticsModel, selectedSemanticsContext,
    changedValidAtModel, changedStateSelectedAtModel,
    changedRepresentationSelectedAtModel, changedOutcomeSelectedAtModel,
    changedAmplitudeForStateAtModel,
    changedAmplitudeAdmissibleAtModel, changedWeightCalculatedAtModel,
    changedProbabilityInterpretationAtModel,
    AmplitudeOutcomeProbabilityContext.modelAt]

theorem selected_amplitude_probability_indices_are_distinct :
    selectedSemanticsModel ≠ changedDescriptionModel ∧
      selectedSemanticsModel ≠ changedSystemModel ∧
      selectedSemanticsModel ≠ changedStateModel ∧
      selectedSemanticsModel ≠ changedRepresentationModel ∧
      selectedSemanticsModel ≠ changedAmplitudeModel ∧
      selectedSemanticsModel ≠ changedOutcomeModel ∧
      selectedSemanticsModel ≠ changedWeightModel ∧
      selectedSemanticsModel ≠ changedRegimeModel := by
  let differentAt :
      (AmplitudeOutcomeProbabilityModel
        Bool Bool Bool Bool Bool Bool Bool Bool -> Bool) ->
      AmplitudeOutcomeProbabilityModel
        Bool Bool Bool Bool Bool Bool Bool Bool -> Prop :=
    fun projection changed =>
      projection selectedSemanticsModel = false ∧
        projection changed = true
  have distinct
      (projection :
        AmplitudeOutcomeProbabilityModel
          Bool Bool Bool Bool Bool Bool Bool Bool -> Bool)
      (changed :
        AmplitudeOutcomeProbabilityModel
          Bool Bool Bool Bool Bool Bool Bool Bool)
      (witness : differentAt projection changed) :
      selectedSemanticsModel ≠ changed := by
    intro equality
    have projected := congrArg projection equality
    rw [witness.1, witness.2] at projected
    exact Bool.noConfusion projected
  exact
    ⟨distinct (fun model => model.description) changedDescriptionModel
        (by decide),
      distinct (fun model => model.system) changedSystemModel (by decide),
      distinct (fun model => model.state) changedStateModel (by decide),
      distinct (fun model => model.representation) changedRepresentationModel
        (by decide),
      distinct (fun model => model.amplitude) changedAmplitudeModel
        (by decide),
      distinct (fun model => model.outcome) changedOutcomeModel (by decide),
      distinct (fun model => model.weight) changedWeightModel (by decide),
      distinct (fun model => model.regime) changedRegimeModel (by decide)⟩

private theorem changed_relation_is_not_selected
    (changed :
      AmplitudeOutcomeProbabilityModel
        Bool Bool Bool Bool Bool Bool Bool Bool)
    (observe :
      AmplitudeOutcomeProbabilityModel
        Bool Bool Bool Bool Bool Bool Bool Bool -> Prop)
    (selectedTrue : observe selectedSemanticsModel)
    (changedFalse : ¬observe changed) :
    ¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt changed := by
  intro selected
  have observed := congrArg observe selected
  apply changedFalse
  apply Eq.mpr observed
  simpa [selectedSemanticsModel] using selectedTrue

theorem selected_amplitude_probability_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedValidAtModel) ∧
      (¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedStateSelectedAtModel) ∧
      (¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedRepresentationSelectedAtModel) ∧
      (¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedOutcomeSelectedAtModel) ∧
      (¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedAmplitudeForStateAtModel) ∧
      (¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedAmplitudeAdmissibleAtModel) ∧
      (¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedWeightCalculatedAtModel) ∧
      (¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedProbabilityInterpretationAtModel) := by
  exact
    ⟨changed_relation_is_not_selected changedValidAtModel
        (fun model => model.validAt false false)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt])
        (by simp [changedValidAtModel, selectedSemanticsModel,
          selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt]),
      changed_relation_is_not_selected changedStateSelectedAtModel
        (fun model => model.stateSelectedAt false false false false)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt])
        (by simp [changedStateSelectedAtModel, selectedSemanticsModel,
          selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt]),
      changed_relation_is_not_selected changedRepresentationSelectedAtModel
        (fun model => model.representationSelectedAt false false false false)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt])
        (by simp [changedRepresentationSelectedAtModel,
          selectedSemanticsModel, selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt]),
      changed_relation_is_not_selected changedOutcomeSelectedAtModel
        (fun model => model.outcomeSelectedAt false false false)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt])
        (by simp [changedOutcomeSelectedAtModel, selectedSemanticsModel,
          selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt]),
      changed_relation_is_not_selected changedAmplitudeForStateAtModel
        (fun model => model.amplitudeForStateAt false false false false)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt])
        (by simp [changedAmplitudeForStateAtModel,
          selectedSemanticsModel, selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt]),
      changed_relation_is_not_selected changedAmplitudeAdmissibleAtModel
        (fun model => model.amplitudeAdmissibleAt false false false)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt])
        (by simp [changedAmplitudeAdmissibleAtModel,
          selectedSemanticsModel, selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt]),
      changed_relation_is_not_selected changedWeightCalculatedAtModel
        (fun model =>
          model.weightCalculatedFromAmplitudeAt
            false false false false false false)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt])
        (by simp [changedWeightCalculatedAtModel, selectedSemanticsModel,
          selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt]),
      changed_relation_is_not_selected changedProbabilityInterpretationAtModel
        (fun model =>
          model.weightRepresentsOutcomeProbabilityAt
            false false false false false false)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt])
        (by simp [changedProbabilityInterpretationAtModel,
          selectedSemanticsModel, selectedSemanticsContext,
          AmplitudeOutcomeProbabilityContext.modelAt])⟩

theorem selected_amplitude_probability_model_retains_every_component :
    (selectedSemanticsModel ≠ changedDescriptionModel ∧
      selectedSemanticsModel ≠ changedSystemModel ∧
      selectedSemanticsModel ≠ changedStateModel ∧
      selectedSemanticsModel ≠ changedRepresentationModel ∧
      selectedSemanticsModel ≠ changedAmplitudeModel ∧
      selectedSemanticsModel ≠ changedOutcomeModel ∧
      selectedSemanticsModel ≠ changedWeightModel ∧
      selectedSemanticsModel ≠ changedRegimeModel) ∧
    ((¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedValidAtModel) ∧
      (¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedStateSelectedAtModel) ∧
      (¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedRepresentationSelectedAtModel) ∧
      (¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedOutcomeSelectedAtModel) ∧
      (¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedAmplitudeForStateAtModel) ∧
      (¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedAmplitudeAdmissibleAtModel) ∧
      (¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedWeightCalculatedAtModel) ∧
      (¬selectedSemanticsContext.SelectedAmplitudeOutcomeSemanticsAt
        changedProbabilityInterpretationAtModel)) :=
  ⟨selected_amplitude_probability_indices_are_distinct,
    selected_amplitude_probability_relations_are_not_semantically_inert⟩

inductive PhysicalProbabilityDescription where
  | bornScattering
  | kennardFourier
deriving DecidableEq, Repr

inductive PhysicalProbabilitySystem where
  | collisionAtom
  | gaussianParticle
deriving DecidableEq, Repr

inductive PhysicalProbabilityState where
  | incidentChannelState
  | gaussianWavepacket
deriving DecidableEq, Repr

inductive PhysicalProbabilityRepresentation where
  | scatteringChannelBasis
  | positionMomentumTransform
deriving DecidableEq, Repr

inductive PhysicalProbabilityAmplitude where
  | bornScatteringAmplitude
  | kennardTransformAmplitude
deriving DecidableEq, Repr

inductive PhysicalProbabilityOutcome where
  | outgoingScatteringChannel
  | selectedPosition
deriving DecidableEq, Repr

inductive PhysicalProbabilityWeight where
  | bornChannelWeight
  | kennardPositionDensity
  | uninterpretedWeight
deriving DecidableEq, Repr

inductive PhysicalProbabilityRegime where
  | elasticCollision
  | simpleMotion
deriving DecidableEq, Repr

def physicalBornAmplitudeProbabilityContext :
    AmplitudeOutcomeProbabilityContext
      PhysicalProbabilityDescription PhysicalProbabilitySystem
        PhysicalProbabilityState PhysicalProbabilityRepresentation
          PhysicalProbabilityAmplitude PhysicalProbabilityOutcome
            PhysicalProbabilityWeight PhysicalProbabilityRegime where
  selectedDescription := .bornScattering
  selectedSystem := .collisionAtom
  selectedState := .incidentChannelState
  selectedRepresentation := .scatteringChannelBasis
  selectedAmplitude := .bornScatteringAmplitude
  selectedOutcome := .outgoingScatteringChannel
  selectedWeight := .bornChannelWeight
  selectedRegime := .elasticCollision
  validAt := fun description regime =>
    match description, regime with
    | .bornScattering, .elasticCollision => True
    | .kennardFourier, .simpleMotion => True
    | _, _ => False
  stateSelectedAt := fun state description system regime =>
    match state, description, system, regime with
    | .incidentChannelState, .bornScattering,
        .collisionAtom, .elasticCollision => True
    | .gaussianWavepacket, .kennardFourier,
        .gaussianParticle, .simpleMotion => True
    | _, _, _, _ => False
  representationSelectedAt := fun representation description system regime =>
    match representation, description, system, regime with
    | .scatteringChannelBasis, .bornScattering,
        .collisionAtom, .elasticCollision => True
    | .positionMomentumTransform, .kennardFourier,
        .gaussianParticle, .simpleMotion => True
    | _, _, _, _ => False
  outcomeSelectedAt := fun outcome system regime =>
    match outcome, system, regime with
    | .outgoingScatteringChannel, .collisionAtom,
        .elasticCollision => True
    | .selectedPosition, .gaussianParticle, .simpleMotion => True
    | _, _, _ => False
  amplitudeForStateAt := fun amplitude state representation regime =>
    match amplitude, state, representation, regime with
    | .bornScatteringAmplitude, .incidentChannelState,
        .scatteringChannelBasis, .elasticCollision => True
    | .kennardTransformAmplitude, .gaussianWavepacket,
        .positionMomentumTransform, .simpleMotion => True
    | _, _, _, _ => False
  amplitudeAdmissibleAt := fun amplitude representation regime =>
    match amplitude, representation, regime with
    | .bornScatteringAmplitude, .scatteringChannelBasis,
        .elasticCollision => True
    | .kennardTransformAmplitude, .positionMomentumTransform,
        .simpleMotion => True
    | _, _, _ => False
  weightCalculatedFromAmplitudeAt :=
    fun weight amplitude outcome state representation regime =>
      match weight, amplitude, outcome, state, representation, regime with
      | .bornChannelWeight, .bornScatteringAmplitude,
          .outgoingScatteringChannel, .incidentChannelState,
            .scatteringChannelBasis, .elasticCollision => True
      | .kennardPositionDensity, .kennardTransformAmplitude,
          .selectedPosition, .gaussianWavepacket,
            .positionMomentumTransform, .simpleMotion => True
      | _, _, _, _, _, _ => False
  weightRepresentsOutcomeProbabilityAt :=
    fun weight outcome state description system regime =>
      match weight, outcome, state, description, system, regime with
      | .bornChannelWeight, .outgoingScatteringChannel,
          .incidentChannelState, .bornScattering,
            .collisionAtom, .elasticCollision => True
      | .kennardPositionDensity, .selectedPosition,
          .gaussianWavepacket, .kennardFourier,
            .gaussianParticle, .simpleMotion => True
      | _, _, _, _, _, _ => False

def physicalBornAmplitudeProbabilityModel :
    AmplitudeOutcomeProbabilityModel
      PhysicalProbabilityDescription PhysicalProbabilitySystem
        PhysicalProbabilityState PhysicalProbabilityRepresentation
          PhysicalProbabilityAmplitude PhysicalProbabilityOutcome
            PhysicalProbabilityWeight PhysicalProbabilityRegime :=
  physicalBornAmplitudeProbabilityContext.modelAt

def physicalAmplitudeWithoutCalculatedWeightContext :
    AmplitudeOutcomeProbabilityContext
      PhysicalProbabilityDescription PhysicalProbabilitySystem
        PhysicalProbabilityState PhysicalProbabilityRepresentation
          PhysicalProbabilityAmplitude PhysicalProbabilityOutcome
            PhysicalProbabilityWeight PhysicalProbabilityRegime :=
  { physicalBornAmplitudeProbabilityContext with
    weightCalculatedFromAmplitudeAt :=
      fun weight amplitude outcome state representation regime =>
        match weight, amplitude, outcome, state, representation, regime with
        | .kennardPositionDensity, .kennardTransformAmplitude,
            .selectedPosition, .gaussianWavepacket,
              .positionMomentumTransform, .simpleMotion => True
        | _, _, _, _, _, _ => False }

def physicalAmplitudeWithoutCalculatedWeightModel :
    AmplitudeOutcomeProbabilityModel
      PhysicalProbabilityDescription PhysicalProbabilitySystem
        PhysicalProbabilityState PhysicalProbabilityRepresentation
          PhysicalProbabilityAmplitude PhysicalProbabilityOutcome
            PhysicalProbabilityWeight PhysicalProbabilityRegime :=
  physicalAmplitudeWithoutCalculatedWeightContext.modelAt

def physicalCalculatedWeightWithoutInterpretationContext :
    AmplitudeOutcomeProbabilityContext
      PhysicalProbabilityDescription PhysicalProbabilitySystem
        PhysicalProbabilityState PhysicalProbabilityRepresentation
          PhysicalProbabilityAmplitude PhysicalProbabilityOutcome
            PhysicalProbabilityWeight PhysicalProbabilityRegime :=
  { physicalBornAmplitudeProbabilityContext with
    weightRepresentsOutcomeProbabilityAt :=
      fun weight outcome state description system regime =>
        match weight, outcome, state, description, system, regime with
        | .kennardPositionDensity, .selectedPosition,
            .gaussianWavepacket, .kennardFourier,
              .gaussianParticle, .simpleMotion => True
        | _, _, _, _, _, _ => False }

def physicalCalculatedWeightWithoutInterpretationModel :
    AmplitudeOutcomeProbabilityModel
      PhysicalProbabilityDescription PhysicalProbabilitySystem
        PhysicalProbabilityState PhysicalProbabilityRepresentation
          PhysicalProbabilityAmplitude PhysicalProbabilityOutcome
            PhysicalProbabilityWeight PhysicalProbabilityRegime :=
  physicalCalculatedWeightWithoutInterpretationContext.modelAt

def kennardAmplitudeProbabilityControlContext :
    AmplitudeOutcomeProbabilityContext
      PhysicalProbabilityDescription PhysicalProbabilitySystem
        PhysicalProbabilityState PhysicalProbabilityRepresentation
          PhysicalProbabilityAmplitude PhysicalProbabilityOutcome
            PhysicalProbabilityWeight PhysicalProbabilityRegime :=
  { physicalBornAmplitudeProbabilityContext with
    selectedDescription := .kennardFourier
    selectedSystem := .gaussianParticle
    selectedState := .gaussianWavepacket
    selectedRepresentation := .positionMomentumTransform
    selectedAmplitude := .kennardTransformAmplitude
    selectedOutcome := .selectedPosition
    selectedWeight := .kennardPositionDensity
    selectedRegime := .simpleMotion }

def kennardAmplitudeProbabilityControlModel :
    AmplitudeOutcomeProbabilityModel
      PhysicalProbabilityDescription PhysicalProbabilitySystem
        PhysicalProbabilityState PhysicalProbabilityRepresentation
          PhysicalProbabilityAmplitude PhysicalProbabilityOutcome
            PhysicalProbabilityWeight PhysicalProbabilityRegime :=
  kennardAmplitudeProbabilityControlContext.modelAt

theorem amplitude_probability_distinguishes_states_representations_outcomes_weights_and_controls :
    physicalBornAmplitudeProbabilityModel.state ≠
        kennardAmplitudeProbabilityControlModel.state ∧
      physicalBornAmplitudeProbabilityModel.representation ≠
          kennardAmplitudeProbabilityControlModel.representation ∧
        physicalBornAmplitudeProbabilityModel.amplitude ≠
            kennardAmplitudeProbabilityControlModel.amplitude ∧
          physicalBornAmplitudeProbabilityModel.outcome ≠
              kennardAmplitudeProbabilityControlModel.outcome ∧
            physicalBornAmplitudeProbabilityModel.weight ≠
                kennardAmplitudeProbabilityControlModel.weight ∧
              physicalAmplitudeWithoutCalculatedWeightModel.amplitudeAdmissibleAt
                  .bornScatteringAmplitude .scatteringChannelBasis
                    .elasticCollision ∧
                ¬physicalAmplitudeWithoutCalculatedWeightModel.weightCalculatedFromAmplitudeAt
                    .bornChannelWeight .bornScatteringAmplitude
                      .outgoingScatteringChannel .incidentChannelState
                        .scatteringChannelBasis .elasticCollision ∧
                  physicalCalculatedWeightWithoutInterpretationModel.weightCalculatedFromAmplitudeAt
                      .bornChannelWeight .bornScatteringAmplitude
                        .outgoingScatteringChannel .incidentChannelState
                          .scatteringChannelBasis .elasticCollision ∧
                    ¬physicalCalculatedWeightWithoutInterpretationModel.weightRepresentsOutcomeProbabilityAt
                        .bornChannelWeight .outgoingScatteringChannel
                          .incidentChannelState .bornScattering
                            .collisionAtom .elasticCollision ∧
                      physicalBornAmplitudeProbabilityContext.EstablishedAmplitudeOutcomeProbabilityAt
                          physicalBornAmplitudeProbabilityModel ∧
                        kennardAmplitudeProbabilityControlContext.EstablishedAmplitudeOutcomeProbabilityAt
                            kennardAmplitudeProbabilityControlModel := by
  simp [physicalBornAmplitudeProbabilityModel,
    kennardAmplitudeProbabilityControlModel,
    physicalAmplitudeWithoutCalculatedWeightModel,
    physicalCalculatedWeightWithoutInterpretationModel,
    physicalBornAmplitudeProbabilityContext,
    kennardAmplitudeProbabilityControlContext,
    physicalAmplitudeWithoutCalculatedWeightContext,
    physicalCalculatedWeightWithoutInterpretationContext,
    AmplitudeOutcomeProbabilityContext.EstablishedAmplitudeOutcomeProbabilityAt,
    AmplitudeOutcomeProbabilityContext.SelectedAmplitudeOutcomeSemanticsAt,
    AmplitudeOutcomeProbabilityModel.NonvacuousAmplitudeOutcomeProbabilityAt,
    AmplitudeOutcomeProbabilityContext.modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalProbabilitySource where
  | born1926
  | kennard1927
deriving DecidableEq, Repr

inductive PhysicalProbabilityDerivation where
  | normalizedStationaryEnsemble
  | asymptoticCollisionChannel
  | transformedContinuousAmplitude
deriving DecidableEq, Repr

inductive PhysicalProbabilitySourceBranch where
  | bornNormalizedDiscreteFrequencies
  | bornDirectionalSolidAngleWeight
  | bornInelasticEnergyAndChannelWeight
  | bornDeterministicWaveAndStochasticOutcome
  | kennardContinuousDensityAndInterval
  | kennardDualGaussianWidths
  | kennardRegularizedTransformationKernel
deriving DecidableEq, Repr

inductive PhysicalProbabilityScopeClaim where
  | normalizedChannelCoefficientsGiveEnsembleFrequencies
  | directionalScatteringWeightIncludesSolidAngle
  | inelasticChannelRetainsEnergyJumpAndWaveNumberFactor
  | continuousDensityNeedsAnObservationRegion
  | gaussianStateSaturatesCanonicalWidthBound
  | deltaKernelRequiresARegulatorAndLimit
  | deterministicWaveEvolutionFixesIndividualOutcome
  | predictiveStochasticityProvesOnticIndeterminism
  | pointwiseDensityIsAlreadyADimensionlessProbability
  | conjugateObservablesHaveSimultaneousExactOutcomes
  | regularizedKernelIsAnOrdinaryExactDeltaFunction
  | guidingWaveOntologyIsExperimentallyEstablished
deriving DecidableEq, Repr

/-- Source-shaped values are data; no desired physics conclusion is a field. -/
structure PhysicalProbabilitySourceReadout where
  source : PhysicalProbabilitySource
  derivation : PhysicalProbabilityDerivation
  branch : PhysicalProbabilitySourceBranch
  model :
    AmplitudeOutcomeProbabilityModel
      PhysicalProbabilityDescription PhysicalProbabilitySystem
        PhysicalProbabilityState PhysicalProbabilityRepresentation
          PhysicalProbabilityAmplitude PhysicalProbabilityOutcome
            PhysicalProbabilityWeight PhysicalProbabilityRegime
  amplitudeValue : Complex
  complementaryAmplitudeValue : Complex
  momentumAmplitudeValue : Complex
  selectedWeightValue : Real
  complementaryWeightValue : Real
  ensembleCountValue : Nat
  selectedChannelCountValue : Nat
  solidAngleElementValue : Real
  directionalWeightValue : Real
  planckConstantValue : Real
  electronMassValue : Real
  waveNumberValue : Real
  initialEnergyValue : Real
  atomicEnergyJumpValue : Real
  finalEnergyValue : Real
  inelasticWeightValue : Real
  positionDensityValue : Real
  momentumDensityValue : Real
  intervalWidthValue : Real
  intervalProbabilityValue : Real
  positionWidthValue : Real
  momentumWidthValue : Real
  reducedPlanckConstantValue : Real
  transformationNormalizationValue : Real
  deltaRegulatorWidthValue : Real
  deltaKernelNormalizationValue : Real
  normalizedCompleteBasisRetained : Bool
  outgoingAsymptoticsCalculated : Bool
  firstBornApproximationQualified : Bool
  deterministicWaveEvolutionRetained : Bool
  deterministicIndividualOutcomeEstablished : Bool
  frequencyInterpretationRetained : Bool
  finiteObservationRegionRetained : Bool
  alternativeRepresentationsRelated : Bool
  regularizedDeltaRetained : Bool
  deltaLimitRequired : Bool
  simultaneousSharpConjugatesEstablished : Bool
  literalWaveSubstanceEstablished : Bool

def PhysicalBornNormalizedDiscreteFrequenciesAt
    (readout : PhysicalProbabilitySourceReadout) : Prop :=
  readout.source = .born1926 ∧
    readout.derivation = .normalizedStationaryEnsemble ∧
      readout.branch = .bornNormalizedDiscreteFrequencies ∧
        readout.model = physicalBornAmplitudeProbabilityModel ∧
          readout.selectedWeightValue = Complex.normSq readout.amplitudeValue ∧
            readout.complementaryWeightValue =
                Complex.normSq readout.complementaryAmplitudeValue ∧
              readout.selectedWeightValue + readout.complementaryWeightValue = 1 ∧
                (readout.selectedChannelCountValue : Real) =
                    (readout.ensembleCountValue : Real) *
                      readout.selectedWeightValue ∧
                  0 < readout.ensembleCountValue ∧
                    readout.normalizedCompleteBasisRetained = true ∧
                      readout.frequencyInterpretationRetained = true

def PhysicalBornDirectionalSolidAngleWeightAt
    (readout : PhysicalProbabilitySourceReadout) : Prop :=
  readout.source = .born1926 ∧
    readout.derivation = .asymptoticCollisionChannel ∧
      readout.branch = .bornDirectionalSolidAngleWeight ∧
        readout.model = physicalBornAmplitudeProbabilityModel ∧
          0 < readout.solidAngleElementValue ∧
            readout.directionalWeightValue =
                Complex.normSq readout.amplitudeValue *
                  readout.solidAngleElementValue ∧
              readout.outgoingAsymptoticsCalculated = true ∧
                readout.firstBornApproximationQualified = true

def PhysicalBornInelasticEnergyAndChannelWeightAt
    (readout : PhysicalProbabilitySourceReadout) : Prop :=
  readout.source = .born1926 ∧
    readout.derivation = .asymptoticCollisionChannel ∧
      readout.branch = .bornInelasticEnergyAndChannelWeight ∧
        readout.model = physicalBornAmplitudeProbabilityModel ∧
          0 < readout.planckConstantValue ∧
            0 < readout.electronMassValue ∧
              0 < readout.waveNumberValue ∧
                readout.finalEnergyValue =
                    readout.planckConstantValue ^ 2 /
                        (8 * Real.pi ^ 2 * readout.electronMassValue) *
                      readout.waveNumberValue ^ 2 ∧
                  readout.finalEnergyValue =
                      readout.atomicEnergyJumpValue + readout.initialEnergyValue ∧
                    readout.inelasticWeightValue =
                        Real.pi ^ 2 * readout.waveNumberValue ^ 2 *
                          Complex.normSq readout.amplitudeValue ∧
                      readout.outgoingAsymptoticsCalculated = true

def PhysicalBornWaveEvolutionOutcomeBoundaryAt
    (readout : PhysicalProbabilitySourceReadout) : Prop :=
  readout.source = .born1926 ∧
    readout.derivation = .asymptoticCollisionChannel ∧
      readout.branch = .bornDeterministicWaveAndStochasticOutcome ∧
        0 < readout.selectedWeightValue ∧
          readout.selectedWeightValue < 1 ∧
            readout.deterministicWaveEvolutionRetained = true ∧
              readout.deterministicIndividualOutcomeEstablished = false ∧
                readout.literalWaveSubstanceEstablished = false

def PhysicalKennardContinuousDensityAndIntervalAt
    (readout : PhysicalProbabilitySourceReadout) : Prop :=
  readout.source = .kennard1927 ∧
    readout.derivation = .transformedContinuousAmplitude ∧
      readout.branch = .kennardContinuousDensityAndInterval ∧
        readout.model = kennardAmplitudeProbabilityControlModel ∧
          readout.positionDensityValue = Complex.normSq readout.amplitudeValue ∧
            0 < readout.intervalWidthValue ∧
              readout.intervalProbabilityValue =
                  readout.positionDensityValue * readout.intervalWidthValue ∧
                0 ≤ readout.intervalProbabilityValue ∧
                  readout.intervalProbabilityValue ≤ 1 ∧
                    readout.finiteObservationRegionRetained = true

def PhysicalKennardDualGaussianWidthsAt
    (readout : PhysicalProbabilitySourceReadout) : Prop :=
  readout.source = .kennard1927 ∧
    readout.derivation = .transformedContinuousAmplitude ∧
      readout.branch = .kennardDualGaussianWidths ∧
        readout.model = kennardAmplitudeProbabilityControlModel ∧
          readout.positionDensityValue = Complex.normSq readout.amplitudeValue ∧
            readout.momentumDensityValue =
                Complex.normSq readout.momentumAmplitudeValue ∧
              0 < readout.positionWidthValue ∧
                0 < readout.momentumWidthValue ∧
                  0 < readout.reducedPlanckConstantValue ∧
                    readout.positionWidthValue * readout.momentumWidthValue =
                        readout.reducedPlanckConstantValue / 2 ∧
                      readout.transformationNormalizationValue = 1 ∧
                        readout.alternativeRepresentationsRelated = true ∧
                          readout.simultaneousSharpConjugatesEstablished = false

def PhysicalKennardRegularizedTransformationKernelAt
    (readout : PhysicalProbabilitySourceReadout) : Prop :=
  readout.source = .kennard1927 ∧
    readout.derivation = .transformedContinuousAmplitude ∧
      readout.branch = .kennardRegularizedTransformationKernel ∧
        readout.model = kennardAmplitudeProbabilityControlModel ∧
          0 < readout.deltaRegulatorWidthValue ∧
            readout.deltaKernelNormalizationValue = 1 ∧
              readout.regularizedDeltaRetained = true ∧
                readout.deltaLimitRequired = true

def physicalBornNormalizedChannelReadout : PhysicalProbabilitySourceReadout where
  source := .born1926
  derivation := .normalizedStationaryEnsemble
  branch := .bornNormalizedDiscreteFrequencies
  model := physicalBornAmplitudeProbabilityModel
  amplitudeValue := (3 : Complex) / 5
  complementaryAmplitudeValue := (4 : Complex) / 5
  momentumAmplitudeValue := 1
  selectedWeightValue := 9 / 25
  complementaryWeightValue := 16 / 25
  ensembleCountValue := 25
  selectedChannelCountValue := 9
  solidAngleElementValue := 1 / 4
  directionalWeightValue := 9 / 100
  planckConstantValue := 2 * Real.pi
  electronMassValue := 2
  waveNumberValue := 2
  initialEnergyValue := 1 / 4
  atomicEnergyJumpValue := 3 / 4
  finalEnergyValue := 1
  inelasticWeightValue := 36 / 25 * Real.pi ^ 2
  positionDensityValue := 1 / 4
  momentumDensityValue := 1
  intervalWidthValue := 2
  intervalProbabilityValue := 1 / 2
  positionWidthValue := 1 / 2
  momentumWidthValue := 1
  reducedPlanckConstantValue := 1
  transformationNormalizationValue := 1
  deltaRegulatorWidthValue := 1 / 10
  deltaKernelNormalizationValue := 1
  normalizedCompleteBasisRetained := true
  outgoingAsymptoticsCalculated := true
  firstBornApproximationQualified := true
  deterministicWaveEvolutionRetained := true
  deterministicIndividualOutcomeEstablished := false
  frequencyInterpretationRetained := true
  finiteObservationRegionRetained := true
  alternativeRepresentationsRelated := true
  regularizedDeltaRetained := true
  deltaLimitRequired := true
  simultaneousSharpConjugatesEstablished := false
  literalWaveSubstanceEstablished := false

def physicalBornDirectionalWeightReadout :=
  { physicalBornNormalizedChannelReadout with
    derivation := .asymptoticCollisionChannel
    branch := .bornDirectionalSolidAngleWeight }

def physicalBornInelasticChannelReadout :=
  { physicalBornDirectionalWeightReadout with
    branch := .bornInelasticEnergyAndChannelWeight }

def physicalBornStochasticOutcomeReadout :=
  { physicalBornDirectionalWeightReadout with
    branch := .bornDeterministicWaveAndStochasticOutcome }

def physicalKennardIntervalProbabilityReadout :=
  { physicalBornNormalizedChannelReadout with
    source := .kennard1927
    derivation := .transformedContinuousAmplitude
    branch := .kennardContinuousDensityAndInterval
    model := kennardAmplitudeProbabilityControlModel
    amplitudeValue := (1 : Complex) / 2 }

def physicalKennardGaussianWidthReadout :=
  { physicalKennardIntervalProbabilityReadout with
    branch := .kennardDualGaussianWidths }

def physicalKennardRegulatedKernelReadout :=
  { physicalKennardIntervalProbabilityReadout with
    branch := .kennardRegularizedTransformationKernel }

def physicalBornUnsquaredAmplitudeControl :=
  { physicalBornNormalizedChannelReadout with selectedWeightValue := 3 / 5 }

def physicalBornMissingSolidAngleControl :=
  { physicalBornDirectionalWeightReadout with directionalWeightValue := 9 / 25 }

def physicalBornWrongEnergyJumpControl :=
  { physicalBornInelasticChannelReadout with atomicEnergyJumpValue := 1 / 2 }

def physicalBornMissingWaveNumberFactorControl :=
  { physicalBornInelasticChannelReadout with
    inelasticWeightValue := 9 / 25 * Real.pi ^ 2 }

def physicalBornDeterministicIndividualOutcomeControl :=
  { physicalBornStochasticOutcomeReadout with
    deterministicIndividualOutcomeEstablished := true }

def physicalKennardDensityAsIntervalProbabilityControl :=
  { physicalKennardIntervalProbabilityReadout with
    intervalProbabilityValue := 1 / 4 }

def physicalKennardWrongGaussianWidthControl :=
  { physicalKennardGaussianWidthReadout with momentumWidthValue := 2 }

def physicalKennardSimultaneousSharpOutcomesControl :=
  { physicalKennardGaussianWidthReadout with
    simultaneousSharpConjugatesEstablished := true }

def physicalKennardUnregularizedDeltaControl :=
  { physicalKennardRegulatedKernelReadout with deltaRegulatorWidthValue := 0 }

def physicalProbabilityPossibility :
    PossibilityStatusContext PhysicalProbabilityScopeClaim PhysicalProbabilitySource where
  consideredPossibleAt
    | .guidingWaveOntologyIsExperimentallyEstablished, .born1926 => True
    | _, _ => False

def physicalProbabilityEstablishment :
    EstablishmentStatusContext PhysicalProbabilityScopeClaim PhysicalProbabilitySource where
  establishedAt
    | .normalizedChannelCoefficientsGiveEnsembleFrequencies, .born1926 => True
    | .directionalScatteringWeightIncludesSolidAngle, .born1926 => True
    | .inelasticChannelRetainsEnergyJumpAndWaveNumberFactor, .born1926 => True
    | .continuousDensityNeedsAnObservationRegion, .kennard1927 => True
    | .gaussianStateSaturatesCanonicalWidthBound, .kennard1927 => True
    | .deltaKernelRequiresARegulatorAndLimit, .kennard1927 => True
    | _, _ => False

theorem physical_born_discrete_weights_are_normalized_squared_ensemble_frequencies :
    PhysicalBornNormalizedDiscreteFrequenciesAt physicalBornNormalizedChannelReadout ∧
      physicalBornNormalizedChannelReadout.selectedChannelCountValue = 9 := by
  norm_num [PhysicalBornNormalizedDiscreteFrequenciesAt,
    physicalBornNormalizedChannelReadout, Complex.normSq_apply]
  exact ⟨rfl, rfl⟩

theorem physical_born_directional_probability_retains_the_solid_angle_element :
    PhysicalBornDirectionalSolidAngleWeightAt physicalBornDirectionalWeightReadout ∧
      physicalBornDirectionalWeightReadout.directionalWeightValue = 9 / 100 := by
  norm_num [PhysicalBornDirectionalSolidAngleWeightAt,
    physicalBornDirectionalWeightReadout, physicalBornNormalizedChannelReadout,
    Complex.normSq_apply]

theorem physical_born_inelastic_channel_retains_energy_jump_and_pi_squared_factor :
    PhysicalBornInelasticEnergyAndChannelWeightAt physicalBornInelasticChannelReadout ∧
      physicalBornInelasticChannelReadout.finalEnergyValue = 1 := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  have kineticIdentity :
      (2 * Real.pi) ^ 2 / (8 * Real.pi ^ 2 * 2) * 2 ^ 2 = (1 : Real) := by
    field_simp
    ring
  constructor
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · change 0 < 2 * Real.pi
      positivity
    · change (0 : Real) < 2
      norm_num
    · change (0 : Real) < 2
      norm_num
    · change (1 : Real) = (2 * Real.pi) ^ 2 / (8 * Real.pi ^ 2 * 2) * 2 ^ 2
      exact kineticIdentity.symm
    · change (1 : Real) = 3 / 4 + 1 / 4
      norm_num
    · have amplitudeNorm : Complex.normSq ((3 : Complex) / 5) = (9 / 25 : Real) := by
        norm_num [Complex.normSq_apply]
      change (36 / 25 : Real) * Real.pi ^ 2 =
        Real.pi ^ 2 * (2 : Real) ^ 2 * Complex.normSq ((3 : Complex) / 5)
      rw [amplitudeNorm]
      ring
  · rfl

theorem physical_kennard_probability_density_becomes_probability_only_on_a_region :
    PhysicalKennardContinuousDensityAndIntervalAt
        physicalKennardIntervalProbabilityReadout ∧
      physicalKennardIntervalProbabilityReadout.positionDensityValue ≠
        physicalKennardIntervalProbabilityReadout.intervalProbabilityValue := by
  norm_num [PhysicalKennardContinuousDensityAndIntervalAt,
    physicalKennardIntervalProbabilityReadout, physicalBornNormalizedChannelReadout,
    Complex.normSq_apply]

theorem physical_kennard_dual_gaussian_widths_saturate_hbar_over_two :
    PhysicalKennardDualGaussianWidthsAt physicalKennardGaussianWidthReadout ∧
      physicalKennardGaussianWidthReadout.positionWidthValue *
          physicalKennardGaussianWidthReadout.momentumWidthValue = 1 / 2 := by
  norm_num [PhysicalKennardDualGaussianWidthsAt,
    physicalKennardGaussianWidthReadout, physicalKennardIntervalProbabilityReadout,
    physicalBornNormalizedChannelReadout, Complex.normSq_apply]

theorem physical_kennard_transformation_kernel_requires_a_normalized_regulator :
    PhysicalKennardRegularizedTransformationKernelAt
        physicalKennardRegulatedKernelReadout ∧
      0 < physicalKennardRegulatedKernelReadout.deltaRegulatorWidthValue := by
  norm_num [PhysicalKennardRegularizedTransformationKernelAt,
    physicalKennardRegulatedKernelReadout, physicalKennardIntervalProbabilityReadout,
    physicalBornNormalizedChannelReadout]

theorem born_squared_weight_solid_angle_energy_jump_and_channel_factor_are_independent :
    PhysicalBornNormalizedDiscreteFrequenciesAt physicalBornNormalizedChannelReadout ∧
      ¬PhysicalBornNormalizedDiscreteFrequenciesAt
          physicalBornUnsquaredAmplitudeControl ∧
        PhysicalBornDirectionalSolidAngleWeightAt physicalBornDirectionalWeightReadout ∧
          ¬PhysicalBornDirectionalSolidAngleWeightAt
              physicalBornMissingSolidAngleControl ∧
            PhysicalBornInelasticEnergyAndChannelWeightAt
                physicalBornInelasticChannelReadout ∧
              ¬PhysicalBornInelasticEnergyAndChannelWeightAt
                  physicalBornWrongEnergyJumpControl ∧
                ¬PhysicalBornInelasticEnergyAndChannelWeightAt
                  physicalBornMissingWaveNumberFactorControl := by
  have normalized :=
    physical_born_discrete_weights_are_normalized_squared_ensemble_frequencies.1
  have directional :=
    physical_born_directional_probability_retains_the_solid_angle_element.1
  have inelastic :=
    physical_born_inelastic_channel_retains_energy_jump_and_pi_squared_factor.1
  refine ⟨normalized, ?_, directional, ?_, inelastic, ?_, ?_⟩
  · norm_num [PhysicalBornNormalizedDiscreteFrequenciesAt,
      physicalBornUnsquaredAmplitudeControl, physicalBornNormalizedChannelReadout,
      Complex.normSq_apply]
  · norm_num [PhysicalBornDirectionalSolidAngleWeightAt,
      physicalBornMissingSolidAngleControl, physicalBornDirectionalWeightReadout,
      physicalBornNormalizedChannelReadout, Complex.normSq_apply]
  · norm_num [PhysicalBornInelasticEnergyAndChannelWeightAt,
      physicalBornWrongEnergyJumpControl, physicalBornInelasticChannelReadout,
      physicalBornDirectionalWeightReadout, physicalBornNormalizedChannelReadout]
  · intro wrong
    have piNonzero : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have weight := wrong.2.2.2.2.2.2.2.2.2.1
    norm_num [physicalBornMissingWaveNumberFactorControl,
      physicalBornInelasticChannelReadout, physicalBornDirectionalWeightReadout,
      physicalBornNormalizedChannelReadout, Complex.normSq_apply] at weight
    nlinarith [sq_pos_of_ne_zero piNonzero]

theorem kennard_density_interval_gaussian_widths_and_delta_regulator_are_independent :
    PhysicalKennardContinuousDensityAndIntervalAt
        physicalKennardIntervalProbabilityReadout ∧
      ¬PhysicalKennardContinuousDensityAndIntervalAt
          physicalKennardDensityAsIntervalProbabilityControl ∧
        PhysicalKennardDualGaussianWidthsAt physicalKennardGaussianWidthReadout ∧
          ¬PhysicalKennardDualGaussianWidthsAt physicalKennardWrongGaussianWidthControl ∧
            ¬PhysicalKennardDualGaussianWidthsAt
                physicalKennardSimultaneousSharpOutcomesControl ∧
              PhysicalKennardRegularizedTransformationKernelAt
                  physicalKennardRegulatedKernelReadout ∧
                ¬PhysicalKennardRegularizedTransformationKernelAt
                  physicalKennardUnregularizedDeltaControl := by
  have interval :=
    physical_kennard_probability_density_becomes_probability_only_on_a_region.1
  have gaussian := physical_kennard_dual_gaussian_widths_saturate_hbar_over_two.1
  have kernel :=
    physical_kennard_transformation_kernel_requires_a_normalized_regulator.1
  refine ⟨interval, ?_, gaussian, ?_, ?_, kernel, ?_⟩
  · norm_num [PhysicalKennardContinuousDensityAndIntervalAt,
      physicalKennardDensityAsIntervalProbabilityControl,
      physicalKennardIntervalProbabilityReadout,
      physicalBornNormalizedChannelReadout]
  · norm_num [PhysicalKennardDualGaussianWidthsAt,
      physicalKennardWrongGaussianWidthControl, physicalKennardGaussianWidthReadout,
      physicalKennardIntervalProbabilityReadout,
      physicalBornNormalizedChannelReadout]
  · simp [PhysicalKennardDualGaussianWidthsAt,
      physicalKennardSimultaneousSharpOutcomesControl,
      physicalKennardGaussianWidthReadout, physicalKennardIntervalProbabilityReadout,
      physicalBornNormalizedChannelReadout]
  · norm_num [PhysicalKennardRegularizedTransformationKernelAt,
      physicalKennardUnregularizedDeltaControl, physicalKennardRegulatedKernelReadout,
      physicalKennardIntervalProbabilityReadout,
      physicalBornNormalizedChannelReadout]

theorem amplitude_probability_source_overclaims_remain_epistemically_unestablished :
    physicalProbabilityPossibility.consideredPossibleAt
        .guidingWaveOntologyIsExperimentallyEstablished .born1926 ∧
      ¬physicalProbabilityEstablishment.establishedAt
          .guidingWaveOntologyIsExperimentallyEstablished .born1926 ∧
        ¬physicalProbabilityEstablishment.establishedAt
            .deterministicWaveEvolutionFixesIndividualOutcome .born1926 ∧
          ¬physicalProbabilityEstablishment.establishedAt
              .predictiveStochasticityProvesOnticIndeterminism .born1926 ∧
            ¬physicalProbabilityEstablishment.establishedAt
                .pointwiseDensityIsAlreadyADimensionlessProbability .kennard1927 ∧
              ¬physicalProbabilityEstablishment.establishedAt
                  .conjugateObservablesHaveSimultaneousExactOutcomes .kennard1927 ∧
                ¬physicalProbabilityEstablishment.establishedAt
                  .regularizedKernelIsAnOrdinaryExactDeltaFunction .kennard1927 := by
  simp [physicalProbabilityPossibility, physicalProbabilityEstablishment]

theorem amplitude_probability_sources_distinguish_channel_frequencies_inelastic_factors_continuous_density_and_scope :
    PhysicalBornNormalizedDiscreteFrequenciesAt physicalBornNormalizedChannelReadout ∧
      PhysicalBornDirectionalSolidAngleWeightAt physicalBornDirectionalWeightReadout ∧
        PhysicalBornInelasticEnergyAndChannelWeightAt
            physicalBornInelasticChannelReadout ∧
          PhysicalBornWaveEvolutionOutcomeBoundaryAt
              physicalBornStochasticOutcomeReadout ∧
            PhysicalKennardContinuousDensityAndIntervalAt
                physicalKennardIntervalProbabilityReadout ∧
              PhysicalKennardDualGaussianWidthsAt physicalKennardGaussianWidthReadout ∧
                PhysicalKennardRegularizedTransformationKernelAt
                    physicalKennardRegulatedKernelReadout ∧
                  ¬PhysicalBornWaveEvolutionOutcomeBoundaryAt
                      physicalBornDeterministicIndividualOutcomeControl ∧
                    physicalProbabilityPossibility.consideredPossibleAt
                        .guidingWaveOntologyIsExperimentallyEstablished .born1926 ∧
                      ¬physicalProbabilityEstablishment.establishedAt
                        .guidingWaveOntologyIsExperimentallyEstablished .born1926 := by
  refine ⟨physical_born_discrete_weights_are_normalized_squared_ensemble_frequencies.1,
    physical_born_directional_probability_retains_the_solid_angle_element.1,
    physical_born_inelastic_channel_retains_energy_jump_and_pi_squared_factor.1,
    ?_, physical_kennard_probability_density_becomes_probability_only_on_a_region.1,
    physical_kennard_dual_gaussian_widths_saturate_hbar_over_two.1,
    physical_kennard_transformation_kernel_requires_a_normalized_regulator.1,
    ?_, amplitude_probability_source_overclaims_remain_epistemically_unestablished.1,
    amplitude_probability_source_overclaims_remain_epistemically_unestablished.2.1⟩
  · norm_num [PhysicalBornWaveEvolutionOutcomeBoundaryAt,
      physicalBornStochasticOutcomeReadout, physicalBornDirectionalWeightReadout,
      physicalBornNormalizedChannelReadout]
  · simp [PhysicalBornWaveEvolutionOutcomeBoundaryAt,
      physicalBornDeterministicIndividualOutcomeControl,
      physicalBornStochasticOutcomeReadout, physicalBornDirectionalWeightReadout,
      physicalBornNormalizedChannelReadout]

end

end AmplitudeOutcomeProbabilityCountermodels

end PhysicsLogic.Framework
