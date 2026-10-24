import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Gravitational Frequency-Shift Semantics

Einstein 1911 and Einstein 1916 independently use the same narrow physical
inference. In a declared approximation regime, a signal is compared between
two physically distinct stationary locations using clocks of the same local
construction. A paper-local calculation establishes a frequency shift relative
to those local clocks. Separate physical bridges interpret that relation as a
difference of clock rates and as a spectral displacement.

The ordinary route does not identify the two paper-local calculations. A
separate value-bearing source readout retains Einstein 1911's accelerated
Doppler and potential formulas, Einstein 1916's static metric and clock
normalization, the local-versus-coordinate speed distinction, and the
unresolved observational limitations in both original papers.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uRegime uLocation uSignal uPhenomenon uTheory uWorld
  uDerivation

/--
Proof-free ordinary structure for the shared gravitational frequency-shift
explanation. It retains the stationary two-location comparison and signal
transfer, but no paper-local derivation and none of the frequency, clock-rate,
or spectral outputs.
-/
structure GravitationalFrequencyComparisonConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Location : Type uLocation)
    (Signal : Type uSignal) where
  description : Description
  regime : Regime
  emitter : Location
  receiver : Location
  signal : Signal
  validAt : Description → Regime → Prop
  staticGravitationalComparison : Location → Location → Regime → Prop
  sameKindLocalClocks : Location → Location → Regime → Prop
  signalTransferred : Signal → Location → Location → Regime → Prop

/--
Source-sensitive refinement of the ordinary frequency-comparison constraint.
It adds one typed paper-local derivation and a proposition-valued realization
relation whose selected instance requires separate evidence.
-/
structure GravitationalFrequencyComparisonSourceConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Location : Type uLocation)
    (Signal : Type uSignal)
    (Derivation : Type uDerivation) where
  comparisonConstraint :
    GravitationalFrequencyComparisonConstraint Description Regime Location Signal
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The local-clock and spectral-shift phenomenon kept distinct from the source
calculation that earns it. The relation families distinguish a frequency
comparison from its clock-rate and spectral interpretations.
-/
structure GravitationalClockAndSpectralShiftPhenomenon
    (Regime : Type uRegime)
    (Location : Type uLocation)
    (Signal : Type uSignal)
    (Phenomenon : Type uPhenomenon) where
  regime : Regime
  emitter : Location
  receiver : Location
  signal : Signal
  phenomenon : Phenomenon
  frequencyShiftRelativeToLocalClocks :
    Signal → Location → Location → Regime → Prop
  localClockRatesDiffer : Location → Location → Regime → Prop
  spectralShiftPredicted :
    Phenomenon → Signal → Location → Location → Regime → Prop

/--
The proof-free comparison model fixes the six selected physical objects and
retains all seven relation families used by the shared route. It stores no
proof of validity, a frequency result, or either physical interpretation.
-/
structure GravitationalFrequencyShiftModel
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Location : Type uLocation)
    (Signal : Type uSignal)
    (Phenomenon : Type uPhenomenon) where
  description : Description
  regime : Regime
  emitter : Location
  receiver : Location
  signal : Signal
  phenomenon : Phenomenon
  validAt : Description → Regime → Prop
  staticGravitationalComparison : Location → Location → Regime → Prop
  sameKindLocalClocks : Location → Location → Regime → Prop
  signalTransferred : Signal → Location → Location → Regime → Prop
  frequencyShiftRelativeToLocalClocks :
    Signal → Location → Location → Regime → Prop
  localClockRatesDiffer : Location → Location → Regime → Prop
  spectralShiftPredicted :
    Phenomenon → Signal → Location → Location → Regime → Prop

namespace GravitationalFrequencyShiftModel

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {Location : Type uLocation}
  {Signal : Type uSignal}
  {Phenomenon : Type uPhenomenon}

/--
The complete inhabited frequency-shift route, stated directly on the six
selected physical values and all seven retained relation families. Unlike the
implication-valued calculation and interpretation bridges, every setup
condition and every physical output holds at one selected model.
-/
def NonvacuousGravitationalFrequencyShiftAt
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon) : Prop :=
  model.validAt model.description model.regime ∧
    model.emitter ≠ model.receiver ∧
      model.staticGravitationalComparison
        model.emitter model.receiver model.regime ∧
        model.sameKindLocalClocks
          model.emitter model.receiver model.regime ∧
          model.signalTransferred
            model.signal model.emitter model.receiver model.regime ∧
            model.frequencyShiftRelativeToLocalClocks
              model.signal model.emitter model.receiver model.regime ∧
              model.localClockRatesDiffer
                model.emitter model.receiver model.regime ∧
                model.spectralShiftPredicted
                  model.phenomenon model.signal model.emitter
                    model.receiver model.regime

/-- The ordinary comparison constraint selected by one model. -/
def selectedGravitationalFrequencyComparisonConstraint
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon) :
    GravitationalFrequencyComparisonConstraint
      Description Regime Location Signal where
  description := model.description
  regime := model.regime
  emitter := model.emitter
  receiver := model.receiver
  signal := model.signal
  validAt := model.validAt
  staticGravitationalComparison := model.staticGravitationalComparison
  sameKindLocalClocks := model.sameKindLocalClocks
  signalTransferred := model.signalTransferred

/-- The source-sensitive comparison constraint selected by one model. -/
def selectedGravitationalFrequencyComparisonSourceConstraint
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    GravitationalFrequencyComparisonSourceConstraint
      Description Regime Location Signal Derivation where
  comparisonConstraint := model.selectedGravitationalFrequencyComparisonConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The output-side clock and spectral phenomenon selected by one model. -/
def selectedGravitationalClockAndSpectralShiftPhenomenon
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon) :
    GravitationalClockAndSpectralShiftPhenomenon
      Regime Location Signal Phenomenon where
  regime := model.regime
  emitter := model.emitter
  receiver := model.receiver
  signal := model.signal
  phenomenon := model.phenomenon
  frequencyShiftRelativeToLocalClocks :=
    model.frequencyShiftRelativeToLocalClocks
  localClockRatesDiffer := model.localClockRatesDiffer
  spectralShiftPredicted := model.spectralShiftPredicted

/-- Direct occurrence of the selected clock and spectral-shift phenomenon. -/
def SelectedGravitationalClockAndSpectralShiftPhenomenonAt
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon) : Prop :=
  model.frequencyShiftRelativeToLocalClocks
      model.signal model.emitter model.receiver model.regime ∧
    model.localClockRatesDiffer
        model.emitter model.receiver model.regime ∧
      model.spectralShiftPredicted
        model.phenomenon model.signal model.emitter model.receiver model.regime

end GravitationalFrequencyShiftModel

/-- A paper-local theory role paired with the selected comparison model. -/
structure GravitationalFrequencyShiftTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Location : Type uLocation)
    (Signal : Type uSignal)
    (Phenomenon : Type uPhenomenon) where
  theory : Theory
  model :
    GravitationalFrequencyShiftModel
      Description Regime Location Signal Phenomenon

/--
A paper-local represented-world role kept distinct from both the comparison
model and the theory describing it.
-/
structure GravitationalFrequencyShiftWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Location : Type uLocation)
    (Signal : Type uSignal)
    (Phenomenon : Type uPhenomenon) where
  world : World
  model :
    GravitationalFrequencyShiftModel
      Description Regime Location Signal Phenomenon

/--
The complete claim vocabulary for one selected frequency comparison. The
same model-level frequency relation requires different transfer bridges for
its clock-rate and spectral interpretations.
-/
inductive GravitationalFrequencyShiftClaim where
  | selectedGravitationalFrequencyShiftSemantics
  | comparisonSetup
  | frequencyShiftCalculation
  | clockRateInterpretation
  | spectralShiftInterpretation
  | routeApplicable
  | frequencyRelation
  | clockRateDifference
  | spectralShift
  | establishedFrequencyShift
deriving DecidableEq, Repr

/--
Paper-local interpretation of the selected frequency comparison.

The shared framework neither identifies a comparison with a gravitational
theory nor declares which clocks, signal, and phenomenon it represents.
-/
structure GravitationalFrequencyShiftInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Location : Type uLocation)
    (Signal : Type uSignal)
    (Phenomenon : Type uPhenomenon) where
  theoryUsesFrequencyShiftModel :
    Theory →
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon → Prop
  frequencyShiftModelRepresentsWorld :
    GravitationalFrequencyShiftModel
      Description Regime Location Signal Phenomenon →
        World → Prop
  theoryClaim :
    Theory →
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon →
          GravitationalFrequencyShiftClaim → Prop
  physicalClaim :
    World →
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon →
          GravitationalFrequencyShiftClaim → Prop

def gravitationalFrequencyShiftTheoryAt
    {Theory : Type uTheory}
    {Description : Type uDescription}
    {Regime : Type uRegime}
    {Location : Type uLocation}
    {Signal : Type uSignal}
    {Phenomenon : Type uPhenomenon}
    (theory : Theory)
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon) :
    GravitationalFrequencyShiftTheory
      Theory Description Regime Location Signal Phenomenon :=
  ⟨theory, model⟩

def gravitationalFrequencyShiftWorldAt
    {World : Type uWorld}
    {Description : Type uDescription}
    {Regime : Type uRegime}
    {Location : Type uLocation}
    {Signal : Type uSignal}
    {Phenomenon : Type uPhenomenon}
    (world : World)
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon) :
    GravitationalFrequencyShiftWorld
      World Description Regime Location Signal Phenomenon :=
  ⟨world, model⟩

structure GravitationalFrequencyShiftContext
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Location : Type uLocation)
    (Signal : Type uSignal)
    (Phenomenon : Type uPhenomenon) where
  selectedDescription : Description
  selectedRegime : Regime
  selectedEmitter : Location
  selectedReceiver : Location
  selectedSignal : Signal
  selectedPhenomenon : Phenomenon
  validity : ValidityContext Description Regime
  staticGravitationalComparison :
    Location → Location → Regime → Prop
  sameKindLocalClocks :
    Location → Location → Regime → Prop
  signalTransferred :
    Signal → Location → Location → Regime → Prop
  frequencyShiftRelativeToLocalClocks :
    Signal → Location → Location → Regime → Prop
  localClockRatesDiffer :
    Location → Location → Regime → Prop
  spectralShiftPredicted :
    Phenomenon → Signal → Location → Location → Regime → Prop

namespace GravitationalFrequencyShiftContext

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {Location : Type uLocation}
  {Signal : Type uSignal}
  {Phenomenon : Type uPhenomenon}
  (context :
    GravitationalFrequencyShiftContext
      Description Regime Location Signal Phenomenon)

def FrequencyComparisonSetupAt
    (description : Description)
    (emitter receiver : Location)
    (signal : Signal) (regime : Regime) : Prop :=
  context.validity.validAt description regime ∧
    emitter ≠ receiver ∧
      context.staticGravitationalComparison emitter receiver regime ∧
        context.sameKindLocalClocks emitter receiver regime ∧
          context.signalTransferred signal emitter receiver regime

/--
The paper-local physical calculation that turns the stationary comparison
setup into a frequency relation. Naming the setup does not perform this
calculation.
-/
def FrequencyShiftCalculationBridgeAt
    (description : Description)
    (emitter receiver : Location)
    (signal : Signal) (regime : Regime) : Prop :=
  context.FrequencyComparisonSetupAt
      description emitter receiver signal regime →
    context.frequencyShiftRelativeToLocalClocks
      signal emitter receiver regime

/--
The interpretation of the frequency comparison as unequal rates of the two
local clocks. The frequency relation alone does not identify this clock
interpretation.
-/
def ClockRateInterpretationBridgeAt
    (description : Description)
    (emitter receiver : Location)
    (signal : Signal) (regime : Regime) : Prop :=
  context.FrequencyComparisonSetupAt
      description emitter receiver signal regime →
    context.frequencyShiftRelativeToLocalClocks
        signal emitter receiver regime →
      context.localClockRatesDiffer emitter receiver regime

/--
The physical bridge from the local-clock frequency comparison to the selected
spectral displacement.
-/
def SpectralShiftInterpretationBridgeAt
    (description : Description)
    (emitter receiver : Location)
    (signal : Signal) (phenomenon : Phenomenon)
    (regime : Regime) : Prop :=
  context.FrequencyComparisonSetupAt
      description emitter receiver signal regime →
    context.frequencyShiftRelativeToLocalClocks
        signal emitter receiver regime →
      context.spectralShiftPredicted
        phenomenon signal emitter receiver regime

/--
The proof-free model selected by this context at the declared physical
objects. Every relation family used by the shared route is retained exactly.
-/
def modelAt
    (description : Description)
    (emitter receiver : Location)
    (signal : Signal) (phenomenon : Phenomenon)
    (regime : Regime) :
    GravitationalFrequencyShiftModel
      Description Regime Location Signal Phenomenon where
  description := description
  regime := regime
  emitter := emitter
  receiver := receiver
  signal := signal
  phenomenon := phenomenon
  validAt := context.validity.validAt
  staticGravitationalComparison := context.staticGravitationalComparison
  sameKindLocalClocks := context.sameKindLocalClocks
  signalTransferred := context.signalTransferred
  frequencyShiftRelativeToLocalClocks :=
    context.frequencyShiftRelativeToLocalClocks
  localClockRatesDiffer := context.localClockRatesDiffer
  spectralShiftPredicted := context.spectralShiftPredicted

/--
The unique frequency-shift model fixed by the context's six selected physical
objects and seven route-used relation families.
-/
def selectedModel :
    GravitationalFrequencyShiftModel
      Description Regime Location Signal Phenomenon :=
  context.modelAt context.selectedDescription context.selectedEmitter
    context.selectedReceiver context.selectedSignal context.selectedPhenomenon
      context.selectedRegime

/--
The selected model is exactly the context-owned model. This certificate
supplies no setup, calculation, interpretation, route, or frequency-shift
conclusion.
-/
def SelectedGravitationalFrequencyShiftSemanticsAt
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon) : Prop :=
  model = context.selectedModel

/--
The exact selected stationary comparison before any frequency, clock-rate, or
spectral output is assumed.
-/
def SelectedFrequencyComparisonSetupAt
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon) : Prop :=
  context.SelectedGravitationalFrequencyShiftSemanticsAt model ∧
    context.FrequencyComparisonSetupAt
      model.description model.emitter model.receiver model.signal model.regime

def FrequencyShiftRouteApplicableAt
    (description : Description)
    (emitter receiver : Location)
    (signal : Signal) (phenomenon : Phenomenon)
    (regime : Regime) : Prop :=
  context.SelectedGravitationalFrequencyShiftSemanticsAt
      (context.modelAt
        description emitter receiver signal phenomenon regime) ∧
    context.FrequencyComparisonSetupAt
        description emitter receiver signal regime ∧
      context.FrequencyShiftCalculationBridgeAt
          description emitter receiver signal regime ∧
        context.ClockRateInterpretationBridgeAt
            description emitter receiver signal regime ∧
          context.SpectralShiftInterpretationBridgeAt
            description emitter receiver signal phenomenon regime

/-!
This structural explanation is bounded by the repeated physical dependency:
an exact stationary comparison and complete shared route produce a local-clock
frequency relation, which supports distinct clock-rate and spectral
interpretations. Einstein's accelerated-frame Doppler derivation and
static-metric derivation remain different source-sensitive tokens and
relations in their paper adapters.
-/
def toStructuralExplanationContext
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon) :
    StructuralExplanationContext
      (GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon)
      (GravitationalFrequencyComparisonConstraint
        Description Regime Location Signal)
      (GravitationalClockAndSpectralShiftPhenomenon
        Regime Location Signal Phenomenon)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedGravitationalFrequencyComparisonConstraint ∧
        regime = model.regime ∧
          context.SelectedGravitationalFrequencyShiftSemanticsAt candidate ∧
            context.FrequencyShiftRouteApplicableAt
              candidate.description candidate.emitter candidate.receiver
                candidate.signal candidate.phenomenon candidate.regime
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedGravitationalClockAndSpectralShiftPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedGravitationalClockAndSpectralShiftPhenomenonAt

/--
The complete shared route ordinarily explains the selected local-clock and
spectral-shift phenomenon without retaining paper provenance.
-/
def DirectStructuralGravitationalFrequencyShiftExplanationAt
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedGravitationalClockAndSpectralShiftPhenomenon model.regime

/--
Source-sensitive structural semantics retain the ordinary comparison and route
while independently requiring one typed paper-local derivation.
-/
def toSourceSensitiveStructuralExplanationContext
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon)
      (GravitationalFrequencyComparisonSourceConstraint
        Description Regime Location Signal Derivation)
      (GravitationalClockAndSpectralShiftPhenomenon
        Regime Location Signal Phenomenon)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedGravitationalFrequencyComparisonSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedGravitationalFrequencyComparisonConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive explanation retaining one paper-local derivation. -/
def DirectSourceStructuralGravitationalFrequencyShiftExplanationAt
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedGravitationalClockAndSpectralShiftPhenomenon model.regime

def EstablishedGravitationalFrequencyShiftAt
    (description : Description)
    (emitter receiver : Location)
    (signal : Signal) (phenomenon : Phenomenon)
    (regime : Regime) : Prop :=
  context.SelectedGravitationalFrequencyShiftSemanticsAt
      (context.modelAt
        description emitter receiver signal phenomenon regime) ∧
    GravitationalFrequencyShiftModel.NonvacuousGravitationalFrequencyShiftAt
      (context.modelAt
        description emitter receiver signal phenomenon regime)

theorem established_shift_iff_selected_nonvacuous
    (description : Description)
    (emitter receiver : Location)
    (signal : Signal) (phenomenon : Phenomenon)
    (regime : Regime) :
    context.EstablishedGravitationalFrequencyShiftAt
        description emitter receiver signal phenomenon regime ↔
      context.SelectedGravitationalFrequencyShiftSemanticsAt
          (context.modelAt
            description emitter receiver signal phenomenon regime) ∧
        GravitationalFrequencyShiftModel.NonvacuousGravitationalFrequencyShiftAt
          (context.modelAt
            description emitter receiver signal phenomenon regime) :=
  Iff.rfl

def ClaimHoldsAt
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon)
    (claim : GravitationalFrequencyShiftClaim) : Prop :=
  match claim with
  | .selectedGravitationalFrequencyShiftSemantics =>
      context.SelectedGravitationalFrequencyShiftSemanticsAt model
  | .comparisonSetup =>
      context.FrequencyComparisonSetupAt
        model.description model.emitter model.receiver model.signal
          model.regime
  | .frequencyShiftCalculation =>
      context.FrequencyShiftCalculationBridgeAt
        model.description model.emitter model.receiver model.signal
          model.regime
  | .clockRateInterpretation =>
      context.ClockRateInterpretationBridgeAt
        model.description model.emitter model.receiver model.signal
          model.regime
  | .spectralShiftInterpretation =>
      context.SpectralShiftInterpretationBridgeAt
        model.description model.emitter model.receiver model.signal
          model.phenomenon model.regime
  | .routeApplicable =>
      context.FrequencyShiftRouteApplicableAt
        model.description model.emitter model.receiver model.signal
          model.phenomenon model.regime
  | .frequencyRelation =>
      context.frequencyShiftRelativeToLocalClocks
        model.signal model.emitter model.receiver model.regime
  | .clockRateDifference =>
      context.localClockRatesDiffer
        model.emitter model.receiver model.regime
  | .spectralShift =>
      context.spectralShiftPredicted
        model.phenomenon model.signal model.emitter model.receiver model.regime
  | .establishedFrequencyShift =>
      context.EstablishedGravitationalFrequencyShiftAt
        model.description model.emitter model.receiver model.signal
          model.phenomenon model.regime

/--
Interpret the selected frequency comparison without identifying it with a
gravitational theory or represented clocks and signals.
-/
def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      GravitationalFrequencyShiftInterpretation
        Theory World Description Regime Location Signal Phenomenon) :
    TheoryModelContext
      (GravitationalFrequencyShiftWorld
        World Description Regime Location Signal Phenomenon)
      (GravitationalFrequencyShiftTheory
        Theory Description Regime Location Signal Phenomenon)
      (GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon)
      GravitationalFrequencyShiftClaim
      Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedFrequencyComparisonSetupAt model ∧
        interpretation.theoryUsesFrequencyShiftModel
          theory.theory model
  represents model world _ :=
    model = world.model ∧
      context.SelectedFrequencyComparisonSetupAt model ∧
        interpretation.frequencyShiftModelRepresentsWorld
          model world.world
  modelEntails model claim _ :=
    context.SelectedGravitationalFrequencyShiftSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _regime :=
    interpretation.theoryUsesFrequencyShiftModel
        theory.theory theory.model ∧
      interpretation.theoryClaim
        theory.theory theory.model claim
  trueIn world claim _regime :=
    interpretation.frequencyShiftModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim
        world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      GravitationalFrequencyShiftInterpretation
        Theory World Description Regime Location Signal Phenomenon)
    (theory : Theory)
    (world : World)
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (gravitationalFrequencyShiftTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (gravitationalFrequencyShiftWorldAt world model) ()

/--
Ground the exact selected stationary comparison using paper-local theory use,
world representation, and conditional claim-transfer bridges. No frequency,
clock-rate, spectral, route, or established-result output is assumed.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      GravitationalFrequencyShiftInterpretation
        Theory World Description Regime Location Signal Phenomenon)
    {theory : Theory}
    {world : World}
    {model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon}
    (selectedSetup :
      context.SelectedFrequencyComparisonSetupAt model)
    (theoryUse :
      interpretation.theoryUsesFrequencyShiftModel theory model)
    (worldRepresentation :
      interpretation.frequencyShiftModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (gravitationalFrequencyShiftTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (gravitationalFrequencyShiftWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_frequency_comparison_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      GravitationalFrequencyShiftInterpretation
        Theory World Description Regime Location Signal Phenomenon}
    {theory : Theory}
    {world : World}
    {model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedFrequencyComparisonSetupAt model :=
  grounding.1.1.2.1

def TheoryModelGroundedGravitationalFrequencyShiftAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      GravitationalFrequencyShiftInterpretation
        Theory World Description Regime Location Signal Phenomenon)
    (theory : Theory)
    (world : World)
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon) : Prop :=
  context.EstablishedGravitationalFrequencyShiftAt
      model.description model.emitter model.receiver model.signal
        model.phenomenon model.regime ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

theorem setup_and_bridges_make_frequency_shift_route_applicable
    {description : Description}
    {emitter receiver : Location}
    {signal : Signal} {phenomenon : Phenomenon}
    {regime : Regime}
    (selected :
      context.SelectedGravitationalFrequencyShiftSemanticsAt
        (context.modelAt
          description emitter receiver signal phenomenon regime))
    (setup :
      context.FrequencyComparisonSetupAt
        description emitter receiver signal regime)
    (calculation :
      context.FrequencyShiftCalculationBridgeAt
        description emitter receiver signal regime)
    (clockBridge :
      context.ClockRateInterpretationBridgeAt
        description emitter receiver signal regime)
    (spectralBridge :
      context.SpectralShiftInterpretationBridgeAt
        description emitter receiver signal phenomenon regime) :
    context.FrequencyShiftRouteApplicableAt
      description emitter receiver signal phenomenon regime :=
  ⟨selected, setup, calculation, clockBridge, spectralBridge⟩

theorem applicable_route_establishes_gravitational_frequency_shift
    {description : Description}
    {emitter receiver : Location}
    {signal : Signal} {phenomenon : Phenomenon}
    {regime : Regime}
    (applicable :
      context.FrequencyShiftRouteApplicableAt
        description emitter receiver signal phenomenon regime) :
    context.EstablishedGravitationalFrequencyShiftAt
      description emitter receiver signal phenomenon regime := by
  rcases applicable with
    ⟨selected, setup, calculation, clockBridge, spectralBridge⟩
  have frequencyShift := calculation setup
  exact
    ⟨selected, setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
      setup.2.2.2.2, frequencyShift,
      clockBridge setup frequencyShift,
      spectralBridge setup frequencyShift⟩

/--
The applicable route directly exhibits the output-side phenomenon by applying
the calculation and the two interpretation bridges in source order. It does
not pass through the packaged established result.
-/
theorem applicable_route_exhibits_clock_and_spectral_shift_phenomenon
    {description : Description}
    {emitter receiver : Location}
    {signal : Signal} {phenomenon : Phenomenon}
    {regime : Regime}
    (applicable :
      context.FrequencyShiftRouteApplicableAt
        description emitter receiver signal phenomenon regime) :
    (context.modelAt
      description emitter receiver signal phenomenon regime)
        |>.SelectedGravitationalClockAndSpectralShiftPhenomenonAt := by
  rcases applicable with
    ⟨_selected, setup, calculation, clockBridge, spectralBridge⟩
  have frequencyShift := calculation setup
  exact
    ⟨frequencyShift, clockBridge setup frequencyShift,
      spectralBridge setup frequencyShift⟩

/--
The applicable shared route ordinarily explains the selected local-clock and
spectral-shift phenomenon. Neither output-led endpoint is an input.
-/
theorem applicable_route_realizes_structural_explanation
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon)
    (selected :
      context.SelectedGravitationalFrequencyShiftSemanticsAt model)
    (applicable :
      context.FrequencyShiftRouteApplicableAt
        model.description model.emitter model.receiver model.signal
          model.phenomenon model.regime) :
    context.DirectStructuralGravitationalFrequencyShiftExplanationAt
      model := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model
      model.selectedGravitationalFrequencyComparisonConstraint
      model.selectedGravitationalClockAndSpectralShiftPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, selected, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        candidateSemantics, candidateRoute⟩
    subst candidate
    have exactModel :
        model = context.modelAt
          model.description model.emitter model.receiver model.signal
            model.phenomenon model.regime :=
      candidateSemantics.trans candidateRoute.1.symm
    rw [exactModel]
    exact
      ⟨rfl, rfl, rfl,
        context.applicable_route_exhibits_clock_and_spectral_shift_phenomenon
          candidateRoute⟩

/--
An independently realized paper-local derivation plus the applicable shared
route yields source-sensitive explanation. Neither output-led endpoint is an
input.
-/
theorem source_derivation_and_applicable_route_realize_source_structural_explanation
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (selected :
      context.SelectedGravitationalFrequencyShiftSemanticsAt model)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.FrequencyShiftRouteApplicableAt
        model.description model.emitter model.receiver model.signal
          model.phenomenon model.regime) :
    context.DirectSourceStructuralGravitationalFrequencyShiftExplanationAt
      model sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (model.selectedGravitationalFrequencyComparisonSourceConstraint
        sourceDerivation derivationObtains)
      model.selectedGravitationalClockAndSpectralShiftPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, selected, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        _sourceRealized, _sameCandidate, _ordinaryConstraint,
          _ordinaryRegime, candidateSemantics, candidateRoute⟩
    subst candidate
    have exactModel :
        model = context.modelAt
          model.description model.emitter model.receiver model.signal
            model.phenomenon model.regime :=
      candidateSemantics.trans candidateRoute.1.symm
    rw [exactModel]
    exact
      ⟨rfl, rfl, rfl,
        context.applicable_route_exhibits_clock_and_spectral_shift_phenomenon
          candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_explanation_exposes_derivation
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralGravitationalFrequencyShiftExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem source_structural_explanation_entails_ordinary_explanation
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralGravitationalFrequencyShiftExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralGravitationalFrequencyShiftExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies :
      (context.toStructuralExplanationContext model).satisfies
        model model.selectedGravitationalFrequencyComparisonConstraint
          model.regime :=
    satisfies.2.2.2.2
  exact
    context.applicable_route_realizes_structural_explanation
      model ordinarySatisfies.2.2.2.1 ordinarySatisfies.2.2.2.2

/-- Ordinary explanation entails all three selected output relations. -/
theorem structural_explanation_entails_clock_and_spectral_shift_phenomenon
    (model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon)
    (explanation :
      context.DirectStructuralGravitationalFrequencyShiftExplanationAt
        model) :
    model.SelectedGravitationalClockAndSpectralShiftPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedGravitationalClockAndSpectralShiftPhenomenon
        model.regime explanation
  exact obtains.2.2.2

theorem established_shift_exposes_complete_route
    {description : Description}
    {emitter receiver : Location}
    {signal : Signal} {phenomenon : Phenomenon}
    {regime : Regime}
    (established :
      context.EstablishedGravitationalFrequencyShiftAt
        description emitter receiver signal phenomenon regime) :
    context.FrequencyShiftRouteApplicableAt
      description emitter receiver signal phenomenon regime := by
  rcases established with
    ⟨selected, validity, distinctLocations, staticComparison,
      sameKindClocks, signalTransfer, frequencyShift, clockRateDifference,
      spectralShift⟩
  have setup :
      context.FrequencyComparisonSetupAt
        description emitter receiver signal regime :=
    ⟨validity, distinctLocations, staticComparison, sameKindClocks,
      signalTransfer⟩
  exact
    ⟨selected, setup, (fun _setup => frequencyShift),
      (fun _setup _frequencyShift => clockRateDifference),
      (fun _setup _frequencyShift => spectralShift)⟩

/--
An established shared result exposes one inhabited stationary comparison whose
validity, distinct locations, signal transfer, frequency relation, clock-rate
difference, and spectral displacement all hold directly at the selected
model.
-/
theorem established_shift_exhibits_nonvacuous_gravitational_frequency_shift
    {description : Description}
    {emitter receiver : Location}
    {signal : Signal} {phenomenon : Phenomenon}
    {regime : Regime}
    (established :
      context.EstablishedGravitationalFrequencyShiftAt
        description emitter receiver signal phenomenon regime) :
    (context.modelAt
      description emitter receiver signal phenomenon regime)
      |>.NonvacuousGravitationalFrequencyShiftAt := by
  exact established.2

theorem established_shift_realizes_every_shared_claim
    {description : Description}
    {emitter receiver : Location}
    {signal : Signal} {phenomenon : Phenomenon}
    {regime : Regime}
    (established :
      context.EstablishedGravitationalFrequencyShiftAt
        description emitter receiver signal phenomenon regime) :
    let model :=
      context.modelAt
        description emitter receiver signal phenomenon regime
    ∀ claim, context.ClaimHoldsAt model claim := by
  dsimp only
  have route := context.established_shift_exposes_complete_route established
  intro claim
  cases claim with
  | selectedGravitationalFrequencyShiftSemantics => exact established.1
  | comparisonSetup => exact route.2.1
  | frequencyShiftCalculation => exact route.2.2.1
  | clockRateInterpretation => exact route.2.2.2.1
  | spectralShiftInterpretation => exact route.2.2.2.2
  | routeApplicable => exact route
  | frequencyRelation => exact established.2.2.2.2.2.2.1
  | clockRateDifference => exact established.2.2.2.2.2.2.2.1
  | spectralShift => exact established.2.2.2.2.2.2.2.2
  | establishedFrequencyShift => exact established

theorem established_shift_and_grounding_establish_theory_model_grounded_frequency_shift
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      GravitationalFrequencyShiftInterpretation
        Theory World Description Regime Location Signal Phenomenon)
    {theory : Theory}
    {world : World}
    {model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon}
    (established :
      context.EstablishedGravitationalFrequencyShiftAt
        model.description model.emitter model.receiver model.signal
          model.phenomenon model.regime)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedGravitationalFrequencyShiftAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem established_shift_exposes_complete_setup
    {description : Description}
    {emitter receiver : Location}
    {signal : Signal} {phenomenon : Phenomenon}
    {regime : Regime}
    (established :
      context.EstablishedGravitationalFrequencyShiftAt
        description emitter receiver signal phenomenon regime) :
    context.FrequencyComparisonSetupAt
      description emitter receiver signal regime :=
  (context.established_shift_exposes_complete_route established).2.1

theorem established_shift_exposes_distinct_locations
    {description : Description}
    {emitter receiver : Location}
    {signal : Signal} {phenomenon : Phenomenon}
    {regime : Regime}
    (established :
      context.EstablishedGravitationalFrequencyShiftAt
        description emitter receiver signal phenomenon regime) :
    emitter ≠ receiver :=
  established.2.2.1

theorem established_shift_exposes_calculation_bridge
    {description : Description}
    {emitter receiver : Location}
    {signal : Signal} {phenomenon : Phenomenon}
    {regime : Regime}
    (established :
      context.EstablishedGravitationalFrequencyShiftAt
        description emitter receiver signal phenomenon regime) :
    context.FrequencyShiftCalculationBridgeAt
      description emitter receiver signal regime :=
  (context.established_shift_exposes_complete_route established).2.2.1

theorem established_shift_exposes_interpretation_bridges
    {description : Description}
    {emitter receiver : Location}
    {signal : Signal} {phenomenon : Phenomenon}
    {regime : Regime}
    (established :
      context.EstablishedGravitationalFrequencyShiftAt
        description emitter receiver signal phenomenon regime) :
    context.ClockRateInterpretationBridgeAt
        description emitter receiver signal regime ∧
      context.SpectralShiftInterpretationBridgeAt
        description emitter receiver signal phenomenon regime :=
  ⟨(context.established_shift_exposes_complete_route established).2.2.2.1,
    (context.established_shift_exposes_complete_route established).2.2.2.2⟩

theorem established_shift_exposes_regime_and_frequency_relation
    {description : Description}
    {emitter receiver : Location}
    {signal : Signal} {phenomenon : Phenomenon}
    {regime : Regime}
    (established :
      context.EstablishedGravitationalFrequencyShiftAt
        description emitter receiver signal phenomenon regime) :
    context.validity.validAt description regime ∧
      context.frequencyShiftRelativeToLocalClocks
        signal emitter receiver regime :=
  ⟨established.2.1, established.2.2.2.2.2.2.1⟩

theorem established_shift_exposes_clock_and_spectral_interpretations
    {description : Description}
    {emitter receiver : Location}
    {signal : Signal} {phenomenon : Phenomenon}
    {regime : Regime}
    (established :
      context.EstablishedGravitationalFrequencyShiftAt
        description emitter receiver signal phenomenon regime) :
    context.localClockRatesDiffer emitter receiver regime ∧
      context.spectralShiftPredicted
        phenomenon signal emitter receiver regime :=
  ⟨established.2.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2.2⟩

theorem grounded_shift_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      GravitationalFrequencyShiftInterpretation
        Theory World Description Regime Location Signal Phenomenon}
    {theory : Theory}
    {world : World}
    {model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon}
    (grounded :
      context.TheoryModelGroundedGravitationalFrequencyShiftAt
        interpretation theory world model) :
    context.FrequencyShiftRouteApplicableAt
      model.description model.emitter model.receiver model.signal
        model.phenomenon model.regime :=
  context.established_shift_exposes_complete_route grounded.1

theorem grounded_shift_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      GravitationalFrequencyShiftInterpretation
        Theory World Description Regime Location Signal Phenomenon}
    {theory : Theory}
    {world : World}
    {model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon}
    (grounded :
      context.TheoryModelGroundedGravitationalFrequencyShiftAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_shift_exposes_distinct_locations
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      GravitationalFrequencyShiftInterpretation
        Theory World Description Regime Location Signal Phenomenon}
    {theory : Theory}
    {world : World}
    {model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon}
    (grounded :
      context.TheoryModelGroundedGravitationalFrequencyShiftAt
        interpretation theory world model) :
    model.emitter ≠ model.receiver :=
  context.established_shift_exposes_distinct_locations grounded.1

theorem grounded_shift_transfers_all_selected_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      GravitationalFrequencyShiftInterpretation
        Theory World Description Regime Location Signal Phenomenon}
    {theory : Theory}
    {world : World}
    {model :
      GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon}
    (grounded :
      context.TheoryModelGroundedGravitationalFrequencyShiftAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (gravitationalFrequencyShiftTheoryAt theory model)
          claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (gravitationalFrequencyShiftWorldAt world model)
          claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () := by
    have selectedSetup := grounded.2.1.1.2.1
    have selected := selectedSetup.1
    refine ⟨selected, ?_⟩
    have routeModelEqualsModel :
        context.modelAt
            model.description model.emitter model.receiver model.signal
              model.phenomenon model.regime = model :=
      grounded.1.1.trans selected.symm
    rw [← routeModelEqualsModel]
    exact
      context.established_shift_realizes_every_shared_claim
        grounded.1 claim
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (gravitationalFrequencyShiftTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (gravitationalFrequencyShiftWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

inductive TestDescription where
  | firstOrder
deriving DecidableEq

inductive TestRegime where
  | static
deriving DecidableEq

inductive TestLocation where
  | lower
  | upper
deriving DecidableEq

inductive TestSignal where
  | light
deriving DecidableEq

inductive TestPhenomenon where
  | redshift
deriving DecidableEq

def setupWithoutCalculation :
    GravitationalFrequencyShiftContext
      TestDescription TestRegime TestLocation TestSignal TestPhenomenon where
  selectedDescription := .firstOrder
  selectedRegime := .static
  selectedEmitter := .lower
  selectedReceiver := .upper
  selectedSignal := .light
  selectedPhenomenon := .redshift
  validity := { validAt := fun _ _ => True }
  staticGravitationalComparison := fun _ _ _ => True
  sameKindLocalClocks := fun _ _ _ => True
  signalTransferred := fun _ _ _ _ => True
  frequencyShiftRelativeToLocalClocks := fun _ _ _ _ => False
  localClockRatesDiffer := fun _ _ _ => False
  spectralShiftPredicted := fun _ _ _ _ _ => False

theorem comparison_setup_does_not_perform_frequency_calculation :
    setupWithoutCalculation.FrequencyComparisonSetupAt
        .firstOrder .lower .upper .light .static ∧
      ¬setupWithoutCalculation.FrequencyShiftCalculationBridgeAt
        .firstOrder .lower .upper .light .static := by
  constructor
  · exact ⟨trivial, by decide, trivial, trivial, trivial⟩
  · intro bridge
    exact bridge ⟨trivial, by decide, trivial, trivial, trivial⟩

def nominalSameLocationComparison :
    GravitationalFrequencyShiftContext
      TestDescription TestRegime TestLocation TestSignal TestPhenomenon where
  selectedDescription := .firstOrder
  selectedRegime := .static
  selectedEmitter := .lower
  selectedReceiver := .lower
  selectedSignal := .light
  selectedPhenomenon := .redshift
  validity := { validAt := fun _ _ => True }
  staticGravitationalComparison := fun _ _ _ => True
  sameKindLocalClocks := fun _ _ _ => True
  signalTransferred := fun _ _ _ _ => True
  frequencyShiftRelativeToLocalClocks := fun _ _ _ _ => True
  localClockRatesDiffer := fun _ _ _ => True
  spectralShiftPredicted := fun _ _ _ _ _ => True

/-- Nominal physical predicates cannot turn one selected location into two. -/
theorem same_location_comparison_cannot_make_frequency_route_applicable :
    ¬nominalSameLocationComparison.FrequencyShiftRouteApplicableAt
      .firstOrder .lower .lower .light .redshift .static := by
  intro applicable
  exact applicable.2.1.2.1 rfl

def shiftedWithoutClockInterpretation :
    GravitationalFrequencyShiftContext
      TestDescription TestRegime TestLocation TestSignal TestPhenomenon where
  selectedDescription := .firstOrder
  selectedRegime := .static
  selectedEmitter := .lower
  selectedReceiver := .upper
  selectedSignal := .light
  selectedPhenomenon := .redshift
  validity := { validAt := fun _ _ => True }
  staticGravitationalComparison := fun _ _ _ => True
  sameKindLocalClocks := fun _ _ _ => True
  signalTransferred := fun _ _ _ _ => True
  frequencyShiftRelativeToLocalClocks := fun _ _ _ _ => True
  localClockRatesDiffer := fun _ _ _ => False
  spectralShiftPredicted := fun _ _ _ _ _ => False

theorem frequency_relation_does_not_identify_clock_rate_difference :
    shiftedWithoutClockInterpretation.frequencyShiftRelativeToLocalClocks
        .light .lower .upper .static ∧
      ¬shiftedWithoutClockInterpretation.ClockRateInterpretationBridgeAt
        .firstOrder .lower .upper .light .static := by
  constructor
  · trivial
  · intro bridge
    exact bridge ⟨trivial, by decide, trivial, trivial, trivial⟩ trivial

def clocksDifferWithoutSpectralBridge :
    GravitationalFrequencyShiftContext
      TestDescription TestRegime TestLocation TestSignal TestPhenomenon where
  selectedDescription := .firstOrder
  selectedRegime := .static
  selectedEmitter := .lower
  selectedReceiver := .upper
  selectedSignal := .light
  selectedPhenomenon := .redshift
  validity := { validAt := fun _ _ => True }
  staticGravitationalComparison := fun _ _ _ => True
  sameKindLocalClocks := fun _ _ _ => True
  signalTransferred := fun _ _ _ _ => True
  frequencyShiftRelativeToLocalClocks := fun _ _ _ _ => True
  localClockRatesDiffer := fun _ _ _ => True
  spectralShiftPredicted := fun _ _ _ _ _ => False

theorem unequal_clock_rates_do_not_supply_spectral_prediction :
    clocksDifferWithoutSpectralBridge.localClockRatesDiffer
        .lower .upper .static ∧
      ¬clocksDifferWithoutSpectralBridge.SpectralShiftInterpretationBridgeAt
        .firstOrder .lower .upper .light .redshift .static := by
  constructor
  · trivial
  · intro bridge
    exact bridge ⟨trivial, by decide, trivial, trivial, trivial⟩ trivial

def spectralPredictionOutsideValidRegime :
    GravitationalFrequencyShiftContext
      TestDescription TestRegime TestLocation TestSignal TestPhenomenon where
  selectedDescription := .firstOrder
  selectedRegime := .static
  selectedEmitter := .lower
  selectedReceiver := .upper
  selectedSignal := .light
  selectedPhenomenon := .redshift
  validity := { validAt := fun _ _ => False }
  staticGravitationalComparison := fun _ _ _ => True
  sameKindLocalClocks := fun _ _ _ => True
  signalTransferred := fun _ _ _ _ => True
  frequencyShiftRelativeToLocalClocks := fun _ _ _ _ => True
  localClockRatesDiffer := fun _ _ _ => True
  spectralShiftPredicted := fun _ _ _ _ _ => True

theorem spectral_prediction_does_not_establish_approximation_validity :
    spectralPredictionOutsideValidRegime.spectralShiftPredicted
        .redshift .light .lower .upper .static ∧
      ¬spectralPredictionOutsideValidRegime.validity.validAt
        .firstOrder .static :=
  ⟨trivial, id⟩

def vacuousBridgesWithoutComparisonSetup :
    GravitationalFrequencyShiftContext
      TestDescription TestRegime TestLocation TestSignal TestPhenomenon where
  selectedDescription := .firstOrder
  selectedRegime := .static
  selectedEmitter := .lower
  selectedReceiver := .upper
  selectedSignal := .light
  selectedPhenomenon := .redshift
  validity := { validAt := fun _ _ => False }
  staticGravitationalComparison := fun _ _ _ => False
  sameKindLocalClocks := fun _ _ _ => False
  signalTransferred := fun _ _ _ _ => False
  frequencyShiftRelativeToLocalClocks := fun _ _ _ _ => False
  localClockRatesDiffer := fun _ _ _ => False
  spectralShiftPredicted := fun _ _ _ _ _ => False

def vacuousBridgesWithoutComparisonSetupModel :
    GravitationalFrequencyShiftModel
      TestDescription TestRegime TestLocation TestSignal TestPhenomenon :=
  vacuousBridgesWithoutComparisonSetup.selectedModel

theorem implication_valued_bridges_without_setup_are_not_applicable :
    vacuousBridgesWithoutComparisonSetup.FrequencyShiftCalculationBridgeAt
        .firstOrder .lower .upper .light .static ∧
      vacuousBridgesWithoutComparisonSetup.ClockRateInterpretationBridgeAt
        .firstOrder .lower .upper .light .static ∧
      vacuousBridgesWithoutComparisonSetup.SpectralShiftInterpretationBridgeAt
        .firstOrder .lower .upper .light .redshift .static ∧
      ¬vacuousBridgesWithoutComparisonSetup.FrequencyComparisonSetupAt
        .firstOrder .lower .upper .light .static ∧
      ¬vacuousBridgesWithoutComparisonSetup.FrequencyShiftRouteApplicableAt
        .firstOrder .lower .upper .light .redshift .static ∧
      ¬(vacuousBridgesWithoutComparisonSetup
        |>.EstablishedGravitationalFrequencyShiftAt
          .firstOrder .lower .upper .light .redshift .static) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact setup.1
  · intro applicable
    exact applicable.2.1.1
  · intro established
    exact established.2.1

/--
Three vacuous implication-valued bridges can all hold while no selected
frequency comparison exists directly.
-/
theorem implication_valued_bridges_without_setup_are_not_directly_nonvacuous :
    vacuousBridgesWithoutComparisonSetup.FrequencyShiftCalculationBridgeAt
        .firstOrder .lower .upper .light .static ∧
      vacuousBridgesWithoutComparisonSetup.ClockRateInterpretationBridgeAt
        .firstOrder .lower .upper .light .static ∧
      vacuousBridgesWithoutComparisonSetup.SpectralShiftInterpretationBridgeAt
        .firstOrder .lower .upper .light .redshift .static ∧
      ¬(vacuousBridgesWithoutComparisonSetupModel
        |>.NonvacuousGravitationalFrequencyShiftAt) := by
  have vacuous := implication_valued_bridges_without_setup_are_not_applicable
  refine ⟨vacuous.1, vacuous.2.1, vacuous.2.2.1, ?_⟩
  intro nonvacuous
  exact nonvacuous.1

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def completedFrequencyShift :
    GravitationalFrequencyShiftContext
      TestDescription TestRegime TestLocation TestSignal TestPhenomenon where
  selectedDescription := .firstOrder
  selectedRegime := .static
  selectedEmitter := .lower
  selectedReceiver := .upper
  selectedSignal := .light
  selectedPhenomenon := .redshift
  validity := { validAt := fun _ _ => True }
  staticGravitationalComparison := fun _ _ _ => True
  sameKindLocalClocks := fun _ _ _ => True
  signalTransferred := fun _ _ _ _ => True
  frequencyShiftRelativeToLocalClocks := fun _ _ _ _ => True
  localClockRatesDiffer := fun _ _ _ => True
  spectralShiftPredicted := fun _ _ _ _ _ => True

theorem completed_frequency_shift_is_established :
    completedFrequencyShift.EstablishedGravitationalFrequencyShiftAt
      .firstOrder .lower .upper .light .redshift .static := by
  apply
    completedFrequencyShift
      |>.applicable_route_establishes_gravitational_frequency_shift
  refine ⟨rfl, ⟨trivial, by decide, trivial, trivial, trivial⟩, ?_, ?_, ?_⟩
  · intro _
    trivial
  · intro _ _
    trivial
  · intro _ _
    trivial

def rejectedTheoryInterpretation :
    GravitationalFrequencyShiftInterpretation
      TestTheory TestWorld TestDescription TestRegime
        TestLocation TestSignal TestPhenomenon where
  theoryUsesFrequencyShiftModel := fun _ _ => True
  frequencyShiftModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .clockRateDifference => False
    | _ => True
  physicalClaim := fun _ _ _ => True

def completedFrequencyShiftModel :=
  completedFrequencyShift.selectedModel

/--
The complete clock-rate and spectral-shift result and its ordinary explanation
do not reconstruct a missing paper-local derivation.
-/
theorem
    completed_shift_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedFrequencyShift.EstablishedGravitationalFrequencyShiftAt
        .firstOrder .lower .upper .light .redshift .static ∧
      completedFrequencyShift.DirectStructuralGravitationalFrequencyShiftExplanationAt
        completedFrequencyShiftModel ∧
        ¬(completedFrequencyShift
          |>.DirectSourceStructuralGravitationalFrequencyShiftExplanationAt
            completedFrequencyShiftModel () (fun _ : Unit => False)) := by
  have route :
      completedFrequencyShift.FrequencyShiftRouteApplicableAt
        .firstOrder .lower .upper .light .redshift .static :=
    completedFrequencyShift.established_shift_exposes_complete_route
      completed_frequency_shift_is_established
  have ordinary :
      completedFrequencyShift.DirectStructuralGravitationalFrequencyShiftExplanationAt
        completedFrequencyShiftModel :=
    completedFrequencyShift
      |>.applicable_route_realizes_structural_explanation
        completedFrequencyShiftModel rfl route
  have noSourceExplanation :
      ¬(completedFrequencyShift
        |>.DirectSourceStructuralGravitationalFrequencyShiftExplanationAt
          completedFrequencyShiftModel () (fun _ : Unit => False)) := by
    intro explanation
    exact
      completedFrequencyShift
        |>.source_structural_explanation_exposes_derivation
          completedFrequencyShiftModel explanation
  exact ⟨completed_frequency_shift_is_established, ordinary, noSourceExplanation⟩

/--
Completing the frequency, clock-rate, and spectral route does not identify
the gravitational theory or represented clock comparison.
-/
theorem completed_frequency_shift_does_not_supply_theory_model_grounding :
    completedFrequencyShift.EstablishedGravitationalFrequencyShiftAt
        .firstOrder .lower .upper .light .redshift .static ∧
      ¬completedFrequencyShift.TheoryModelGroundingAt
        rejectedTheoryInterpretation .selected .selected
          completedFrequencyShiftModel := by
  refine ⟨completed_frequency_shift_is_established, ?_⟩
  intro grounding
  have modelConclusion :
      (completedFrequencyShift.toTheoryModelContext
        rejectedTheoryInterpretation).modelEntails
          completedFrequencyShiftModel
          .clockRateDifference () :=
    ⟨rfl, trivial⟩
  exact (grounding.1.2 .clockRateDifference modelConclusion).2

def declaredClaimsInterpretation :
    GravitationalFrequencyShiftInterpretation
      TestTheory TestWorld TestDescription TestRegime
        TestLocation TestSignal TestPhenomenon where
  theoryUsesFrequencyShiftModel := fun _ _ => True
  frequencyShiftModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def setupWithoutCalculationModel :=
  setupWithoutCalculation.selectedModel

theorem exact_selection_without_frequency_comparison_setup_cannot_ground :
    vacuousBridgesWithoutComparisonSetup.SelectedGravitationalFrequencyShiftSemanticsAt
        vacuousBridgesWithoutComparisonSetupModel ∧
      ¬vacuousBridgesWithoutComparisonSetup.SelectedFrequencyComparisonSetupAt
        vacuousBridgesWithoutComparisonSetupModel ∧
      ¬vacuousBridgesWithoutComparisonSetup.TheoryModelGroundingAt
        declaredClaimsInterpretation .selected .selected
          vacuousBridgesWithoutComparisonSetupModel := by
  have absentSetup :
      ¬vacuousBridgesWithoutComparisonSetup.SelectedFrequencyComparisonSetupAt
        vacuousBridgesWithoutComparisonSetupModel := by
    intro selectedSetup
    exact selectedSetup.2.1
  refine ⟨rfl, absentSetup, ?_⟩
  intro grounding
  exact absentSetup
    (vacuousBridgesWithoutComparisonSetup
      |>.theory_model_grounding_exposes_selected_frequency_comparison_setup
        grounding)

/-- Setup-bounded theory/model/world grounding can hold before calculation. -/
def selectedGroundingWithoutFrequencyRoute :
    setupWithoutCalculation.TheoryModelGroundingAt
      declaredClaimsInterpretation .selected .selected
        setupWithoutCalculationModel := by
  apply
    setupWithoutCalculation.theory_model_inputs_establish_grounding
      declaredClaimsInterpretation
  · exact ⟨rfl, ⟨trivial, by decide, trivial, trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_frequency_shift_route :
    setupWithoutCalculation.TheoryModelGroundingAt
        declaredClaimsInterpretation .selected .selected
          setupWithoutCalculationModel ∧
      ¬setupWithoutCalculation.FrequencyShiftRouteApplicableAt
        .firstOrder .lower .upper .light .redshift .static := by
  refine ⟨selectedGroundingWithoutFrequencyRoute, ?_⟩
  intro route
  exact route.2.2.1 route.2.1

theorem selected_frequency_comparison_setup_can_ground_without_shift_outputs :
    setupWithoutCalculation.TheoryModelGroundingAt
        declaredClaimsInterpretation .selected .selected
          setupWithoutCalculationModel ∧
      ¬setupWithoutCalculation.EstablishedGravitationalFrequencyShiftAt
        .firstOrder .lower .upper .light .redshift .static := by
  refine ⟨selectedGroundingWithoutFrequencyRoute, ?_⟩
  intro established
  exact theory_model_grounding_does_not_supply_frequency_shift_route.2
    (setupWithoutCalculation
      |>.established_shift_exposes_complete_route established)

/--
Declaring all shared frequency claims true in a theory and world does not
reconstruct the absent comparison calculation.
-/
theorem theory_and_world_frequency_claims_do_not_reconstruct_route :
    (∀ claim,
      (setupWithoutCalculation.toTheoryModelContext
        declaredClaimsInterpretation).theoryEntails
          (gravitationalFrequencyShiftTheoryAt
            TestTheory.selected setupWithoutCalculationModel)
          claim () ∧
        (setupWithoutCalculation.toTheoryModelContext
          declaredClaimsInterpretation).trueIn
            (gravitationalFrequencyShiftWorldAt
              TestWorld.selected setupWithoutCalculationModel)
            claim ()) ∧
      ¬setupWithoutCalculation.EstablishedGravitationalFrequencyShiftAt
        .firstOrder .lower .upper .light .redshift .static := by
  constructor
  · intro _claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro established
    exact theory_model_grounding_does_not_supply_frequency_shift_route.2
      (setupWithoutCalculation
        |>.established_shift_exposes_complete_route established)

/-- A distinguishable context used to audit all retained model components. -/
def selectedFrequencyShiftSemanticsContext :
    GravitationalFrequencyShiftContext Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedRegime := false
  selectedEmitter := false
  selectedReceiver := false
  selectedSignal := false
  selectedPhenomenon := false
  validity := { validAt := fun description regime => description && regime }
  staticGravitationalComparison :=
    fun emitter receiver regime => emitter && receiver && regime
  sameKindLocalClocks :=
    fun emitter receiver regime => emitter && receiver && regime
  signalTransferred :=
    fun signal emitter receiver regime =>
      signal && emitter && receiver && regime
  frequencyShiftRelativeToLocalClocks :=
    fun signal emitter receiver regime =>
      signal && emitter && receiver && regime
  localClockRatesDiffer :=
    fun emitter receiver regime => emitter && receiver && regime
  spectralShiftPredicted :=
    fun phenomenon signal emitter receiver regime =>
      phenomenon && signal && emitter && receiver && regime

def selectedFrequencyShiftSemanticsModel :=
  selectedFrequencyShiftSemanticsContext.selectedModel

def changedFrequencyDescriptionModel :=
  { selectedFrequencyShiftSemanticsModel with description := true }

def changedFrequencyRegimeModel :=
  { selectedFrequencyShiftSemanticsModel with regime := true }

def changedFrequencyEmitterModel :=
  { selectedFrequencyShiftSemanticsModel with emitter := true }

def changedFrequencyReceiverModel :=
  { selectedFrequencyShiftSemanticsModel with receiver := true }

def changedFrequencySignalModel :=
  { selectedFrequencyShiftSemanticsModel with signal := true }

def changedFrequencyPhenomenonModel :=
  { selectedFrequencyShiftSemanticsModel with phenomenon := true }

def changedFrequencyValidityModel :=
  { selectedFrequencyShiftSemanticsModel with validAt := fun _ _ => True }

def changedStaticComparisonModel :=
  { selectedFrequencyShiftSemanticsModel with
      staticGravitationalComparison := fun _ _ _ => True }

def changedSameKindClocksModel :=
  { selectedFrequencyShiftSemanticsModel with
      sameKindLocalClocks := fun _ _ _ => True }

def changedSignalTransferModel :=
  { selectedFrequencyShiftSemanticsModel with
      signalTransferred := fun _ _ _ _ => True }

def changedFrequencyRelationModel :=
  { selectedFrequencyShiftSemanticsModel with
      frequencyShiftRelativeToLocalClocks := fun _ _ _ _ => True }

def changedClockRateRelationModel :=
  { selectedFrequencyShiftSemanticsModel with
      localClockRatesDiffer := fun _ _ _ => True }

def changedSpectralShiftRelationModel :=
  { selectedFrequencyShiftSemanticsModel with
      spectralShiftPredicted := fun _ _ _ _ _ => True }

theorem selected_frequency_shift_data_and_relations_are_not_semantically_inert :
    (¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencyDescriptionModel)) ∧
      (¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencyRegimeModel)) ∧
      (¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencyEmitterModel)) ∧
      (¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencyReceiverModel)) ∧
      (¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencySignalModel)) ∧
      (¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencyPhenomenonModel)) ∧
    (¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencyValidityModel) ∧
      ¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedStaticComparisonModel) ∧
      ¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedSameKindClocksModel) ∧
      ¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedSignalTransferModel) ∧
      ¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencyRelationModel) ∧
      ¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedClockRateRelationModel) ∧
      ¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedSpectralShiftRelationModel)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro retained
    unfold SelectedGravitationalFrequencyShiftSemanticsAt at retained
    have fieldEquality := congrArg (fun model => model.description) retained
    simp [selectedFrequencyShiftSemanticsModel,
      changedFrequencyDescriptionModel, selectedModel, modelAt,
      selectedFrequencyShiftSemanticsContext] at fieldEquality
  · intro retained
    unfold SelectedGravitationalFrequencyShiftSemanticsAt at retained
    have fieldEquality := congrArg (fun model => model.regime) retained
    simp [selectedFrequencyShiftSemanticsModel,
      changedFrequencyRegimeModel, selectedModel, modelAt,
      selectedFrequencyShiftSemanticsContext] at fieldEquality
  · intro retained
    unfold SelectedGravitationalFrequencyShiftSemanticsAt at retained
    have fieldEquality := congrArg (fun model => model.emitter) retained
    simp [selectedFrequencyShiftSemanticsModel,
      changedFrequencyEmitterModel, selectedModel, modelAt,
      selectedFrequencyShiftSemanticsContext] at fieldEquality
  · intro retained
    unfold SelectedGravitationalFrequencyShiftSemanticsAt at retained
    have fieldEquality := congrArg (fun model => model.receiver) retained
    simp [selectedFrequencyShiftSemanticsModel,
      changedFrequencyReceiverModel, selectedModel, modelAt,
      selectedFrequencyShiftSemanticsContext] at fieldEquality
  · intro retained
    unfold SelectedGravitationalFrequencyShiftSemanticsAt at retained
    have fieldEquality := congrArg (fun model => model.signal) retained
    simp [selectedFrequencyShiftSemanticsModel,
      changedFrequencySignalModel, selectedModel, modelAt,
      selectedFrequencyShiftSemanticsContext] at fieldEquality
  · intro retained
    unfold SelectedGravitationalFrequencyShiftSemanticsAt at retained
    have fieldEquality := congrArg (fun model => model.phenomenon) retained
    simp [selectedFrequencyShiftSemanticsModel,
      changedFrequencyPhenomenonModel, selectedModel, modelAt,
      selectedFrequencyShiftSemanticsContext] at fieldEquality
  · constructor
    · intro retained
      unfold SelectedGravitationalFrequencyShiftSemanticsAt at retained
      have fieldEquality :=
        congrArg (fun model => model.validAt false false) retained
      simp [selectedFrequencyShiftSemanticsModel,
        changedFrequencyValidityModel,
        selectedFrequencyShiftSemanticsContext, selectedModel, modelAt]
          at fieldEquality
    · constructor
      · intro retained
        unfold SelectedGravitationalFrequencyShiftSemanticsAt at retained
        have fieldEquality :=
          congrArg
            (fun model => model.staticGravitationalComparison false false false)
            retained
        simp [selectedFrequencyShiftSemanticsModel,
          changedStaticComparisonModel,
          selectedFrequencyShiftSemanticsContext, selectedModel, modelAt]
            at fieldEquality
      · constructor
        · intro retained
          unfold SelectedGravitationalFrequencyShiftSemanticsAt at retained
          have fieldEquality :=
            congrArg
              (fun model => model.sameKindLocalClocks false false false)
              retained
          simp [selectedFrequencyShiftSemanticsModel,
            changedSameKindClocksModel,
            selectedFrequencyShiftSemanticsContext, selectedModel, modelAt]
              at fieldEquality
        · constructor
          · intro retained
            unfold SelectedGravitationalFrequencyShiftSemanticsAt at retained
            have fieldEquality :=
              congrArg
                (fun model => model.signalTransferred false false false false)
                retained
            simp [selectedFrequencyShiftSemanticsModel,
              changedSignalTransferModel,
              selectedFrequencyShiftSemanticsContext, selectedModel, modelAt]
                at fieldEquality
          · constructor
            · intro retained
              unfold SelectedGravitationalFrequencyShiftSemanticsAt at retained
              have fieldEquality :=
                congrArg
                  (fun model =>
                    model.frequencyShiftRelativeToLocalClocks
                      false false false false)
                  retained
              simp [selectedFrequencyShiftSemanticsModel,
                changedFrequencyRelationModel,
                selectedFrequencyShiftSemanticsContext, selectedModel,
                modelAt]
                  at fieldEquality
            · constructor
              · intro retained
                unfold SelectedGravitationalFrequencyShiftSemanticsAt at retained
                have fieldEquality :=
                  congrArg
                    (fun model => model.localClockRatesDiffer false false false)
                    retained
                simp [selectedFrequencyShiftSemanticsModel,
                  changedClockRateRelationModel,
                  selectedFrequencyShiftSemanticsContext, selectedModel,
                  modelAt]
                    at fieldEquality
              · intro retained
                unfold SelectedGravitationalFrequencyShiftSemanticsAt at retained
                have fieldEquality :=
                  congrArg
                    (fun model =>
                      model.spectralShiftPredicted
                        false false false false false)
                    retained
                simp [selectedFrequencyShiftSemanticsModel,
                  changedSpectralShiftRelationModel,
                  selectedFrequencyShiftSemanticsContext, selectedModel,
                  modelAt]
                    at fieldEquality

theorem all_six_selected_frequency_shift_indices_are_observable :
    selectedFrequencyShiftSemanticsContext.SelectedGravitationalFrequencyShiftSemanticsAt
        selectedFrequencyShiftSemanticsModel ∧
      (¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencyDescriptionModel)) ∧
      (¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencyRegimeModel)) ∧
      (¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencyEmitterModel)) ∧
      (¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencyReceiverModel)) ∧
      (¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencySignalModel)) ∧
      ¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencyPhenomenonModel) := by
  have observable :=
    selected_frequency_shift_data_and_relations_are_not_semantically_inert
  exact
    ⟨rfl, observable.1, observable.2.1, observable.2.2.1,
      observable.2.2.2.1, observable.2.2.2.2.1,
      observable.2.2.2.2.2.1⟩

theorem all_seven_frequency_shift_relation_families_are_observable :
    (¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencyValidityModel)) ∧
      ¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedStaticComparisonModel) ∧
      ¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedSameKindClocksModel) ∧
      ¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedSignalTransferModel) ∧
      ¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedFrequencyRelationModel) ∧
      ¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedClockRateRelationModel) ∧
      ¬(selectedFrequencyShiftSemanticsContext
        |>.SelectedGravitationalFrequencyShiftSemanticsAt
          changedSpectralShiftRelationModel) :=
  selected_frequency_shift_data_and_relations_are_not_semantically_inert
    |>.2.2.2.2.2.2

inductive PhysicalShiftDescription where
  | acceleratedFirstOrder
  | stationaryMetric
deriving DecidableEq, Repr

inductive PhysicalShiftRegime where
  | equivalenceApproximation
  | staticWeakField
deriving DecidableEq, Repr

inductive PhysicalShiftLocation where
  | lowerEmitter
  | upperReceiver
  | metricEmitter
  | metricReceiver
deriving DecidableEq, Repr

inductive PhysicalShiftSignal where
  | upwardLight
  | metricLight
deriving DecidableEq, Repr

inductive PhysicalShiftPhenomenon where
  | firstOrderRedshift
  | metricRedshift
deriving DecidableEq, Repr

def physicalFirstOrderShiftContext :
    GravitationalFrequencyShiftContext
      PhysicalShiftDescription PhysicalShiftRegime PhysicalShiftLocation
        PhysicalShiftSignal PhysicalShiftPhenomenon where
  selectedDescription := .acceleratedFirstOrder
  selectedRegime := .equivalenceApproximation
  selectedEmitter := .lowerEmitter
  selectedReceiver := .upperReceiver
  selectedSignal := .upwardLight
  selectedPhenomenon := .firstOrderRedshift
  validity.validAt
    | .acceleratedFirstOrder, .equivalenceApproximation => True
    | .stationaryMetric, .staticWeakField => True
    | _, _ => False
  staticGravitationalComparison
    | .lowerEmitter, .upperReceiver, .equivalenceApproximation => True
    | .metricEmitter, .metricReceiver, .staticWeakField => True
    | _, _, _ => False
  sameKindLocalClocks
    | .lowerEmitter, .upperReceiver, .equivalenceApproximation => True
    | .metricEmitter, .metricReceiver, .staticWeakField => True
    | _, _, _ => False
  signalTransferred
    | .upwardLight, .lowerEmitter, .upperReceiver,
        .equivalenceApproximation => True
    | .metricLight, .metricEmitter, .metricReceiver, .staticWeakField => True
    | _, _, _, _ => False
  frequencyShiftRelativeToLocalClocks
    | .upwardLight, .lowerEmitter, .upperReceiver,
        .equivalenceApproximation => True
    | .metricLight, .metricEmitter, .metricReceiver, .staticWeakField => True
    | _, _, _, _ => False
  localClockRatesDiffer
    | .lowerEmitter, .upperReceiver, .equivalenceApproximation => True
    | .metricEmitter, .metricReceiver, .staticWeakField => True
    | _, _, _ => False
  spectralShiftPredicted
    | .firstOrderRedshift, .upwardLight, .lowerEmitter,
        .upperReceiver, .equivalenceApproximation => True
    | .metricRedshift, .metricLight, .metricEmitter,
        .metricReceiver, .staticWeakField => True
    | _, _, _, _, _ => False

def physicalFirstOrderShiftModel := physicalFirstOrderShiftContext.selectedModel

def physicalFrequencyWithoutClockContext :
    GravitationalFrequencyShiftContext
      PhysicalShiftDescription PhysicalShiftRegime PhysicalShiftLocation
        PhysicalShiftSignal PhysicalShiftPhenomenon :=
  { physicalFirstOrderShiftContext with
      localClockRatesDiffer
        | .metricEmitter, .metricReceiver, .staticWeakField => True
        | _, _, _ => False }

def physicalFrequencyWithoutClockModel :=
  physicalFrequencyWithoutClockContext.selectedModel

def physicalClockWithoutSpectrumContext :
    GravitationalFrequencyShiftContext
      PhysicalShiftDescription PhysicalShiftRegime PhysicalShiftLocation
        PhysicalShiftSignal PhysicalShiftPhenomenon :=
  { physicalFirstOrderShiftContext with
      spectralShiftPredicted
        | .metricRedshift, .metricLight, .metricEmitter,
            .metricReceiver, .staticWeakField => True
        | _, _, _, _, _ => False }

def physicalClockWithoutSpectrumModel :=
  physicalClockWithoutSpectrumContext.selectedModel

def staticMetricShiftControlContext :
    GravitationalFrequencyShiftContext
      PhysicalShiftDescription PhysicalShiftRegime PhysicalShiftLocation
        PhysicalShiftSignal PhysicalShiftPhenomenon :=
  { physicalFirstOrderShiftContext with
      selectedDescription := .stationaryMetric
      selectedRegime := .staticWeakField
      selectedEmitter := .metricEmitter
      selectedReceiver := .metricReceiver
      selectedSignal := .metricLight
      selectedPhenomenon := .metricRedshift }

def staticMetricShiftControlModel := staticMetricShiftControlContext.selectedModel

theorem
    gravitational_redshift_distinguishes_locations_signals_clock_bridges_and_metric_controls :
    physicalFirstOrderShiftModel.emitter ≠
        physicalFirstOrderShiftModel.receiver ∧
      physicalFirstOrderShiftModel.description ≠
          staticMetricShiftControlModel.description ∧
        physicalFirstOrderShiftModel.signal ≠
            staticMetricShiftControlModel.signal ∧
          physicalFirstOrderShiftModel.phenomenon ≠
              staticMetricShiftControlModel.phenomenon ∧
            physicalFrequencyWithoutClockModel.frequencyShiftRelativeToLocalClocks
                .upwardLight .lowerEmitter .upperReceiver
                  .equivalenceApproximation ∧
              ¬physicalFrequencyWithoutClockModel.localClockRatesDiffer
                  .lowerEmitter .upperReceiver .equivalenceApproximation ∧
                physicalClockWithoutSpectrumModel.localClockRatesDiffer
                    .lowerEmitter .upperReceiver .equivalenceApproximation ∧
                  ¬physicalClockWithoutSpectrumModel.spectralShiftPredicted
                      .firstOrderRedshift .upwardLight .lowerEmitter
                        .upperReceiver .equivalenceApproximation ∧
                    physicalFirstOrderShiftContext.EstablishedGravitationalFrequencyShiftAt
                        .acceleratedFirstOrder .lowerEmitter .upperReceiver
                          .upwardLight .firstOrderRedshift
                            .equivalenceApproximation ∧
                      staticMetricShiftControlContext.EstablishedGravitationalFrequencyShiftAt
                          .stationaryMetric .metricEmitter .metricReceiver
                            .metricLight .metricRedshift .staticWeakField := by
  simp [physicalFirstOrderShiftModel, physicalFirstOrderShiftContext,
    physicalFrequencyWithoutClockContext, physicalFrequencyWithoutClockModel,
    physicalClockWithoutSpectrumContext, physicalClockWithoutSpectrumModel,
    staticMetricShiftControlContext, staticMetricShiftControlModel,
    EstablishedGravitationalFrequencyShiftAt,
    SelectedGravitationalFrequencyShiftSemanticsAt,
    GravitationalFrequencyShiftModel.NonvacuousGravitationalFrequencyShiftAt,
    selectedModel, modelAt]

inductive PhysicalGravitationalShiftSource where
  | einstein1911
  | einstein1916
deriving DecidableEq

inductive PhysicalGravitationalShiftDerivation where
  | acceleratedDopplerAndPotentialSubstitution
  | staticPointMassMetricClockNormalization
deriving DecidableEq

inductive PhysicalGravitationalShiftEvidence where
  | acceleratedFrequencyEquationTwo
  | potentialFrequencyEquationTwoA
  | potentialCoordinateSpeedEquationThree
  | staticPointMassMetricEquationSeventy
  | staticClockNormalizationEquationSeventyTwo
  | unresolvedSolarSpectralEvidence
deriving DecidableEq

inductive PhysicalGravitationalShiftScopeClaim where
  | sourceQualifiedWeakFieldFrequencyPrediction
  | nonuniformFieldExtensionDerivedFromHomogeneousEquivalence
  | potentialDependentCoordinateSpeedIsLocallyMeasuredLightSpeed
  | eitherOriginalPaperConclusivelyObservedSolarRedshift
  | firstOrderFormulaIsAnExactStrongFieldLaw
  | metricTemporalClockDataAloneDeterminesFullLightBending
deriving DecidableEq

/-- Source-valued clock, frequency, potential, metric, and evidence data. -/
structure PhysicalSourceGravitationalShiftReadout where
  source : PhysicalGravitationalShiftSource
  derivation : PhysicalGravitationalShiftDerivation
  selectedEvidence : PhysicalGravitationalShiftEvidence
  model :
    GravitationalFrequencyShiftModel
      PhysicalShiftDescription PhysicalShiftRegime PhysicalShiftLocation
        PhysicalShiftSignal PhysicalShiftPhenomenon
  emittedFrequencyValue : Real
  receivedFrequencyValue : Real
  accelerationValue : Real
  heightDifferenceValue : Real
  potentialDifferenceValue : Real
  referenceLightSpeedValue : Real
  coordinateLightSpeedValue : Real
  locallyMeasuredLightSpeedValue : Real
  solarEmittedFrequencyValue : Real
  solarReceivedFrequencyValue : Real
  solarRelativeRedshiftValue : Real
  pressureShiftMagnitudeValue : Real
  temperatureShiftMagnitudeValue : Real
  unresolvedSystematicMagnitudeValue : Real
  observedSolarLineCountValue : Nat
  conclusiveSolarLineCountValue : Nat
  pointMassParameterValue : Real
  sourceRadiusValue : Real
  nearSourceTemporalMetricValue : Real
  distantTemporalMetricValue : Real
  nearSourceCoordinateClockPeriodValue : Real
  distantCoordinateClockPeriodValue : Real
  firstOrderNearSourceClockPeriodValue : Real
  homogeneousAccelerationComparisonRetained : Bool
  sameKindLocalClockComparisonRetained : Bool
  acceleratedDopplerCalculationRetained : Bool
  nonuniformPotentialExtensionAssumed : Bool
  nonuniformPotentialExtensionDerived : Bool
  locallyMeasuredLightSpeedInvariant : Bool
  staticPointMassMetricRetained : Bool
  temporalMetricClockNormalizationRetained : Bool
  controlledFirstOrderApproximationRetained : Bool
  redshiftEmpiricallyConclusive : Bool
  exactStrongFieldLawEstablished : Bool

def PhysicalEinstein1911AcceleratedPotentialFrequencyAt
    (readout : PhysicalSourceGravitationalShiftReadout) : Prop :=
  readout.source = .einstein1911 ∧
    readout.derivation = .acceleratedDopplerAndPotentialSubstitution ∧
      readout.model.NonvacuousGravitationalFrequencyShiftAt ∧
        0 < readout.referenceLightSpeedValue ∧
          0 < readout.emittedFrequencyValue ∧
            readout.homogeneousAccelerationComparisonRetained = true ∧
              readout.sameKindLocalClockComparisonRetained = true ∧
                readout.acceleratedDopplerCalculationRetained = true ∧
                  readout.potentialDifferenceValue =
                      readout.accelerationValue *
                        readout.heightDifferenceValue ∧
                    readout.receivedFrequencyValue =
                      readout.emittedFrequencyValue *
                        (1 + readout.accelerationValue *
                          readout.heightDifferenceValue /
                            readout.referenceLightSpeedValue ^ 2) ∧
                      readout.receivedFrequencyValue =
                        readout.emittedFrequencyValue *
                          (1 + readout.potentialDifferenceValue /
                            readout.referenceLightSpeedValue ^ 2) ∧
                        readout.coordinateLightSpeedValue =
                          readout.referenceLightSpeedValue *
                            (1 + readout.potentialDifferenceValue /
                              readout.coordinateLightSpeedValue ^ 2) ∧
                          readout.locallyMeasuredLightSpeedValue =
                            readout.referenceLightSpeedValue ∧
                            readout.coordinateLightSpeedValue ≠
                              readout.locallyMeasuredLightSpeedValue ∧
                              readout.locallyMeasuredLightSpeedInvariant = true ∧
                                readout.nonuniformPotentialExtensionAssumed =
                                  true ∧
                                  readout.nonuniformPotentialExtensionDerived =
                                    false

def PhysicalEinstein1911UnresolvedSolarSpectralEvidenceAt
    (readout : PhysicalSourceGravitationalShiftReadout) : Prop :=
  0 < readout.solarEmittedFrequencyValue ∧
    readout.solarRelativeRedshiftValue =
      (readout.solarEmittedFrequencyValue -
        readout.solarReceivedFrequencyValue) /
          readout.solarEmittedFrequencyValue ∧
      readout.solarRelativeRedshiftValue = (2 : Real) / 10 ^ 6 ∧
        0 < readout.pressureShiftMagnitudeValue ∧
          0 < readout.temperatureShiftMagnitudeValue ∧
            readout.unresolvedSystematicMagnitudeValue =
              readout.pressureShiftMagnitudeValue +
                readout.temperatureShiftMagnitudeValue ∧
              readout.solarRelativeRedshiftValue ≤
                readout.unresolvedSystematicMagnitudeValue ∧
                0 < readout.observedSolarLineCountValue ∧
                  readout.conclusiveSolarLineCountValue = 0 ∧
                    readout.redshiftEmpiricallyConclusive = false

def PhysicalEinstein1916StaticMetricClockFrequencyAt
    (readout : PhysicalSourceGravitationalShiftReadout) : Prop :=
  readout.source = .einstein1916 ∧
    readout.derivation = .staticPointMassMetricClockNormalization ∧
      readout.model.NonvacuousGravitationalFrequencyShiftAt ∧
        readout.staticPointMassMetricRetained = true ∧
          readout.temporalMetricClockNormalizationRetained = true ∧
            readout.controlledFirstOrderApproximationRetained = true ∧
              0 < readout.pointMassParameterValue ∧
                0 < readout.sourceRadiusValue ∧
                  readout.pointMassParameterValue <
                    readout.sourceRadiusValue / 10 ∧
                    readout.nearSourceTemporalMetricValue =
                      1 - readout.pointMassParameterValue /
                        readout.sourceRadiusValue ∧
                      0 < readout.nearSourceTemporalMetricValue ∧
                        readout.distantTemporalMetricValue = 1 ∧
                          readout.nearSourceTemporalMetricValue *
                              readout.nearSourceCoordinateClockPeriodValue ^ 2 =
                            1 ∧
                            readout.distantTemporalMetricValue *
                                readout.distantCoordinateClockPeriodValue ^ 2 =
                              1 ∧
                              readout.distantCoordinateClockPeriodValue <
                                readout.nearSourceCoordinateClockPeriodValue ∧
                                readout.firstOrderNearSourceClockPeriodValue =
                                  1 + readout.pointMassParameterValue /
                                    (2 * readout.sourceRadiusValue) ∧
                                  readout.receivedFrequencyValue /
                                      readout.emittedFrequencyValue =
                                    readout.distantCoordinateClockPeriodValue /
                                      readout.nearSourceCoordinateClockPeriodValue

def PhysicalEinstein1916OpenRedshiftTestAt
    (readout : PhysicalSourceGravitationalShiftReadout) : Prop :=
  0 < readout.solarRelativeRedshiftValue ∧
    readout.solarRelativeRedshiftValue =
      (readout.emittedFrequencyValue - readout.receivedFrequencyValue) /
        readout.emittedFrequencyValue ∧
      0 < readout.observedSolarLineCountValue ∧
        readout.conclusiveSolarLineCountValue = 0 ∧
          readout.redshiftEmpiricallyConclusive = false ∧
            readout.exactStrongFieldLawEstablished = false

noncomputable def physicalEinstein1911FrequencyReadout :
    PhysicalSourceGravitationalShiftReadout where
  source := .einstein1911
  derivation := .acceleratedDopplerAndPotentialSubstitution
  selectedEvidence := .acceleratedFrequencyEquationTwo
  model := physicalFirstOrderShiftModel
  emittedFrequencyValue := 8
  receivedFrequencyValue := 7
  accelerationValue := -(1 / 8 : Real)
  heightDifferenceValue := 1
  potentialDifferenceValue := -(1 / 8 : Real)
  referenceLightSpeedValue := 1
  coordinateLightSpeedValue := 1 / 2
  locallyMeasuredLightSpeedValue := 1
  solarEmittedFrequencyValue := 1
  solarReceivedFrequencyValue := 1 - (2 : Real) / 10 ^ 6
  solarRelativeRedshiftValue := (2 : Real) / 10 ^ 6
  pressureShiftMagnitudeValue := (1 : Real) / 10 ^ 6
  temperatureShiftMagnitudeValue := (1 : Real) / 10 ^ 6
  unresolvedSystematicMagnitudeValue := (2 : Real) / 10 ^ 6
  observedSolarLineCountValue := 1
  conclusiveSolarLineCountValue := 0
  pointMassParameterValue := 0
  sourceRadiusValue := 1
  nearSourceTemporalMetricValue := 1
  distantTemporalMetricValue := 1
  nearSourceCoordinateClockPeriodValue := 1
  distantCoordinateClockPeriodValue := 1
  firstOrderNearSourceClockPeriodValue := 1
  homogeneousAccelerationComparisonRetained := true
  sameKindLocalClockComparisonRetained := true
  acceleratedDopplerCalculationRetained := true
  nonuniformPotentialExtensionAssumed := true
  nonuniformPotentialExtensionDerived := false
  locallyMeasuredLightSpeedInvariant := true
  staticPointMassMetricRetained := false
  temporalMetricClockNormalizationRetained := false
  controlledFirstOrderApproximationRetained := true
  redshiftEmpiricallyConclusive := false
  exactStrongFieldLawEstablished := false

noncomputable def physicalEinstein1916FrequencyReadout :
    PhysicalSourceGravitationalShiftReadout where
  source := .einstein1916
  derivation := .staticPointMassMetricClockNormalization
  selectedEvidence := .staticClockNormalizationEquationSeventyTwo
  model := staticMetricShiftControlModel
  emittedFrequencyValue := 101
  receivedFrequencyValue := 100
  accelerationValue := 0
  heightDifferenceValue := 0
  potentialDifferenceValue := 0
  referenceLightSpeedValue := 1
  coordinateLightSpeedValue := 1
  locallyMeasuredLightSpeedValue := 1
  solarEmittedFrequencyValue := 101
  solarReceivedFrequencyValue := 100
  solarRelativeRedshiftValue := 1 / 101
  pressureShiftMagnitudeValue := 0
  temperatureShiftMagnitudeValue := 0
  unresolvedSystematicMagnitudeValue := 0
  observedSolarLineCountValue := 1
  conclusiveSolarLineCountValue := 0
  pointMassParameterValue := 201 / 10201
  sourceRadiusValue := 1
  nearSourceTemporalMetricValue := 10000 / 10201
  distantTemporalMetricValue := 1
  nearSourceCoordinateClockPeriodValue := 101 / 100
  distantCoordinateClockPeriodValue := 1
  firstOrderNearSourceClockPeriodValue := 1 + (201 : Real) / (2 * 10201)
  homogeneousAccelerationComparisonRetained := false
  sameKindLocalClockComparisonRetained := true
  acceleratedDopplerCalculationRetained := false
  nonuniformPotentialExtensionAssumed := false
  nonuniformPotentialExtensionDerived := false
  locallyMeasuredLightSpeedInvariant := true
  staticPointMassMetricRetained := true
  temporalMetricClockNormalizationRetained := true
  controlledFirstOrderApproximationRetained := true
  redshiftEmpiricallyConclusive := false
  exactStrongFieldLawEstablished := false

theorem physical_einstein_1911_accelerated_potential_frequency_shift_is_nonvacuous :
    PhysicalEinstein1911AcceleratedPotentialFrequencyAt
      physicalEinstein1911FrequencyReadout := by
  dsimp [PhysicalEinstein1911AcceleratedPotentialFrequencyAt,
    physicalEinstein1911FrequencyReadout, physicalFirstOrderShiftModel,
    physicalFirstOrderShiftContext,
    GravitationalFrequencyShiftModel.NonvacuousGravitationalFrequencyShiftAt,
    selectedModel, modelAt]
  norm_num
  simp

theorem physical_einstein_1911_solar_redshift_evidence_remains_inconclusive :
    PhysicalEinstein1911UnresolvedSolarSpectralEvidenceAt
      physicalEinstein1911FrequencyReadout := by
  norm_num [PhysicalEinstein1911UnresolvedSolarSpectralEvidenceAt,
    physicalEinstein1911FrequencyReadout]

theorem physical_einstein_1916_static_metric_clock_frequency_shift_is_nonvacuous :
    PhysicalEinstein1916StaticMetricClockFrequencyAt
      physicalEinstein1916FrequencyReadout := by
  dsimp [PhysicalEinstein1916StaticMetricClockFrequencyAt,
    physicalEinstein1916FrequencyReadout, staticMetricShiftControlModel,
    staticMetricShiftControlContext, physicalFirstOrderShiftContext,
    GravitationalFrequencyShiftModel.NonvacuousGravitationalFrequencyShiftAt,
    selectedModel, modelAt]
  norm_num
  simp

theorem physical_einstein_1916_predicted_redshift_test_remains_open :
    PhysicalEinstein1916OpenRedshiftTestAt
      physicalEinstein1916FrequencyReadout := by
  dsimp [PhysicalEinstein1916OpenRedshiftTestAt,
    physicalEinstein1916FrequencyReadout]
  norm_num

noncomputable def physical1911WrongPotentialSignControl :=
  { physicalEinstein1911FrequencyReadout with
    potentialDifferenceValue := 1 / 8 }

noncomputable def physical1911LocalSpeedSubstitutionControl :=
  { physicalEinstein1911FrequencyReadout with
    coordinateLightSpeedValue := 1 }

noncomputable def physical1911MissingDopplerCalculationControl :=
  { physicalEinstein1911FrequencyReadout with
    acceleratedDopplerCalculationRetained := false }

noncomputable def physical1911ClaimedNonuniformDerivationControl :=
  { physicalEinstein1911FrequencyReadout with
    nonuniformPotentialExtensionDerived := true }

noncomputable def physical1911IgnoredSpectralSystematicsControl :=
  { physicalEinstein1911FrequencyReadout with
    unresolvedSystematicMagnitudeValue := 0 }

noncomputable def physical1911ClaimedConclusiveRedshiftControl :=
  { physicalEinstein1911FrequencyReadout with
    conclusiveSolarLineCountValue := 1
    redshiftEmpiricallyConclusive := true }

noncomputable def physical1916WrongTemporalMetricControl :=
  { physicalEinstein1916FrequencyReadout with
    nearSourceTemporalMetricValue := 1 }

noncomputable def physical1916WrongClockNormalizationControl :=
  { physicalEinstein1916FrequencyReadout with
    nearSourceCoordinateClockPeriodValue := 1 }

noncomputable def physical1916NoPointMassMetricControl :=
  { physicalEinstein1916FrequencyReadout with
    staticPointMassMetricRetained := false }

noncomputable def physical1916ClaimedConclusiveRedshiftControl :=
  { physicalEinstein1916FrequencyReadout with
    conclusiveSolarLineCountValue := 1
    redshiftEmpiricallyConclusive := true }

noncomputable def physical1916ClaimedExactStrongFieldControl :=
  { physicalEinstein1916FrequencyReadout with
    exactStrongFieldLawEstablished := true }

theorem einstein_1911_acceleration_potential_coordinate_speed_and_spectral_scope_are_independent :
    PhysicalEinstein1911AcceleratedPotentialFrequencyAt
        physicalEinstein1911FrequencyReadout ∧
      ¬PhysicalEinstein1911AcceleratedPotentialFrequencyAt
          physical1911WrongPotentialSignControl ∧
        ¬PhysicalEinstein1911AcceleratedPotentialFrequencyAt
            physical1911LocalSpeedSubstitutionControl ∧
          ¬PhysicalEinstein1911AcceleratedPotentialFrequencyAt
              physical1911MissingDopplerCalculationControl ∧
            ¬PhysicalEinstein1911AcceleratedPotentialFrequencyAt
                physical1911ClaimedNonuniformDerivationControl ∧
              PhysicalEinstein1911UnresolvedSolarSpectralEvidenceAt
                  physicalEinstein1911FrequencyReadout ∧
                ¬PhysicalEinstein1911UnresolvedSolarSpectralEvidenceAt
                    physical1911IgnoredSpectralSystematicsControl ∧
                  ¬PhysicalEinstein1911UnresolvedSolarSpectralEvidenceAt
                      physical1911ClaimedConclusiveRedshiftControl := by
  refine ⟨physical_einstein_1911_accelerated_potential_frequency_shift_is_nonvacuous,
    ?_, ?_, ?_, ?_,
    physical_einstein_1911_solar_redshift_evidence_remains_inconclusive,
    ?_, ?_⟩
  all_goals
    norm_num [PhysicalEinstein1911AcceleratedPotentialFrequencyAt,
      PhysicalEinstein1911UnresolvedSolarSpectralEvidenceAt,
      physical1911WrongPotentialSignControl,
      physical1911LocalSpeedSubstitutionControl,
      physical1911MissingDopplerCalculationControl,
      physical1911ClaimedNonuniformDerivationControl,
      physical1911IgnoredSpectralSystematicsControl,
      physical1911ClaimedConclusiveRedshiftControl,
      physicalEinstein1911FrequencyReadout, physicalFirstOrderShiftModel,
      physicalFirstOrderShiftContext,
      GravitationalFrequencyShiftModel.NonvacuousGravitationalFrequencyShiftAt,
      selectedModel, modelAt]

theorem einstein_1916_metric_normalization_clock_rates_and_open_test_are_independent :
    PhysicalEinstein1916StaticMetricClockFrequencyAt
        physicalEinstein1916FrequencyReadout ∧
      ¬PhysicalEinstein1916StaticMetricClockFrequencyAt
          physical1916WrongTemporalMetricControl ∧
        ¬PhysicalEinstein1916StaticMetricClockFrequencyAt
            physical1916WrongClockNormalizationControl ∧
          ¬PhysicalEinstein1916StaticMetricClockFrequencyAt
              physical1916NoPointMassMetricControl ∧
            PhysicalEinstein1916OpenRedshiftTestAt
                physicalEinstein1916FrequencyReadout ∧
              ¬PhysicalEinstein1916OpenRedshiftTestAt
                  physical1916ClaimedConclusiveRedshiftControl ∧
                ¬PhysicalEinstein1916OpenRedshiftTestAt
                    physical1916ClaimedExactStrongFieldControl := by
  refine ⟨physical_einstein_1916_static_metric_clock_frequency_shift_is_nonvacuous,
    ?_, ?_, ?_,
    physical_einstein_1916_predicted_redshift_test_remains_open,
    ?_, ?_⟩
  all_goals
    norm_num [PhysicalEinstein1916StaticMetricClockFrequencyAt,
      PhysicalEinstein1916OpenRedshiftTestAt,
      physical1916WrongTemporalMetricControl,
      physical1916WrongClockNormalizationControl,
      physical1916NoPointMassMetricControl,
      physical1916ClaimedConclusiveRedshiftControl,
      physical1916ClaimedExactStrongFieldControl,
      physicalEinstein1916FrequencyReadout, staticMetricShiftControlModel,
      staticMetricShiftControlContext, physicalFirstOrderShiftContext,
      GravitationalFrequencyShiftModel.NonvacuousGravitationalFrequencyShiftAt,
      selectedModel, modelAt]

def physicalGravitationalShiftScopePossibility :
    PossibilityStatusContext
      PhysicalGravitationalShiftScopeClaim PhysicalGravitationalShiftSource where
  consideredPossibleAt := fun claim source =>
    (source = .einstein1911 ∧
      (claim = .nonuniformFieldExtensionDerivedFromHomogeneousEquivalence ∨
        claim = .potentialDependentCoordinateSpeedIsLocallyMeasuredLightSpeed ∨
        claim = .eitherOriginalPaperConclusivelyObservedSolarRedshift ∨
        claim = .firstOrderFormulaIsAnExactStrongFieldLaw)) ∨
      (source = .einstein1916 ∧
        (claim = .eitherOriginalPaperConclusivelyObservedSolarRedshift ∨
          claim = .firstOrderFormulaIsAnExactStrongFieldLaw ∨
          claim = .metricTemporalClockDataAloneDeterminesFullLightBending))

def physicalGravitationalShiftScopeEstablishment :
    EstablishmentStatusContext
      PhysicalGravitationalShiftScopeClaim PhysicalGravitationalShiftSource where
  establishedAt := fun claim _ =>
    claim = .sourceQualifiedWeakFieldFrequencyPrediction

theorem gravitational_redshift_source_overclaims_remain_epistemically_open :
    physicalGravitationalShiftScopePossibility.TentativeAt
        physicalGravitationalShiftScopeEstablishment
          .nonuniformFieldExtensionDerivedFromHomogeneousEquivalence
            .einstein1911 ∧
      physicalGravitationalShiftScopePossibility.TentativeAt
          physicalGravitationalShiftScopeEstablishment
            .potentialDependentCoordinateSpeedIsLocallyMeasuredLightSpeed
              .einstein1911 ∧
        physicalGravitationalShiftScopePossibility.TentativeAt
            physicalGravitationalShiftScopeEstablishment
              .eitherOriginalPaperConclusivelyObservedSolarRedshift
                .einstein1911 ∧
          physicalGravitationalShiftScopePossibility.TentativeAt
              physicalGravitationalShiftScopeEstablishment
                .eitherOriginalPaperConclusivelyObservedSolarRedshift
                  .einstein1916 ∧
            physicalGravitationalShiftScopePossibility.TentativeAt
                physicalGravitationalShiftScopeEstablishment
                  .firstOrderFormulaIsAnExactStrongFieldLaw .einstein1916 ∧
              physicalGravitationalShiftScopePossibility.TentativeAt
                  physicalGravitationalShiftScopeEstablishment
                    .metricTemporalClockDataAloneDeterminesFullLightBending
                      .einstein1916 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalGravitationalShiftScopePossibility,
    physicalGravitationalShiftScopeEstablishment]

theorem
    gravitational_redshift_sources_distinguish_acceleration_potential_metric_clocks_and_open_evidence :
    physicalEinstein1911FrequencyReadout.source ≠
        physicalEinstein1916FrequencyReadout.source ∧
      physicalEinstein1911FrequencyReadout.derivation ≠
          physicalEinstein1916FrequencyReadout.derivation ∧
        PhysicalEinstein1911AcceleratedPotentialFrequencyAt
            physicalEinstein1911FrequencyReadout ∧
          PhysicalEinstein1911UnresolvedSolarSpectralEvidenceAt
              physicalEinstein1911FrequencyReadout ∧
            PhysicalEinstein1916StaticMetricClockFrequencyAt
                physicalEinstein1916FrequencyReadout ∧
              PhysicalEinstein1916OpenRedshiftTestAt
                  physicalEinstein1916FrequencyReadout ∧
                ¬PhysicalEinstein1911AcceleratedPotentialFrequencyAt
                    physical1911LocalSpeedSubstitutionControl ∧
                  ¬PhysicalEinstein1916StaticMetricClockFrequencyAt
                      physical1916WrongClockNormalizationControl := by
  refine ⟨by simp [physicalEinstein1911FrequencyReadout,
      physicalEinstein1916FrequencyReadout],
    by simp [physicalEinstein1911FrequencyReadout,
      physicalEinstein1916FrequencyReadout],
    physical_einstein_1911_accelerated_potential_frequency_shift_is_nonvacuous,
    physical_einstein_1911_solar_redshift_evidence_remains_inconclusive,
    physical_einstein_1916_static_metric_clock_frequency_shift_is_nonvacuous,
    physical_einstein_1916_predicted_redshift_test_remains_open,
    einstein_1911_acceleration_potential_coordinate_speed_and_spectral_scope_are_independent.2.2.1,
    einstein_1916_metric_normalization_clock_rates_and_open_test_are_independent.2.2.1⟩

end Countermodels

namespace ModelSensitivity

/--
A finite direct witness with genuinely distinct emitter and receiver. Every
relation is exact enough that changing any selected object breaks the route
itself rather than merely changing a record field.
-/
def nonvacuousContext :
    GravitationalFrequencyShiftContext Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedRegime := false
  selectedEmitter := false
  selectedReceiver := true
  selectedSignal := false
  selectedPhenomenon := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  staticGravitationalComparison := fun emitter receiver regime =>
    emitter = false ∧ receiver = true ∧ regime = false
  sameKindLocalClocks := fun emitter receiver regime =>
    emitter = false ∧ receiver = true ∧ regime = false
  signalTransferred := fun signal emitter receiver regime =>
    signal = false ∧ emitter = false ∧ receiver = true ∧ regime = false
  frequencyShiftRelativeToLocalClocks :=
    fun signal emitter receiver regime =>
      signal = false ∧ emitter = false ∧ receiver = true ∧ regime = false
  localClockRatesDiffer := fun emitter receiver regime =>
    emitter = false ∧ receiver = true ∧ regime = false
  spectralShiftPredicted :=
    fun phenomenon signal emitter receiver regime =>
      phenomenon = false ∧ signal = false ∧ emitter = false ∧
        receiver = true ∧ regime = false

def nonvacuousModel :
    GravitationalFrequencyShiftModel Bool Bool Bool Bool Bool :=
  nonvacuousContext.selectedModel

def changedDescription := { nonvacuousModel with description := true }
def changedRegime := { nonvacuousModel with regime := true }
def changedEmitter := { nonvacuousModel with emitter := true }
def changedReceiver := { nonvacuousModel with receiver := false }
def changedSignal := { nonvacuousModel with signal := true }
def changedPhenomenon := { nonvacuousModel with phenomenon := true }

def changedValidity :=
  { nonvacuousModel with validAt := fun _ _ => False }

def changedStaticComparison :=
  { nonvacuousModel with
      staticGravitationalComparison := fun _ _ _ => False }

def changedSameKindClocks :=
  { nonvacuousModel with sameKindLocalClocks := fun _ _ _ => False }

def changedSignalTransfer :=
  { nonvacuousModel with signalTransferred := fun _ _ _ _ => False }

def changedFrequencyRelation :=
  { nonvacuousModel with
      frequencyShiftRelativeToLocalClocks := fun _ _ _ _ => False }

def changedClockRateRelation :=
  { nonvacuousModel with localClockRatesDiffer := fun _ _ _ => False }

def changedSpectralShiftRelation :=
  { nonvacuousModel with spectralShiftPredicted := fun _ _ _ _ _ => False }

theorem nonvacuous_model_exhibits_gravitational_frequency_shift :
    nonvacuousModel.NonvacuousGravitationalFrequencyShiftAt := by
  simp [GravitationalFrequencyShiftModel.NonvacuousGravitationalFrequencyShiftAt,
    nonvacuousModel, nonvacuousContext, selectedModel, modelAt]

inductive SelectedGravitationalFrequencyShiftIndex where
  | description
  | regime
  | emitter
  | receiver
  | signal
  | phenomenon
deriving DecidableEq, Repr

def mutateSelectedGravitationalFrequencyShiftIndex :
    SelectedGravitationalFrequencyShiftIndex →
      GravitationalFrequencyShiftModel Bool Bool Bool Bool Bool
  | .description => changedDescription
  | .regime => changedRegime
  | .emitter => changedEmitter
  | .receiver => changedReceiver
  | .signal => changedSignal
  | .phenomenon => changedPhenomenon

inductive GravitationalFrequencyShiftRelationComponent where
  | validity
  | staticComparison
  | sameKindClocks
  | signalTransfer
  | frequencyRelation
  | clockRateRelation
  | spectralShiftRelation
deriving DecidableEq, Repr

def mutateGravitationalFrequencyShiftRelation :
    GravitationalFrequencyShiftRelationComponent →
      GravitationalFrequencyShiftModel Bool Bool Bool Bool Bool
  | .validity => changedValidity
  | .staticComparison => changedStaticComparison
  | .sameKindClocks => changedSameKindClocks
  | .signalTransfer => changedSignalTransfer
  | .frequencyRelation => changedFrequencyRelation
  | .clockRateRelation => changedClockRateRelation
  | .spectralShiftRelation => changedSpectralShiftRelation

theorem all_six_selected_frequency_shift_indices_change_direct_semantics
    (index : SelectedGravitationalFrequencyShiftIndex) :
    nonvacuousModel.NonvacuousGravitationalFrequencyShiftAt ∧
      ¬((mutateSelectedGravitationalFrequencyShiftIndex index)
        |>.NonvacuousGravitationalFrequencyShiftAt) := by
  refine ⟨nonvacuous_model_exhibits_gravitational_frequency_shift, ?_⟩
  cases index <;>
    simp [mutateSelectedGravitationalFrequencyShiftIndex,
      changedDescription, changedRegime, changedEmitter, changedReceiver,
      changedSignal, changedPhenomenon,
      GravitationalFrequencyShiftModel.NonvacuousGravitationalFrequencyShiftAt,
      nonvacuousModel, nonvacuousContext, selectedModel, modelAt]

theorem all_seven_frequency_shift_relation_families_change_direct_semantics
    (component : GravitationalFrequencyShiftRelationComponent) :
    nonvacuousModel.NonvacuousGravitationalFrequencyShiftAt ∧
      ¬((mutateGravitationalFrequencyShiftRelation component)
        |>.NonvacuousGravitationalFrequencyShiftAt) := by
  refine ⟨nonvacuous_model_exhibits_gravitational_frequency_shift, ?_⟩
  cases component <;>
    simp [mutateGravitationalFrequencyShiftRelation, changedValidity,
      changedStaticComparison, changedSameKindClocks, changedSignalTransfer,
      changedFrequencyRelation, changedClockRateRelation,
      changedSpectralShiftRelation,
      GravitationalFrequencyShiftModel.NonvacuousGravitationalFrequencyShiftAt,
      nonvacuousModel, nonvacuousContext, selectedModel, modelAt]

end ModelSensitivity

end GravitationalFrequencyShiftContext

end PhysicsLogic.Framework
