import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly

/-!
# Quantum Current Anomaly

Adler 1969, Witten 1982, and Seiberg-Witten 1994 independently require the
same current-level inference. A selected physical system has a classically
conserved current. A paper-local quantum calculation obstructs conservation,
and a separate criterion identifies that obstruction as a quantum current
anomaly.

The proof-free model retains both selected physical indices and all six
relation families used by that inference. Exact model selection therefore
preserves the paper-local meanings of system and current selection, classical
and quantum conservation, the quantum calculation, and anomaly
identification.

This component stops at the anomalous current. It does not calculate an
anomaly coefficient, select a finite anomaly-free subgroup, identify a
spontaneously broken phase, or count vacua. Those are distinct paper-local or
downstream technical inferences.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Philosophy.TheoryModel

universe uSystem uSymmetry uTheory uWorld uDerivation

/--
Technical data for applying the neutral current-anomaly semantics to a
selected physical system and a paper-local quantum calculation.
-/
structure QuantumCurrentAnomalyContext
    (System : Type uSystem) (Symmetry : Type uSymmetry) where
  selectedSystem : System
  selectedSymmetry : Symmetry
  foundation : CurrentAnomalyContext Symmetry
  selectedPhysicalSystem : System → Prop
  selectedCurrent : System → Symmetry → Prop
  quantumCurrentCalculation : System → Symmetry → Prop

/--
Proof-free data for one selected current-anomaly calculation. No field carries
a proof of setup, a completed quantum calculation, an anomaly, theory use, or
physical representation.
-/
structure QuantumCurrentAnomalyCalculationModel
    (System : Type uSystem) (Symmetry : Type uSymmetry) where
  system : System
  symmetry : Symmetry
  selectedPhysicalSystem : System → Prop
  selectedCurrent : System → Symmetry → Prop
  classicalCurrentConserved : Symmetry → Prop
  quantumCurrentConserved : Symmetry → Prop
  quantumCurrentCalculation : System → Symmetry → Prop
  hasQuantumCurrentAnomaly : Symmetry → Prop

/-- Selected system and current on the source side of an anomaly explanation. -/
structure QuantumCurrentAnomalyConstraint
    (System : Type uSystem) (Symmetry : Type uSymmetry) where
  system : System
  symmetry : Symmetry

/-- A common anomaly constraint paired with one paper-local derivation. -/
structure QuantumCurrentAnomalyDerivationConstraint
    (System : Type uSystem) (Symmetry : Type uSymmetry)
    (Derivation : Type uDerivation) where
  anomalyConstraint : QuantumCurrentAnomalyConstraint System Symmetry
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/-- The selected classically conserved current with its quantum anomaly. -/
structure QuantumCurrentAnomalyPhenomenon
    (System : Type uSystem) (Symmetry : Type uSymmetry) where
  system : System
  symmetry : Symmetry

/-- The containing theory is distinct from the selected calculation. -/
structure QuantumCurrentAnomalyTheory
    (Theory : Type uTheory) (System : Type uSystem)
    (Symmetry : Type uSymmetry) where
  theory : Theory
  calculation : QuantumCurrentAnomalyCalculationModel System Symmetry

/-- The represented physical world is distinct from model and theory. -/
structure QuantumCurrentAnomalyWorld
    (World : Type uWorld) (System : Type uSystem)
    (Symmetry : Type uSymmetry) where
  world : World
  calculation : QuantumCurrentAnomalyCalculationModel System Symmetry

/-- Exactly the current-level claims shared by all three paper adapters. -/
inductive QuantumCurrentAnomalyClaim where
  | selectedQuantumCurrentSemantics
  | classicalCurrentSetup
  | quantumCurrentCalculation
  | quantumObstructionBridge
  | anomalyCriterion
  | currentAnomalyRouteApplicable
  | quantumCurrentObstruction
  | identifiedQuantumCurrentAnomaly
  | establishedQuantumCurrentAnomaly
deriving DecidableEq, Repr

/-- Paper-local grounding of the selected technical model. -/
structure QuantumCurrentAnomalyInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (System : Type uSystem) (Symmetry : Type uSymmetry) where
  theoryUsesQuantumCurrentAnomalyModel :
    Theory → QuantumCurrentAnomalyCalculationModel System Symmetry → Prop
  quantumCurrentAnomalyModelRepresentsWorld :
    QuantumCurrentAnomalyCalculationModel System Symmetry → World → Prop
  theoryClaim :
    Theory → QuantumCurrentAnomalyCalculationModel System Symmetry →
      QuantumCurrentAnomalyClaim → Prop
  physicalClaim :
    World → QuantumCurrentAnomalyCalculationModel System Symmetry →
      QuantumCurrentAnomalyClaim → Prop

namespace QuantumCurrentAnomalyCalculationModel

variable
  {System : Type uSystem} {Symmetry : Type uSymmetry}
  (model : QuantumCurrentAnomalyCalculationModel System Symmetry)

def ClassicalCurrentSetup : Prop :=
  model.selectedPhysicalSystem model.system ∧
    model.selectedCurrent model.system model.symmetry ∧
      model.classicalCurrentConserved model.symmetry

def QuantumCurrentObstruction : Prop :=
  model.classicalCurrentConserved model.symmetry ∧
    ¬model.quantumCurrentConserved model.symmetry

def QuantumObstructionBridge : Prop :=
  model.quantumCurrentCalculation model.system model.symmetry →
    ¬model.quantumCurrentConserved model.symmetry

def AnomalyCriterion : Prop :=
  model.QuantumCurrentObstruction →
    model.hasQuantumCurrentAnomaly model.symmetry

def TechnicalRouteApplicable : Prop :=
  model.ClassicalCurrentSetup ∧
    model.quantumCurrentCalculation model.system model.symmetry ∧
      model.QuantumObstructionBridge ∧ model.AnomalyCriterion

/--
The direct physical content of a completed current-anomaly calculation,
without the context-equality certificate used at paper boundaries. The
implication-valued bridge and criterion are not retained here: their selected
outputs are the actual failed quantum conservation and identified anomaly.
-/
def NonvacuousQuantumCurrentAnomalyAt : Prop :=
  model.ClassicalCurrentSetup ∧
    model.quantumCurrentCalculation model.system model.symmetry ∧
        model.QuantumCurrentObstruction ∧
        model.hasQuantumCurrentAnomaly model.symmetry

/-- The selected source-side anomaly constraint. -/
def selectedQuantumCurrentAnomalyConstraint :
    QuantumCurrentAnomalyConstraint System Symmetry where
  system := model.system
  symmetry := model.symmetry

/-- The selected anomaly constraint paired with one paper-local derivation. -/
def selectedQuantumCurrentAnomalyDerivationConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    QuantumCurrentAnomalyDerivationConstraint
      System Symmetry Derivation where
  anomalyConstraint := model.selectedQuantumCurrentAnomalyConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact anomalous-current phenomenon selected by this model. -/
def selectedQuantumCurrentAnomalyPhenomenon :
    QuantumCurrentAnomalyPhenomenon System Symmetry where
  system := model.system
  symmetry := model.symmetry

end QuantumCurrentAnomalyCalculationModel

def quantumCurrentAnomalyTheoryAt
    {Theory : Type uTheory} {System : Type uSystem}
    {Symmetry : Type uSymmetry}
    (theory : Theory)
    (calculation : QuantumCurrentAnomalyCalculationModel System Symmetry) :
    QuantumCurrentAnomalyTheory Theory System Symmetry :=
  ⟨theory, calculation⟩

def quantumCurrentAnomalyWorldAt
    {World : Type uWorld} {System : Type uSystem}
    {Symmetry : Type uSymmetry}
    (world : World)
    (calculation : QuantumCurrentAnomalyCalculationModel System Symmetry) :
    QuantumCurrentAnomalyWorld World System Symmetry :=
  ⟨world, calculation⟩

namespace QuantumCurrentAnomalyContext

variable
  {System : Type uSystem} {Symmetry : Type uSymmetry}
  (context : QuantumCurrentAnomalyContext System Symmetry)

/-- The complete context-induced proof-free model at two selected indices. -/
def modelAt
    (system : System) (symmetry : Symmetry) :
    QuantumCurrentAnomalyCalculationModel System Symmetry :=
  {
    system := system
    symmetry := symmetry
    selectedPhysicalSystem := context.selectedPhysicalSystem
    selectedCurrent := context.selectedCurrent
    classicalCurrentConserved := context.foundation.classicalCurrentConserved
    quantumCurrentConserved := context.foundation.quantumCurrentConserved
    quantumCurrentCalculation := context.quantumCurrentCalculation
    hasQuantumCurrentAnomaly := context.foundation.hasQuantumCurrentAnomaly
  }

/--
The unique current-anomaly model fixed by the context's two selected physical
values and six route-used relation families.
-/
def selectedModel : QuantumCurrentAnomalyCalculationModel System Symmetry :=
  context.modelAt context.selectedSystem context.selectedSymmetry

/--
Exact selected semantics is equality with the context-owned model, not a model
reconstructed from a candidate's own two indices.
-/
def SelectedQuantumCurrentSemanticsAt
    (model : QuantumCurrentAnomalyCalculationModel System Symmetry) : Prop :=
  model = context.selectedModel

def ClassicalCurrentSetupAt
    (_context : QuantumCurrentAnomalyContext System Symmetry)
    (model : QuantumCurrentAnomalyCalculationModel System Symmetry) : Prop :=
  model.ClassicalCurrentSetup

def QuantumObstructionBridgeAt
    (_context : QuantumCurrentAnomalyContext System Symmetry)
    (model : QuantumCurrentAnomalyCalculationModel System Symmetry) : Prop :=
  model.QuantumObstructionBridge

def AnomalyCriterionAt
    (_context : QuantumCurrentAnomalyContext System Symmetry)
    (model : QuantumCurrentAnomalyCalculationModel System Symmetry) : Prop :=
  model.AnomalyCriterion

/--
The exact pre-quantum-calculation boundary: context-owned semantics and the
selected physical system, current, and classical conservation law.
-/
def SelectedClassicalCurrentSetupAt
    (model : QuantumCurrentAnomalyCalculationModel System Symmetry) : Prop :=
  context.SelectedQuantumCurrentSemanticsAt model ∧
    model.ClassicalCurrentSetup

def CurrentAnomalyRouteApplicableAt
    (model : QuantumCurrentAnomalyCalculationModel System Symmetry) : Prop :=
  context.SelectedQuantumCurrentSemanticsAt model ∧
    model.TechnicalRouteApplicable

/--
The output-led established result retains exact selected setup, the performed
quantum calculation, failed quantum conservation, and anomaly identification.
The implication-valued bridge, criterion, and complete route are reconstructed
from these direct facts.
-/
def EstablishedQuantumCurrentAnomalyAt
    (model : QuantumCurrentAnomalyCalculationModel System Symmetry) : Prop :=
  context.SelectedClassicalCurrentSetupAt model ∧
    model.quantumCurrentCalculation model.system model.symmetry ∧
      model.QuantumCurrentObstruction ∧
        model.hasQuantumCurrentAnomaly model.symmetry

/-!
The ordinary explanatory projection requires the complete selected classical
setup, quantum calculation, obstruction bridge, and anomaly criterion. Its
phenomenon retains the actual classical-to-quantum obstruction and identified
anomaly, not merely an implication-valued route.
-/
def toStructuralExplanationContext
    (model : QuantumCurrentAnomalyCalculationModel System Symmetry) :
    StructuralExplanationContext
      (QuantumCurrentAnomalyCalculationModel System Symmetry)
      (QuantumCurrentAnomalyConstraint System Symmetry)
      (QuantumCurrentAnomalyPhenomenon System Symmetry)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedQuantumCurrentAnomalyConstraint ∧
        scope = () ∧
          context.CurrentAnomalyRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedQuantumCurrentAnomalyPhenomenon ∧
        scope = () ∧ candidate.NonvacuousQuantumCurrentAnomalyAt

/-- Structural explanation of one selected quantum current anomaly. -/
def DirectStructuralQuantumCurrentAnomalyExplanationAt
    (model : QuantumCurrentAnomalyCalculationModel System Symmetry) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedQuantumCurrentAnomalyPhenomenon ()

/-!
The source-sensitive projection retains the same anomalous-current phenomenon
while additionally requiring a typed paper-local derivation and the complete
shared technical route.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : QuantumCurrentAnomalyCalculationModel System Symmetry)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (QuantumCurrentAnomalyCalculationModel System Symmetry)
      (QuantumCurrentAnomalyDerivationConstraint
        System Symmetry Derivation)
      (QuantumCurrentAnomalyPhenomenon System Symmetry)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedQuantumCurrentAnomalyDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            context.CurrentAnomalyRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedQuantumCurrentAnomalyPhenomenon ∧
        scope = () ∧ candidate.NonvacuousQuantumCurrentAnomalyAt

/-- Source-sensitive explanation of one selected quantum current anomaly. -/
def DirectSourceStructuralQuantumCurrentAnomalyExplanationAt
    (model : QuantumCurrentAnomalyCalculationModel System Symmetry)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedQuantumCurrentAnomalyPhenomenon ()

theorem established_quantum_current_anomaly_iff_selected_setup_and_outputs
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry} :
    context.EstablishedQuantumCurrentAnomalyAt model ↔
      context.SelectedClassicalCurrentSetupAt model ∧
        model.quantumCurrentCalculation model.system model.symmetry ∧
          model.QuantumCurrentObstruction ∧
            model.hasQuantumCurrentAnomaly model.symmetry := by
  rfl

def QuantumCurrentAnomalyClaimHoldsAt
    (model : QuantumCurrentAnomalyCalculationModel System Symmetry)
    (claim : QuantumCurrentAnomalyClaim) : Prop :=
  match claim with
  | .selectedQuantumCurrentSemantics =>
      context.SelectedQuantumCurrentSemanticsAt model
  | .classicalCurrentSetup => model.ClassicalCurrentSetup
  | .quantumCurrentCalculation =>
      model.quantumCurrentCalculation model.system model.symmetry
  | .quantumObstructionBridge => model.QuantumObstructionBridge
  | .anomalyCriterion => model.AnomalyCriterion
  | .currentAnomalyRouteApplicable =>
      context.CurrentAnomalyRouteApplicableAt model
  | .quantumCurrentObstruction => model.QuantumCurrentObstruction
  | .identifiedQuantumCurrentAnomaly =>
      model.hasQuantumCurrentAnomaly model.symmetry
  | .establishedQuantumCurrentAnomaly =>
      context.EstablishedQuantumCurrentAnomalyAt model

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      QuantumCurrentAnomalyInterpretation Theory World System Symmetry) :
    TheoryModelContext
      (QuantumCurrentAnomalyWorld World System Symmetry)
      (QuantumCurrentAnomalyTheory Theory System Symmetry)
      (QuantumCurrentAnomalyCalculationModel System Symmetry)
      QuantumCurrentAnomalyClaim Unit where
  modelOf model theory :=
    theory.calculation = model ∧
      context.SelectedClassicalCurrentSetupAt model ∧
        interpretation.theoryUsesQuantumCurrentAnomalyModel
          theory.theory model
  represents model world _scope :=
    world.calculation = model ∧
      context.SelectedClassicalCurrentSetupAt model ∧
        interpretation.quantumCurrentAnomalyModelRepresentsWorld
          model world.world
  modelEntails model claim _scope :=
    context.SelectedQuantumCurrentSemanticsAt model ∧
      context.QuantumCurrentAnomalyClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesQuantumCurrentAnomalyModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim
        theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.quantumCurrentAnomalyModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim
        world.world world.calculation claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      QuantumCurrentAnomalyInterpretation Theory World System Symmetry)
    (theory : Theory) (world : World)
    (model : QuantumCurrentAnomalyCalculationModel System Symmetry) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (quantumCurrentAnomalyTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (quantumCurrentAnomalyWorldAt world model) ()

def TheoryModelGroundedQuantumCurrentAnomalyAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      QuantumCurrentAnomalyInterpretation Theory World System Symmetry)
    (theory : Theory) (world : World)
    (model : QuantumCurrentAnomalyCalculationModel System Symmetry) : Prop :=
  context.EstablishedQuantumCurrentAnomalyAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculation_bridge_and_criterion_make_route_applicable
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (selected : context.SelectedQuantumCurrentSemanticsAt model)
    (setup : context.ClassicalCurrentSetupAt model)
    (calculation :
      model.quantumCurrentCalculation model.system model.symmetry)
    (bridge : context.QuantumObstructionBridgeAt model)
    (criterion : context.AnomalyCriterionAt model) :
    context.CurrentAnomalyRouteApplicableAt model :=
  ⟨selected, setup, calculation, bridge, criterion⟩

theorem applicable_route_establishes_quantum_current_anomaly
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (applicable : context.CurrentAnomalyRouteApplicableAt model) :
    context.EstablishedQuantumCurrentAnomalyAt model := by
  rcases applicable with
    ⟨selected, setup, calculation, bridge, criterion⟩
  have obstruction : model.QuantumCurrentObstruction :=
    ⟨setup.2.2, bridge calculation⟩
  exact ⟨⟨selected, setup⟩, calculation, obstruction, criterion obstruction⟩

/-- The applicable route directly exhibits the selected anomalous current. -/
theorem applicable_route_exhibits_quantum_current_anomaly_phenomenon
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (applicable : context.CurrentAnomalyRouteApplicableAt model) :
    model.NonvacuousQuantumCurrentAnomalyAt := by
  rcases applicable with
    ⟨_selected, setup, calculation, bridge, criterion⟩
  have obstruction : model.QuantumCurrentObstruction :=
    ⟨setup.2.2, bridge calculation⟩
  exact ⟨setup, calculation, obstruction, criterion obstruction⟩

/-- The complete current-anomaly route realizes the ordinary explanation. -/
theorem applicable_route_realizes_structural_quantum_current_anomaly_explanation
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (applicable : context.CurrentAnomalyRouteApplicableAt model) :
    context.DirectStructuralQuantumCurrentAnomalyExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedQuantumCurrentAnomalyConstraint
      model.selectedQuantumCurrentAnomalyPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _scope, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_quantum_current_anomaly_phenomenon
            candidateRoute⟩

/-!
A realized paper-local derivation and complete shared route explain the
selected anomalous current without consuming an established endpoint or the
ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_quantum_current_anomaly_explanation
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.CurrentAnomalyRouteApplicableAt model) :
    context.DirectSourceStructuralQuantumCurrentAnomalyExplanationAt model
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedQuantumCurrentAnomalyDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedQuantumCurrentAnomalyPhenomenon ()
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _scope, _source, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_quantum_current_anomaly_phenomenon
            candidateRoute⟩

/-- A source-sensitive current-anomaly explanation exposes its derivation. -/
theorem source_structural_quantum_current_anomaly_explanation_exposes_derivation
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralQuantumCurrentAnomalyExplanationAt model
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/-- A source-sensitive current-anomaly explanation entails the ordinary one. -/
theorem
    source_structural_quantum_current_anomaly_explanation_entails_ordinary_explanation
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralQuantumCurrentAnomalyExplanationAt model
        sourceDerivation derivationObtains) :
    context.DirectStructuralQuantumCurrentAnomalyExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_quantum_current_anomaly_explanation
        satisfied.2.2.2.2

theorem established_anomaly_exhibits_nonvacuous_quantum_current_anomaly
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (established : context.EstablishedQuantumCurrentAnomalyAt model) :
    model.NonvacuousQuantumCurrentAnomalyAt :=
  ⟨established.1.2, established.2.1, established.2.2.1,
    established.2.2.2⟩

theorem established_anomaly_reconstructs_complete_route
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (established : context.EstablishedQuantumCurrentAnomalyAt model) :
    context.CurrentAnomalyRouteApplicableAt model :=
  ⟨established.1.1, established.1.2, established.2.1,
    (fun _calculation => established.2.2.1.2),
    (fun _obstruction => established.2.2.2)⟩

theorem established_anomaly_realizes_every_shared_claim
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (established : context.EstablishedQuantumCurrentAnomalyAt model) :
    ∀ claim, context.QuantumCurrentAnomalyClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedQuantumCurrentSemantics => exact established.1.1
  | classicalCurrentSetup => exact established.1.2
  | quantumCurrentCalculation => exact established.2.1
  | quantumObstructionBridge =>
      exact fun _calculation => established.2.2.1.2
  | anomalyCriterion => exact fun _obstruction => established.2.2.2
  | currentAnomalyRouteApplicable =>
      exact context.established_anomaly_reconstructs_complete_route established
  | quantumCurrentObstruction => exact established.2.2.1
  | identifiedQuantumCurrentAnomaly => exact established.2.2.2
  | establishedQuantumCurrentAnomaly => exact established

theorem established_anomaly_exposes_selected_semantics
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (established : context.EstablishedQuantumCurrentAnomalyAt model) :
    context.SelectedQuantumCurrentSemanticsAt model :=
  established.1.1

theorem established_anomaly_exposes_complete_setup
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (established : context.EstablishedQuantumCurrentAnomalyAt model) :
    model.ClassicalCurrentSetup ∧
      model.quantumCurrentCalculation model.system model.symmetry :=
  ⟨established.1.2, established.2.1⟩

theorem established_anomaly_exposes_route_bridges
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (established : context.EstablishedQuantumCurrentAnomalyAt model) :
    model.QuantumObstructionBridge ∧ model.AnomalyCriterion :=
  ⟨(fun _calculation => established.2.2.1.2),
    (fun _obstruction => established.2.2.2)⟩

theorem established_anomaly_exposes_classical_conservation
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (established : context.EstablishedQuantumCurrentAnomalyAt model) :
    model.classicalCurrentConserved model.symmetry :=
  established.1.2.2.2

theorem established_anomaly_exposes_quantum_obstruction
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (established : context.EstablishedQuantumCurrentAnomalyAt model) :
    model.QuantumCurrentObstruction :=
  established.2.2.1

theorem established_anomaly_exposes_identified_anomaly
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (established : context.EstablishedQuantumCurrentAnomalyAt model) :
    model.hasQuantumCurrentAnomaly model.symmetry :=
  established.2.2.2

theorem established_anomaly_exposes_complete_route
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (established : context.EstablishedQuantumCurrentAnomalyAt model) :
    context.CurrentAnomalyRouteApplicableAt model :=
  context.established_anomaly_reconstructs_complete_route established

/--
Ground an exact selected classical-current setup through explicit paper-local
theory use, world representation, and conditional claim transfers. No quantum
calculation, obstruction bridge, anomaly criterion, or result is assumed.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      QuantumCurrentAnomalyInterpretation Theory World System Symmetry)
    (theory : Theory) (world : World)
    (model : QuantumCurrentAnomalyCalculationModel System Symmetry)
    (setup : context.SelectedClassicalCurrentSetupAt model)
    (theoryUses :
      interpretation.theoryUsesQuantumCurrentAnomalyModel theory model)
    (represents :
      interpretation.quantumCurrentAnomalyModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.QuantumCurrentAnomalyClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.QuantumCurrentAnomalyClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_classical_setup
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      QuantumCurrentAnomalyInterpretation Theory World System Symmetry)
    {theory : Theory} {world : World}
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedClassicalCurrentSetupAt model :=
  grounding.1.1.2.1

theorem established_anomaly_and_grounding_establish_grounded_anomaly
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      QuantumCurrentAnomalyInterpretation Theory World System Symmetry}
    {theory : Theory} {world : World}
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (established : context.EstablishedQuantumCurrentAnomalyAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedQuantumCurrentAnomalyAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_anomaly_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      QuantumCurrentAnomalyInterpretation Theory World System Symmetry}
    {theory : Theory} {world : World}
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (grounded :
      context.TheoryModelGroundedQuantumCurrentAnomalyAt
        interpretation theory world model) :
    context.CurrentAnomalyRouteApplicableAt model :=
  context.established_anomaly_reconstructs_complete_route grounded.1

theorem grounded_anomaly_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      QuantumCurrentAnomalyInterpretation Theory World System Symmetry}
    {theory : Theory} {world : World}
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (grounded :
      context.TheoryModelGroundedQuantumCurrentAnomalyAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_anomaly_exposes_quantum_obstruction
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      QuantumCurrentAnomalyInterpretation Theory World System Symmetry}
    {theory : Theory} {world : World}
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (grounded :
      context.TheoryModelGroundedQuantumCurrentAnomalyAt
        interpretation theory world model) :
    model.QuantumCurrentObstruction :=
  grounded.1.2.2.1

theorem grounded_anomaly_transfers_all_claims
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      QuantumCurrentAnomalyInterpretation Theory World System Symmetry}
    {theory : Theory} {world : World}
    {model : QuantumCurrentAnomalyCalculationModel System Symmetry}
    (grounded :
      context.TheoryModelGroundedQuantumCurrentAnomalyAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (quantumCurrentAnomalyTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (quantumCurrentAnomalyWorldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨context.established_anomaly_exposes_selected_semantics grounded.1,
      context.established_anomaly_realizes_every_shared_claim
        grounded.1 claim⟩
  exact ⟨grounded.2.1.2 claim modelConclusion,
    grounded.2.2.2 claim modelConclusion⟩

namespace Countermodels

def classicalSetupWithoutCalculation :
    QuantumCurrentAnomalyContext Unit Unit where
  selectedSystem := ()
  selectedSymmetry := ()
  foundation :=
    { classicalCurrentConserved := fun _ => True
      quantumCurrentConserved := fun _ => True
      hasQuantumCurrentAnomaly := fun _ => False }
  selectedPhysicalSystem := fun _ => True
  selectedCurrent := fun _ _ => True
  quantumCurrentCalculation := fun _ _ => False

def classicalSetupWithoutCalculationModel :
    QuantumCurrentAnomalyCalculationModel Unit Unit :=
  classicalSetupWithoutCalculation.selectedModel

theorem classical_current_setup_does_not_supply_quantum_calculation :
    classicalSetupWithoutCalculationModel.ClassicalCurrentSetup ∧
      ¬classicalSetupWithoutCalculationModel.quantumCurrentCalculation () () :=
  ⟨⟨trivial, trivial, trivial⟩, id⟩

def calculationWithoutObstructionBridge :
    QuantumCurrentAnomalyContext Unit Unit where
  selectedSystem := ()
  selectedSymmetry := ()
  foundation := classicalSetupWithoutCalculation.foundation
  selectedPhysicalSystem := fun _ => True
  selectedCurrent := fun _ _ => True
  quantumCurrentCalculation := fun _ _ => True

def calculationWithoutObstructionBridgeModel :
    QuantumCurrentAnomalyCalculationModel Unit Unit :=
  calculationWithoutObstructionBridge.selectedModel

theorem calculation_without_bridge_does_not_supply_quantum_obstruction :
    calculationWithoutObstructionBridgeModel.ClassicalCurrentSetup ∧
      calculationWithoutObstructionBridgeModel.quantumCurrentCalculation () () ∧
      ¬calculationWithoutObstructionBridgeModel.QuantumCurrentObstruction := by
  refine ⟨⟨trivial, trivial, trivial⟩, trivial, ?_⟩
  intro obstruction
  exact obstruction.2 trivial

def obstructionWithoutAnomalyCriterion :
    QuantumCurrentAnomalyContext Unit Unit where
  selectedSystem := ()
  selectedSymmetry := ()
  foundation :=
    { classicalCurrentConserved := fun _ => True
      quantumCurrentConserved := fun _ => False
      hasQuantumCurrentAnomaly := fun _ => False }
  selectedPhysicalSystem := fun _ => True
  selectedCurrent := fun _ _ => True
  quantumCurrentCalculation := fun _ _ => True

def obstructionWithoutAnomalyCriterionModel :
    QuantumCurrentAnomalyCalculationModel Unit Unit :=
  obstructionWithoutAnomalyCriterion.selectedModel

theorem quantum_obstruction_without_criterion_does_not_identify_anomaly :
    obstructionWithoutAnomalyCriterionModel.QuantumCurrentObstruction ∧
      ¬obstructionWithoutAnomalyCriterionModel.hasQuantumCurrentAnomaly () :=
  ⟨⟨trivial, id⟩, id⟩

def vacuousBridgeAndCriterionWithoutSetup :
    QuantumCurrentAnomalyContext Unit Unit where
  selectedSystem := ()
  selectedSymmetry := ()
  foundation :=
    { classicalCurrentConserved := fun _ => False
      quantumCurrentConserved := fun _ => True
      hasQuantumCurrentAnomaly := fun _ => False }
  selectedPhysicalSystem := fun _ => False
  selectedCurrent := fun _ _ => False
  quantumCurrentCalculation := fun _ _ => False

def vacuousBridgeAndCriterionWithoutSetupModel :
    QuantumCurrentAnomalyCalculationModel Unit Unit :=
  vacuousBridgeAndCriterionWithoutSetup.selectedModel

theorem implication_valued_bridge_and_criterion_without_setup_or_calculation_are_not_applicable :
    vacuousBridgeAndCriterionWithoutSetupModel.QuantumObstructionBridge ∧
      vacuousBridgeAndCriterionWithoutSetupModel.AnomalyCriterion ∧
      ¬vacuousBridgeAndCriterionWithoutSetupModel.ClassicalCurrentSetup ∧
      ¬vacuousBridgeAndCriterionWithoutSetupModel.quantumCurrentCalculation () () ∧
      ¬vacuousBridgeAndCriterionWithoutSetup.CurrentAnomalyRouteApplicableAt
        vacuousBridgeAndCriterionWithoutSetupModel ∧
      ¬vacuousBridgeAndCriterionWithoutSetup.EstablishedQuantumCurrentAnomalyAt
        vacuousBridgeAndCriterionWithoutSetupModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro calculation
    exact False.elim calculation
  · intro obstruction
    exact False.elim obstruction.1
  · intro setup
    exact setup.1
  · intro calculation
    exact calculation
  · intro route
    exact route.2.1.1
  · intro established
    exact established.1.2.1

def establishedAnomaly :
    QuantumCurrentAnomalyContext Unit Unit where
  selectedSystem := ()
  selectedSymmetry := ()
  foundation :=
    { classicalCurrentConserved := fun _ => True
      quantumCurrentConserved := fun _ => False
      hasQuantumCurrentAnomaly := fun _ => True }
  selectedPhysicalSystem := fun _ => True
  selectedCurrent := fun _ _ => True
  quantumCurrentCalculation := fun _ _ => True

def establishedAnomalyModel :
    QuantumCurrentAnomalyCalculationModel Unit Unit :=
  establishedAnomaly.selectedModel

theorem established_anomaly_is_realized :
    establishedAnomaly.EstablishedQuantumCurrentAnomalyAt
      establishedAnomalyModel :=
  ⟨⟨rfl, ⟨trivial, trivial, trivial⟩⟩,
    trivial, ⟨trivial, id⟩, trivial⟩

/-!
The complete technical route, established anomaly, and ordinary explanation
do not determine which paper-local quantum derivation obtained.
-/
theorem
    completed_quantum_current_anomaly_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    establishedAnomaly.CurrentAnomalyRouteApplicableAt
        establishedAnomalyModel ∧
      establishedAnomaly.EstablishedQuantumCurrentAnomalyAt
          establishedAnomalyModel ∧
        establishedAnomaly.DirectStructuralQuantumCurrentAnomalyExplanationAt
            establishedAnomalyModel ∧
          ¬(establishedAnomaly
            |>.DirectSourceStructuralQuantumCurrentAnomalyExplanationAt
              establishedAnomalyModel () (fun _ : Unit => False)) := by
  have route :=
    establishedAnomaly.established_anomaly_reconstructs_complete_route
      established_anomaly_is_realized
  refine
    ⟨route, established_anomaly_is_realized,
      establishedAnomaly
        |>.applicable_route_realizes_structural_quantum_current_anomaly_explanation
          route,
      ?_⟩
  intro sourced
  exact
    establishedAnomaly
      |>.source_structural_quantum_current_anomaly_explanation_exposes_derivation
        sourced

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def theoryRejectsEstablishedAnomaly :
    QuantumCurrentAnomalyInterpretation
      TestTheory TestWorld Unit Unit where
  theoryUsesQuantumCurrentAnomalyModel := fun _ _ => True
  quantumCurrentAnomalyModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedQuantumCurrentAnomaly
  physicalClaim := fun _ _ _ => True

theorem established_anomaly_does_not_supply_theory_model_grounding :
    establishedAnomaly.EstablishedQuantumCurrentAnomalyAt
        establishedAnomalyModel ∧
      ¬establishedAnomaly.TheoryModelGroundingAt
        theoryRejectsEstablishedAnomaly .selected .selected
        establishedAnomalyModel := by
  refine
    ⟨established_anomaly_is_realized, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      QuantumCurrentAnomalyClaim.establishedQuantumCurrentAnomaly
      ⟨established_anomaly_is_realized.1.1,
        establishedAnomaly
          |>.established_anomaly_realizes_every_shared_claim
            established_anomaly_is_realized
            .establishedQuantumCurrentAnomaly⟩
  exact transferred.2 rfl

def allAnomalyClaimsDeclaredTrue :
    QuantumCurrentAnomalyInterpretation
      TestTheory TestWorld Unit Unit where
  theoryUsesQuantumCurrentAnomalyModel := fun _ _ => True
  quantumCurrentAnomalyModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def exactGroundingWithoutQuantumCalculation :
    classicalSetupWithoutCalculation.TheoryModelGroundingAt
      allAnomalyClaimsDeclaredTrue .selected .selected
      classicalSetupWithoutCalculationModel := by
  apply
    classicalSetupWithoutCalculation.theory_model_inputs_establish_grounding
      allAnomalyClaimsDeclaredTrue .selected .selected
      classicalSetupWithoutCalculationModel
  · exact ⟨rfl, classical_current_setup_does_not_supply_quantum_calculation.1⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_current_anomaly_route :
    classicalSetupWithoutCalculation.TheoryModelGroundingAt
        allAnomalyClaimsDeclaredTrue .selected .selected
        classicalSetupWithoutCalculationModel ∧
      ¬classicalSetupWithoutCalculation.CurrentAnomalyRouteApplicableAt
        classicalSetupWithoutCalculationModel := by
  refine ⟨exactGroundingWithoutQuantumCalculation, ?_⟩
  intro route
  exact
    classical_current_setup_does_not_supply_quantum_calculation.2
      route.2.2.1

theorem selected_classical_current_setup_can_ground_without_quantum_anomaly :
    classicalSetupWithoutCalculation.SelectedClassicalCurrentSetupAt
        classicalSetupWithoutCalculationModel ∧
      classicalSetupWithoutCalculation.TheoryModelGroundingAt
          allAnomalyClaimsDeclaredTrue .selected .selected
          classicalSetupWithoutCalculationModel ∧
        ¬classicalSetupWithoutCalculationModel.quantumCurrentCalculation
            classicalSetupWithoutCalculationModel.system
              classicalSetupWithoutCalculationModel.symmetry ∧
          ¬classicalSetupWithoutCalculation.EstablishedQuantumCurrentAnomalyAt
            classicalSetupWithoutCalculationModel := by
  refine
    ⟨classicalSetupWithoutCalculation
        |>.theory_model_grounding_exposes_selected_classical_setup
          allAnomalyClaimsDeclaredTrue exactGroundingWithoutQuantumCalculation,
      exactGroundingWithoutQuantumCalculation,
      classical_current_setup_does_not_supply_quantum_calculation.2, ?_⟩
  intro established
  exact classical_current_setup_does_not_supply_quantum_calculation.2
    established.2.1

def quantumOutputsWithoutSelectedClassicalSetup :
    QuantumCurrentAnomalyContext Unit Unit where
  selectedSystem := ()
  selectedSymmetry := ()
  foundation :=
    { classicalCurrentConserved := fun _ => True
      quantumCurrentConserved := fun _ => False
      hasQuantumCurrentAnomaly := fun _ => True }
  selectedPhysicalSystem := fun _ => False
  selectedCurrent := fun _ _ => True
  quantumCurrentCalculation := fun _ _ => True

def quantumOutputsWithoutSelectedClassicalSetupModel :
    QuantumCurrentAnomalyCalculationModel Unit Unit :=
  quantumOutputsWithoutSelectedClassicalSetup.selectedModel

theorem quantum_outputs_without_selected_classical_setup_cannot_ground :
    quantumOutputsWithoutSelectedClassicalSetupModel.quantumCurrentCalculation
        quantumOutputsWithoutSelectedClassicalSetupModel.system
          quantumOutputsWithoutSelectedClassicalSetupModel.symmetry ∧
      quantumOutputsWithoutSelectedClassicalSetupModel.QuantumCurrentObstruction ∧
        quantumOutputsWithoutSelectedClassicalSetupModel.hasQuantumCurrentAnomaly
            quantumOutputsWithoutSelectedClassicalSetupModel.symmetry ∧
          ¬quantumOutputsWithoutSelectedClassicalSetup.TheoryModelGroundingAt
            allAnomalyClaimsDeclaredTrue .selected .selected
              quantumOutputsWithoutSelectedClassicalSetupModel := by
  refine ⟨trivial, ⟨trivial, id⟩, trivial, ?_⟩
  intro grounding
  have setup :=
    quantumOutputsWithoutSelectedClassicalSetup
      |>.theory_model_grounding_exposes_selected_classical_setup
        allAnomalyClaimsDeclaredTrue grounding
  exact setup.2.1

theorem theory_and_world_anomaly_claims_do_not_reconstruct_technical_route :
    let model := vacuousBridgeAndCriterionWithoutSetupModel
    let semantic :=
      vacuousBridgeAndCriterionWithoutSetup.toTheoryModelContext
        allAnomalyClaimsDeclaredTrue
    semantic.theoryEntails
        (quantumCurrentAnomalyTheoryAt TestTheory.selected model)
        .establishedQuantumCurrentAnomaly () ∧
      semantic.trueIn
          (quantumCurrentAnomalyWorldAt TestWorld.selected model)
          .establishedQuantumCurrentAnomaly () ∧
        ¬vacuousBridgeAndCriterionWithoutSetup.EstablishedQuantumCurrentAnomalyAt
          model := by
  dsimp
  exact
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      implication_valued_bridge_and_criterion_without_setup_or_calculation_are_not_applicable.2.2.2.2.2⟩

/-- A finite inhabited model in which the complete direct route is active. -/
def routeActiveContext :
    QuantumCurrentAnomalyContext Bool Bool where
  selectedSystem := false
  selectedSymmetry := true
  foundation :=
    { classicalCurrentConserved := fun symmetry => symmetry = true
      quantumCurrentConserved := fun symmetry => symmetry = false
      hasQuantumCurrentAnomaly := fun symmetry => symmetry = true }
  selectedPhysicalSystem := fun system => system = false
  selectedCurrent := fun system symmetry =>
    system = false ∧ symmetry = true
  quantumCurrentCalculation := fun system symmetry =>
    system = false ∧ symmetry = true

def routeActiveModel :
    QuantumCurrentAnomalyCalculationModel Bool Bool :=
  routeActiveContext.selectedModel

theorem route_active_model_realizes_nonvacuous_quantum_current_anomaly :
    routeActiveModel.NonvacuousQuantumCurrentAnomalyAt := by
  simp [QuantumCurrentAnomalyCalculationModel.NonvacuousQuantumCurrentAnomalyAt,
    QuantumCurrentAnomalyCalculationModel.ClassicalCurrentSetup,
    QuantumCurrentAnomalyCalculationModel.QuantumCurrentObstruction,
    routeActiveModel, routeActiveContext, selectedModel, modelAt]

inductive DirectQuantumCurrentIndex where
  | system
  | symmetry

def modelWithChangedDirectQuantumCurrentIndex :
    DirectQuantumCurrentIndex →
      QuantumCurrentAnomalyCalculationModel Bool Bool
  | .system => { routeActiveModel with system := true }
  | .symmetry => { routeActiveModel with symmetry := false }

inductive DirectQuantumCurrentRelation where
  | systemSelection
  | currentSelection
  | classicalConservation
  | quantumConservation
  | quantumCalculation
  | anomalyIdentification

def modelWithChangedDirectQuantumCurrentRelation :
    DirectQuantumCurrentRelation →
      QuantumCurrentAnomalyCalculationModel Bool Bool
  | .systemSelection =>
      { routeActiveModel with selectedPhysicalSystem := fun _ => False }
  | .currentSelection =>
      { routeActiveModel with selectedCurrent := fun _ _ => False }
  | .classicalConservation =>
      { routeActiveModel with classicalCurrentConserved := fun _ => False }
  | .quantumConservation =>
      { routeActiveModel with quantumCurrentConserved := fun _ => True }
  | .quantumCalculation =>
      { routeActiveModel with quantumCurrentCalculation := fun _ _ => False }
  | .anomalyIdentification =>
      { routeActiveModel with hasQuantumCurrentAnomaly := fun _ => False }

theorem all_two_selected_quantum_current_indices_are_directly_active :
    ∀ index : DirectQuantumCurrentIndex,
      ¬QuantumCurrentAnomalyCalculationModel.NonvacuousQuantumCurrentAnomalyAt
        (modelWithChangedDirectQuantumCurrentIndex index) := by
  intro index
  cases index <;>
  simp [QuantumCurrentAnomalyCalculationModel.NonvacuousQuantumCurrentAnomalyAt,
    QuantumCurrentAnomalyCalculationModel.ClassicalCurrentSetup,
    QuantumCurrentAnomalyCalculationModel.QuantumCurrentObstruction,
    modelWithChangedDirectQuantumCurrentIndex,
    routeActiveModel, routeActiveContext, selectedModel, modelAt]

theorem all_six_quantum_current_relation_families_are_directly_active :
    ∀ relation : DirectQuantumCurrentRelation,
      ¬QuantumCurrentAnomalyCalculationModel.NonvacuousQuantumCurrentAnomalyAt
        (modelWithChangedDirectQuantumCurrentRelation relation) := by
  intro relation
  cases relation <;>
  simp [QuantumCurrentAnomalyCalculationModel.NonvacuousQuantumCurrentAnomalyAt,
    QuantumCurrentAnomalyCalculationModel.ClassicalCurrentSetup,
    QuantumCurrentAnomalyCalculationModel.QuantumCurrentObstruction,
    modelWithChangedDirectQuantumCurrentRelation,
    routeActiveModel, routeActiveContext, selectedModel, modelAt]

theorem all_eight_quantum_current_model_components_are_directly_active :
    (∀ index : DirectQuantumCurrentIndex,
      ¬QuantumCurrentAnomalyCalculationModel.NonvacuousQuantumCurrentAnomalyAt
        (modelWithChangedDirectQuantumCurrentIndex index)) ∧
      ∀ relation : DirectQuantumCurrentRelation,
        ¬QuantumCurrentAnomalyCalculationModel.NonvacuousQuantumCurrentAnomalyAt
          (modelWithChangedDirectQuantumCurrentRelation relation) :=
  ⟨all_two_selected_quantum_current_indices_are_directly_active,
    all_six_quantum_current_relation_families_are_directly_active⟩

/-- Finite context auditing every component retained by exact equality. -/
def selectedSemanticsContext :
    QuantumCurrentAnomalyContext Bool Bool where
  selectedSystem := false
  selectedSymmetry := false
  foundation :=
    { classicalCurrentConserved := fun _ => False
      quantumCurrentConserved := fun _ => False
      hasQuantumCurrentAnomaly := fun _ => False }
  selectedPhysicalSystem := fun _ => False
  selectedCurrent := fun _ _ => False
  quantumCurrentCalculation := fun _ _ => False

def selectedSemanticsModel :
    QuantumCurrentAnomalyCalculationModel Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedSystemModel :
    QuantumCurrentAnomalyCalculationModel Bool Bool :=
  { selectedSemanticsModel with system := true }

def changedSymmetryModel :
    QuantumCurrentAnomalyCalculationModel Bool Bool :=
  { selectedSemanticsModel with symmetry := true }

def changedSystemSelectionModel :
    QuantumCurrentAnomalyCalculationModel Bool Bool :=
  { selectedSemanticsModel with selectedPhysicalSystem := fun _ => True }

def changedCurrentSelectionModel :
    QuantumCurrentAnomalyCalculationModel Bool Bool :=
  { selectedSemanticsModel with selectedCurrent := fun _ _ => True }

def changedClassicalConservationModel :
    QuantumCurrentAnomalyCalculationModel Bool Bool :=
  { selectedSemanticsModel with classicalCurrentConserved := fun _ => True }

def changedQuantumConservationModel :
    QuantumCurrentAnomalyCalculationModel Bool Bool :=
  { selectedSemanticsModel with quantumCurrentConserved := fun _ => True }

def changedQuantumCalculationModel :
    QuantumCurrentAnomalyCalculationModel Bool Bool :=
  { selectedSemanticsModel with quantumCurrentCalculation := fun _ _ => True }

def changedAnomalyIdentificationModel :
    QuantumCurrentAnomalyCalculationModel Bool Bool :=
  { selectedSemanticsModel with hasQuantumCurrentAnomaly := fun _ => True }

theorem all_two_selected_quantum_current_indices_are_observable :
    selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedSystemModel) ∧
      ¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedSymmetryModel := by
  refine ⟨rfl, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.system) equal
    simp [changedSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.symmetry) equal
    simp [changedSymmetryModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem all_six_quantum_current_relation_families_are_observable :
    (¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedSystemSelectionModel) ∧
      (¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedCurrentSelectionModel) ∧
      (¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedClassicalConservationModel) ∧
      (¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedQuantumConservationModel) ∧
      (¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedQuantumCalculationModel) ∧
      ¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedAnomalyIdentificationModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg (fun model => model.selectedPhysicalSystem false) selected
    simp [changedSystemSelectionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.selectedCurrent false false) selected
    simp [changedCurrentSelectionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.classicalCurrentConserved false) selected
    simp [changedClassicalConservationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.quantumCurrentConserved false) selected
    simp [changedQuantumConservationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.quantumCurrentCalculation false false) selected
    simp [changedQuantumCalculationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.hasQuantumCurrentAnomaly false) selected
    simp [changedAnomalyIdentificationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_quantum_current_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedSystemModel) ∧
      ¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedSymmetryModel) ∧
    ((¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedSystemSelectionModel) ∧
      (¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedCurrentSelectionModel) ∧
      (¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedClassicalConservationModel) ∧
      (¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedQuantumConservationModel) ∧
      (¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedQuantumCalculationModel) ∧
      ¬selectedSemanticsContext.SelectedQuantumCurrentSemanticsAt
        changedAnomalyIdentificationModel) :=
  ⟨all_two_selected_quantum_current_indices_are_observable,
    all_six_quantum_current_relation_families_are_observable⟩

inductive PhysicalQuantumCurrentAnomalySource where
  | adler1969
  | witten1982
  | seibergWitten1994
deriving DecidableEq, Repr

inductive PhysicalQuantumCurrentAnomalySystem where
  | masslessSpinorElectrodynamics
  | pureNOneSUN
  | pureNTwoSUTwo
deriving DecidableEq, Repr

inductive PhysicalQuantumCurrentAnomalyMechanism where
  | vectorGaugeInvariantAxialTriangle
  | singleAdjointWeylInstantonMeasure
  | twoAdjointWeylInstantonMeasure
deriving DecidableEq, Repr

structure PhysicalQuantumCurrentAnomalyReadout where
  source : PhysicalQuantumCurrentAnomalySource
  system : PhysicalQuantumCurrentAnomalySystem
  mechanism : PhysicalQuantumCurrentAnomalyMechanism
  spacetimeDimension : Nat
  colors : Nat
  matterFlavors : Nat
  adjointWeylFields : Nat
  instantonNumber : Nat
  fermionZeroModes : Nat
  anomalyCoefficient : Nat
  externalPhotonLegs : Nat
  classicalCurrentConserved : Bool
  vectorGaugeWardIdentityPreserved : Bool
  quantumAxialCurrentConserved : Bool
  anomalousTriangleSurfaceTermNonzero : Bool
  gaugeInvariantPrescriptionSelected : Bool
  momentumShiftWithoutSurfaceTermPermitted : Bool
  residualSymmetryDerivedInCurrentComponent : Bool
  vacuumMultiplicityDerivedInCurrentComponent : Bool

def physicalAdler1969AxialTriangleReadout :
    PhysicalQuantumCurrentAnomalyReadout where
  source := .adler1969
  system := .masslessSpinorElectrodynamics
  mechanism := .vectorGaugeInvariantAxialTriangle
  spacetimeDimension := 4
  colors := 0
  matterFlavors := 1
  adjointWeylFields := 0
  instantonNumber := 0
  fermionZeroModes := 0
  anomalyCoefficient := 1
  externalPhotonLegs := 2
  classicalCurrentConserved := true
  vectorGaugeWardIdentityPreserved := true
  quantumAxialCurrentConserved := false
  anomalousTriangleSurfaceTermNonzero := true
  gaugeInvariantPrescriptionSelected := true
  momentumShiftWithoutSurfaceTermPermitted := false
  residualSymmetryDerivedInCurrentComponent := false
  vacuumMultiplicityDerivedInCurrentComponent := false

def physicalWitten1982AdjointCurrentReadout :
    PhysicalQuantumCurrentAnomalyReadout where
  source := .witten1982
  system := .pureNOneSUN
  mechanism := .singleAdjointWeylInstantonMeasure
  spacetimeDimension := 4
  colors := 3
  matterFlavors := 0
  adjointWeylFields := 1
  instantonNumber := 1
  fermionZeroModes := 6
  anomalyCoefficient := 6
  externalPhotonLegs := 0
  classicalCurrentConserved := true
  vectorGaugeWardIdentityPreserved := true
  quantumAxialCurrentConserved := false
  anomalousTriangleSurfaceTermNonzero := false
  gaugeInvariantPrescriptionSelected := true
  momentumShiftWithoutSurfaceTermPermitted := false
  residualSymmetryDerivedInCurrentComponent := false
  vacuumMultiplicityDerivedInCurrentComponent := false

def physicalSeibergWitten1994AdjointCurrentReadout :
    PhysicalQuantumCurrentAnomalyReadout where
  source := .seibergWitten1994
  system := .pureNTwoSUTwo
  mechanism := .twoAdjointWeylInstantonMeasure
  spacetimeDimension := 4
  colors := 2
  matterFlavors := 0
  adjointWeylFields := 2
  instantonNumber := 1
  fermionZeroModes := 8
  anomalyCoefficient := 8
  externalPhotonLegs := 0
  classicalCurrentConserved := true
  vectorGaugeWardIdentityPreserved := true
  quantumAxialCurrentConserved := false
  anomalousTriangleSurfaceTermNonzero := false
  gaugeInvariantPrescriptionSelected := true
  momentumShiftWithoutSurfaceTermPermitted := false
  residualSymmetryDerivedInCurrentComponent := false
  vacuumMultiplicityDerivedInCurrentComponent := false

def PhysicalAdlerAxialTriangleAnomalyAt
    (readout : PhysicalQuantumCurrentAnomalyReadout) : Prop :=
  readout.source = .adler1969 ∧
    readout.system = .masslessSpinorElectrodynamics ∧
      readout.mechanism = .vectorGaugeInvariantAxialTriangle ∧
        readout.spacetimeDimension = 4 ∧
          readout.externalPhotonLegs = 2 ∧
            readout.classicalCurrentConserved = true ∧
              readout.vectorGaugeWardIdentityPreserved = true ∧
                readout.quantumAxialCurrentConserved = false ∧
                  readout.anomalousTriangleSurfaceTermNonzero = true ∧
                    readout.gaugeInvariantPrescriptionSelected = true ∧
                      readout.momentumShiftWithoutSurfaceTermPermitted = false ∧
                        readout.residualSymmetryDerivedInCurrentComponent = false ∧
                          readout.vacuumMultiplicityDerivedInCurrentComponent = false

def PhysicalWittenAdjointCurrentAnomalyAt
    (readout : PhysicalQuantumCurrentAnomalyReadout) : Prop :=
  readout.source = .witten1982 ∧
    readout.system = .pureNOneSUN ∧
      readout.mechanism = .singleAdjointWeylInstantonMeasure ∧
        readout.adjointWeylFields = 1 ∧
          readout.instantonNumber = 1 ∧
            readout.fermionZeroModes = 2 * readout.colors ∧
              readout.anomalyCoefficient = readout.fermionZeroModes ∧
                readout.classicalCurrentConserved = true ∧
                  readout.vectorGaugeWardIdentityPreserved = true ∧
                    readout.quantumAxialCurrentConserved = false ∧
                      readout.externalPhotonLegs = 0 ∧
                        readout.residualSymmetryDerivedInCurrentComponent = false ∧
                          readout.vacuumMultiplicityDerivedInCurrentComponent = false

def PhysicalSeibergWittenAdjointCurrentAnomalyAt
    (readout : PhysicalQuantumCurrentAnomalyReadout) : Prop :=
  readout.source = .seibergWitten1994 ∧
    readout.system = .pureNTwoSUTwo ∧
      readout.mechanism = .twoAdjointWeylInstantonMeasure ∧
        readout.colors = 2 ∧
          readout.matterFlavors = 0 ∧
            readout.adjointWeylFields = 2 ∧
              readout.instantonNumber = 1 ∧
                readout.fermionZeroModes =
                    2 * readout.colors * readout.adjointWeylFields ∧
                  readout.anomalyCoefficient =
                      4 * readout.colors - 2 * readout.matterFlavors ∧
                    readout.classicalCurrentConserved = true ∧
                      readout.quantumAxialCurrentConserved = false ∧
                        readout.externalPhotonLegs = 0 ∧
                          readout.residualSymmetryDerivedInCurrentComponent = false ∧
                            readout.vacuumMultiplicityDerivedInCurrentComponent = false

theorem physical_adler_triangle_current_anomaly_is_nonvacuous :
    PhysicalAdlerAxialTriangleAnomalyAt
      physicalAdler1969AxialTriangleReadout := by
  simp [PhysicalAdlerAxialTriangleAnomalyAt,
    physicalAdler1969AxialTriangleReadout]

theorem physical_witten_adjoint_current_anomaly_is_nonvacuous :
    PhysicalWittenAdjointCurrentAnomalyAt
      physicalWitten1982AdjointCurrentReadout := by
  simp [PhysicalWittenAdjointCurrentAnomalyAt,
    physicalWitten1982AdjointCurrentReadout]

theorem physical_seiberg_witten_adjoint_current_anomaly_is_nonvacuous :
    PhysicalSeibergWittenAdjointCurrentAnomalyAt
      physicalSeibergWitten1994AdjointCurrentReadout := by
  simp [PhysicalSeibergWittenAdjointCurrentAnomalyAt,
    physicalSeibergWitten1994AdjointCurrentReadout]

def physicalAdlerWrongPhotonMultiplicity :
    PhysicalQuantumCurrentAnomalyReadout :=
  { physicalAdler1969AxialTriangleReadout with externalPhotonLegs := 1 }

def physicalAdlerLostVectorGaugeWardIdentity :
    PhysicalQuantumCurrentAnomalyReadout :=
  { physicalAdler1969AxialTriangleReadout with
    vectorGaugeWardIdentityPreserved := false }

def physicalWittenWrongAdjointZeroModes :
    PhysicalQuantumCurrentAnomalyReadout :=
  { physicalWitten1982AdjointCurrentReadout with fermionZeroModes := 4 }

def physicalSeibergWittenWrongAdjointMultiplicity :
    PhysicalQuantumCurrentAnomalyReadout :=
  { physicalSeibergWitten1994AdjointCurrentReadout with
    adjointWeylFields := 1 }

def physicalSeibergWittenPrematureVacuumCounting :
    PhysicalQuantumCurrentAnomalyReadout :=
  { physicalSeibergWitten1994AdjointCurrentReadout with
    vacuumMultiplicityDerivedInCurrentComponent := true }

theorem physical_adler_triangle_rejects_wrong_photon_and_vector_ward_data :
    ¬PhysicalAdlerAxialTriangleAnomalyAt physicalAdlerWrongPhotonMultiplicity ∧
      ¬PhysicalAdlerAxialTriangleAnomalyAt
        physicalAdlerLostVectorGaugeWardIdentity := by
  simp [PhysicalAdlerAxialTriangleAnomalyAt,
    physicalAdlerWrongPhotonMultiplicity,
    physicalAdlerLostVectorGaugeWardIdentity,
    physicalAdler1969AxialTriangleReadout]

theorem physical_adjoint_currents_reject_wrong_zero_modes_and_premature_vacua :
    ¬PhysicalWittenAdjointCurrentAnomalyAt
        physicalWittenWrongAdjointZeroModes ∧
      ¬PhysicalSeibergWittenAdjointCurrentAnomalyAt
        physicalSeibergWittenWrongAdjointMultiplicity ∧
        ¬PhysicalSeibergWittenAdjointCurrentAnomalyAt
          physicalSeibergWittenPrematureVacuumCounting := by
  simp [PhysicalWittenAdjointCurrentAnomalyAt,
    PhysicalSeibergWittenAdjointCurrentAnomalyAt,
    physicalWittenWrongAdjointZeroModes,
    physicalSeibergWittenWrongAdjointMultiplicity,
    physicalSeibergWittenPrematureVacuumCounting,
    physicalWitten1982AdjointCurrentReadout,
    physicalSeibergWitten1994AdjointCurrentReadout]

theorem
    quantum_current_anomalies_distinguish_adler_triangles_witten_gluinos_and_seiberg_witten_r_currents :
    PhysicalAdlerAxialTriangleAnomalyAt
        physicalAdler1969AxialTriangleReadout ∧
      PhysicalWittenAdjointCurrentAnomalyAt
        physicalWitten1982AdjointCurrentReadout ∧
        PhysicalSeibergWittenAdjointCurrentAnomalyAt
          physicalSeibergWitten1994AdjointCurrentReadout ∧
          physicalAdler1969AxialTriangleReadout.externalPhotonLegs = 2 ∧
            physicalWitten1982AdjointCurrentReadout.fermionZeroModes = 6 ∧
              physicalSeibergWitten1994AdjointCurrentReadout.fermionZeroModes =
                8 ∧
                ¬PhysicalAdlerAxialTriangleAnomalyAt
                  physicalAdlerWrongPhotonMultiplicity ∧
                  ¬PhysicalWittenAdjointCurrentAnomalyAt
                    physicalWittenWrongAdjointZeroModes ∧
                    ¬PhysicalSeibergWittenAdjointCurrentAnomalyAt
                      physicalSeibergWittenPrematureVacuumCounting := by
  simp [PhysicalAdlerAxialTriangleAnomalyAt,
    PhysicalWittenAdjointCurrentAnomalyAt,
    PhysicalSeibergWittenAdjointCurrentAnomalyAt,
    physicalAdlerWrongPhotonMultiplicity,
    physicalWittenWrongAdjointZeroModes,
    physicalSeibergWittenPrematureVacuumCounting,
    physicalAdler1969AxialTriangleReadout,
    physicalWitten1982AdjointCurrentReadout,
    physicalSeibergWitten1994AdjointCurrentReadout]

end Countermodels

end QuantumCurrentAnomalyContext

end PhysicsLogic.Framework
