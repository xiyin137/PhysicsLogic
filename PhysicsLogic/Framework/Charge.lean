import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.MathematicsAndNature
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Charge Assignments and Sectors

This module extracts only the charge-assignment logic independently required
by Witten's 1982 chiral zero-mode tower, Seiberg-Witten's 1994 electromagnetic
BPS sectors, Maldacena's 1997 quantized D3 five-form charge, Laughlin's 1983
fractional excitations, and the charged Maxwell lines of Generalized Global
Symmetries 2014, with Arovas-Schrieffer-Wilczek 1984 and Haldane 1983 providing
independent fractional-excitation realizations and Polchinski 1995 providing
the D-brane Ramond-Ramond realization. It does not identify carriers from
equal charges, assert that every admissible carrier has a charge, or build
uniqueness into the base relational context.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.MathematicsAndNature
open PhysicsLogic.Paradigm.ExplanationModes

universe u v w x y uDerivation

/-- The mathematical quantity "charge of this carrier". -/
structure MathematicalChargeQuantity (Carrier : Type u) where
  carrier : Carrier

/-- The corresponding physical charge property of a carrier. -/
structure PhysicalChargeQuantity (Carrier : Type u) where
  carrier : Carrier

/--
A proof-free charge-assignment model retains the selected carrier and regime,
the paper-local charge map, and both relation families used by the exact
assignment route. No field carries admissibility, functional realization,
sector occupancy, or well-definedness as a proof.
-/
structure ChargeModel
    (Carrier : Type u) (Charge : Type v) (Regime : Type w) where
  chargeAt : Carrier → Regime → Charge
  carrier : Carrier
  regime : Regime
  admissibleCarrier : Carrier → Regime → Prop
  carriesCharge : Carrier → Charge → Regime → Prop

/--
Proof-free constraint selecting one exact functional charge-assignment model.
It stores no route applicability, occupied sector, uniqueness proof, or
established assignment.
-/
structure FunctionalChargeAssignmentConstraint
    (Carrier : Type u) (Charge : Type v) (Regime : Type w) where
  model : ChargeModel Carrier Charge Regime

/--
The selected charge-model constraint together with one typed paper-local
derivation. The proposition-valued source relation stores no proof and keeps
physically different charge computations from collapsing into one map.
-/
structure FunctionalChargeAssignmentDerivationConstraint
    (Carrier : Type u) (Charge : Type v) (Regime : Type w)
    (Derivation : Type uDerivation) where
  assignmentConstraint :
    FunctionalChargeAssignmentConstraint Carrier Charge Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The situated carrier, regime, and selected charge value explained by a
functional assignment route. Its fields are selected physical data, not
assignment proofs.
-/
structure FunctionalChargeAssignmentPhenomenon
    (Carrier : Type u) (Charge : Type v) (Regime : Type w) where
  carrier : Carrier
  regime : Regime
  charge : Charge

/-- The proof-free constraint selected by one charge model. -/
def ChargeModel.selectedFunctionalChargeAssignmentConstraint
    {Carrier : Type u} {Charge : Type v} {Regime : Type w}
    (model : ChargeModel Carrier Charge Regime) :
    FunctionalChargeAssignmentConstraint Carrier Charge Regime where
  model := model

/-- The selected constraint plus one typed paper-local derivation relation. -/
def ChargeModel.selectedFunctionalChargeAssignmentDerivationConstraint
    {Carrier : Type u} {Charge : Type v} {Regime : Type w}
    (model : ChargeModel Carrier Charge Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    FunctionalChargeAssignmentDerivationConstraint
      Carrier Charge Regime Derivation where
  assignmentConstraint := model.selectedFunctionalChargeAssignmentConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free situated phenomenon selected by one charge model. -/
def ChargeModel.selectedFunctionalChargeAssignmentPhenomenon
    {Carrier : Type u} {Charge : Type v} {Regime : Type w}
    (model : ChargeModel Carrier Charge Regime) :
    FunctionalChargeAssignmentPhenomenon Carrier Charge Regime where
  carrier := model.carrier
  regime := model.regime
  charge := model.chargeAt model.carrier model.regime

/--
A paper-local theory object paired with the selected mathematical charge
model. Its relation to that model is supplied by a `ChargeInterpretation`.
-/
structure ChargeTheory
    (Theory : Type x)
    (Carrier : Type u) (Charge : Type v) (Regime : Type w) where
  theory : Theory
  model : ChargeModel Carrier Charge Regime

/--
A paper-local world object paired with the selected mathematical charge
model. Representation remains an explicit interpretation proposition.
-/
structure ChargeWorld
    (World : Type y)
    (Carrier : Type u) (Charge : Type v) (Regime : Type w) where
  world : World
  model : ChargeModel Carrier Charge Regime

/-- The seven propositions exposed by one exact functional assignment route. -/
inductive ChargeAssignmentClaim where
  | selectedChargeSemantics
  | functionalRealization
  | carrierAdmissible
  | routeApplicable
  | selectedSectorOccupancy
  | chargeWellDefined
  | establishedAssignment
deriving DecidableEq, Repr

/--
Paper-local semantics relating a functional charge model to its containing
theory and represented physical carrier.

The exact assignment route does not determine these relations or the physical
meaning of a charge claim.
-/
structure ChargeInterpretation
    (Theory : Type x) (World : Type y)
    (Carrier : Type u) (Charge : Type v) (Regime : Type w) where
  theoryUsesChargeModel :
    Theory → ChargeModel Carrier Charge Regime → Prop
  chargeModelRepresentsWorld :
    ChargeModel Carrier Charge Regime → World → Regime → Prop
  theoryCarriesCharge :
    Theory →
      ChargeModel Carrier Charge Regime →
        Charge → Regime → Prop
  physicalCarriesCharge :
    World →
      ChargeModel Carrier Charge Regime →
        Charge → Regime → Prop
  theoryAssignmentClaim :
    Theory →
      ChargeModel Carrier Charge Regime →
        ChargeAssignmentClaim → Regime → Prop
  physicalAssignmentClaim :
    World →
      ChargeModel Carrier Charge Regime →
        ChargeAssignmentClaim → Regime → Prop

/--
A technical context owns the paper-selected charge map, carrier, and regime in
which physical carriers may be assigned charges. Admissibility and charge
assignment remain relations: existence, graph realization, and uniqueness
remain propositions to be established by a paper or calculation route.
-/
structure ChargeAssignmentContext
    (Carrier : Type u) (Charge : Type v) (Regime : Type w) where
  selectedChargeAt : Carrier → Regime → Charge
  selectedCarrier : Carrier
  selectedRegime : Regime
  admissibleCarrier : Carrier → Regime → Prop
  carriesCharge : Carrier → Charge → Regime → Prop

namespace ChargeModel

variable
  {Carrier : Type u} {Charge : Type v} {Regime : Type w}
  (model : ChargeModel Carrier Charge Regime)

/-- The retained relation is exactly the graph of the retained charge map. -/
def FunctionallyRealized : Prop :=
  ∀ carrier charge regime,
    model.carriesCharge carrier charge regime ↔
      model.admissibleCarrier carrier regime ∧
        model.chargeAt carrier regime = charge

def SelectedCarrierAdmissible : Prop :=
  model.admissibleCarrier model.carrier model.regime

def SelectedChargeExists : Prop :=
  ∃ charge, model.carriesCharge model.carrier charge model.regime

def SelectedChargeUnique : Prop :=
  ∀ left right,
    model.carriesCharge model.carrier left model.regime →
      model.carriesCharge model.carrier right model.regime →
        left = right

def SelectedChargeWellDefined : Prop :=
  model.SelectedCarrierAdmissible ∧
    model.SelectedChargeExists ∧
      model.SelectedChargeUnique

def OccupiesSelectedChargeSector : Prop :=
  model.SelectedCarrierAdmissible ∧
    model.carriesCharge
      model.carrier (model.chargeAt model.carrier model.regime) model.regime

def TechnicalRouteApplicable : Prop :=
  model.FunctionallyRealized ∧ model.SelectedCarrierAdmissible

/-- The selected carrier's mathematical charge quantity. -/
def selectedMathematicalChargeQuantity :
    MathematicalChargeQuantity Carrier :=
  ⟨model.carrier⟩

/-- The selected carrier's physical charge quantity. -/
def selectedPhysicalChargeQuantity :
    PhysicalChargeQuantity Carrier :=
  ⟨model.carrier⟩

/--
The direct charge-assignment output says that the retained relation is
functional, the selected carrier actually occupies its selected sector, and
the selected charge exists uniquely. This is intentionally stronger than
merely having an applicable derivation route.
-/
def NonvacuousFunctionalChargeAssignmentAt : Prop :=
  model.FunctionallyRealized ∧
    model.OccupiesSelectedChargeSector ∧
      model.SelectedChargeWellDefined

end ChargeModel

namespace ChargeAssignmentContext

variable
  {Carrier : Type u} {Charge : Type v} {Regime : Type w}
  (context : ChargeAssignmentContext Carrier Charge Regime)

/--
Optional realization of relational charge assignment by paper-local charge
data. The base framework remains relational; this constructor applies only
when a paper independently supplies a charge function on admissible carriers.
-/
def ofFunction
    (admissible : Carrier → Regime → Prop)
    (chargeAt : Carrier → Regime → Charge)
    (selectedCarrier : Carrier) (selectedRegime : Regime) :
    ChargeAssignmentContext Carrier Charge Regime where
  selectedChargeAt := chargeAt
  selectedCarrier := selectedCarrier
  selectedRegime := selectedRegime
  admissibleCarrier := admissible
  carriesCharge carrier charge regime :=
    admissible carrier regime ∧ chargeAt carrier regime = charge

/--
The relational context is realized by paper-local charge data exactly when its
assignment relation is the graph of one charge function on admissible
carriers. This is an additional proposition, not part of the base context.
-/
def FunctionallyRealizedBy
    (chargeAt : Carrier → Regime → Charge) : Prop :=
  ∀ carrier charge regime,
    context.carriesCharge carrier charge regime ↔
      context.admissibleCarrier carrier regime ∧
        chargeAt carrier regime = charge

/--
The weaker existential statement that some paper-local charge function
realizes the relational context.
-/
def FunctionallyRealized : Prop :=
  ∃ chargeAt : Carrier → Regime → Charge,
    context.FunctionallyRealizedBy chargeAt

def ChargeExistsAt (carrier : Carrier) (regime : Regime) : Prop :=
  ∃ charge, context.carriesCharge carrier charge regime

def ChargeUniqueAt (carrier : Carrier) (regime : Regime) : Prop :=
  ∀ left right,
    context.carriesCharge carrier left regime →
      context.carriesCharge carrier right regime →
        left = right

def ChargeWellDefinedAt (carrier : Carrier) (regime : Regime) : Prop :=
  context.admissibleCarrier carrier regime ∧
    context.ChargeExistsAt carrier regime ∧
      context.ChargeUniqueAt carrier regime

/-- The complete context-induced model for one selected assignment. -/
def modelAt
    (chargeAt : Carrier → Regime → Charge)
    (carrier : Carrier) (regime : Regime) :
    ChargeModel Carrier Charge Regime :=
  {
    chargeAt := chargeAt
    carrier := carrier
    regime := regime
    admissibleCarrier := context.admissibleCarrier
    carriesCharge := context.carriesCharge
  }

/--
The unique charge model induced by the context-owned paper-local charge map,
carrier, and regime together with both retained relation families.
-/
def selectedModel : ChargeModel Carrier Charge Regime :=
  context.modelAt context.selectedChargeAt context.selectedCarrier
    context.selectedRegime

/--
Exact selected semantics is equality with the context-owned model. Functional
realization of the selected map remains a separate route premise.
-/
def SelectedChargeSemanticsAt
    (model : ChargeModel Carrier Charge Regime) : Prop :=
  model = context.selectedModel

/--
The paper-local setup needed before the selected charge model can be used in
a theory/world bridge: exact model selection and admissibility of the selected
carrier. It does not supply functional realization, occupancy, or uniqueness.
-/
def SelectedChargeAssignmentSetupAt
    (model : ChargeModel Carrier Charge Regime) : Prop :=
  context.SelectedChargeSemanticsAt model ∧
    model.SelectedCarrierAdmissible

/--
The exact functional charge-assignment route retains the paper-local charge
map whose graph realizes the relation.
-/
def FunctionalAssignmentRouteApplicableAt
    (model : ChargeModel Carrier Charge Regime) : Prop :=
  context.SelectedChargeSemanticsAt model ∧
    model.TechnicalRouteApplicable

/--
The weaker existential statement that some functional realization is
applicable to the selected carrier and regime.
-/
def FunctionalAssignmentApplicableAt
    (carrier : Carrier) (regime : Regime) : Prop :=
  context.FunctionallyRealized ∧
    context.admissibleCarrier carrier regime

/--
An admissible carrier occupies a charge sector when the charge-assignment
relation assigns that charge in the selected regime.
-/
def OccupiesChargeSectorAt
    (carrier : Carrier) (charge : Charge) (regime : Regime) : Prop :=
  context.admissibleCarrier carrier regime ∧
    context.carriesCharge carrier charge regime

/--
The established output retains exact paper-local semantics together with the
direct functional, occupied, and well-defined charge assignment. The route
can be reconstructed from these outputs, but is not part of the definition.
-/
def EstablishedFunctionalChargeAssignmentAt
    (model : ChargeModel Carrier Charge Regime) : Prop :=
  context.SelectedChargeSemanticsAt model ∧
    model.NonvacuousFunctionalChargeAssignmentAt

/--
Ordinary structural explanation treats the raw exact functional-assignment
route as the necessitating constraint for the selected charge phenomenon.
-/
def toStructuralExplanationContext
    (model : ChargeModel Carrier Charge Regime) :
    StructuralExplanationContext
      (ChargeModel Carrier Charge Regime)
      (FunctionalChargeAssignmentConstraint Carrier Charge Regime)
      (FunctionalChargeAssignmentPhenomenon Carrier Charge Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedFunctionalChargeAssignmentConstraint ∧
        scope = () ∧
          context.FunctionalAssignmentRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedFunctionalChargeAssignmentPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousFunctionalChargeAssignmentAt

/-- Ordinary structural explanation of one selected charge assignment. -/
def DirectStructuralFunctionalChargeAssignmentExplanationAt
    (model : ChargeModel Carrier Charge Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedFunctionalChargeAssignmentPhenomenon ()

/--
Source-sensitive explanation additionally requires one realized typed
paper-local derivation while retaining the same ordinary assignment route.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : ChargeModel Carrier Charge Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (ChargeModel Carrier Charge Regime)
      (FunctionalChargeAssignmentDerivationConstraint
        Carrier Charge Regime Derivation)
      (FunctionalChargeAssignmentPhenomenon Carrier Charge Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedFunctionalChargeAssignmentDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedFunctionalChargeAssignmentConstraint
                scope
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
Source-sensitive structural explanation of one selected charge assignment.
The source relation is independent of the completed assignment endpoint.
-/
def DirectSourceStructuralFunctionalChargeAssignmentExplanationAt
    (model : ChargeModel Carrier Charge Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedFunctionalChargeAssignmentPhenomenon ()

theorem established_functional_charge_assignment_iff_selected_and_nonvacuous
    (model : ChargeModel Carrier Charge Regime) :
    context.EstablishedFunctionalChargeAssignmentAt model ↔
      context.SelectedChargeSemanticsAt model ∧
        model.NonvacuousFunctionalChargeAssignmentAt :=
  Iff.rfl

/-- The proposition-valued semantics of every shared assignment claim. -/
def ClaimHoldsAt
    (model : ChargeModel Carrier Charge Regime) :
    ChargeAssignmentClaim → Prop
  | .selectedChargeSemantics =>
      context.SelectedChargeSemanticsAt model
  | .functionalRealization =>
      model.FunctionallyRealized
  | .carrierAdmissible =>
      model.SelectedCarrierAdmissible
  | .routeApplicable =>
      context.FunctionalAssignmentRouteApplicableAt model
  | .selectedSectorOccupancy =>
      model.OccupiesSelectedChargeSector
  | .chargeWellDefined =>
      model.SelectedChargeWellDefined
  | .establishedAssignment =>
      context.EstablishedFunctionalChargeAssignmentAt model

def chargeTheoryAt
    {Theory : Type x}
    (theory : Theory)
    (model : ChargeModel Carrier Charge Regime) :
    ChargeTheory Theory Carrier Charge Regime :=
  ⟨theory, model⟩

def chargeWorldAt
    {World : Type y}
    (world : World)
    (model : ChargeModel Carrier Charge Regime) :
    ChargeWorld World Carrier Charge Regime :=
  ⟨world, model⟩

/--
Functional assignment is interpreted through distinct model, theory, and
world roles. A model entails a selected charge only when its carrier is
admissible in the selected relational context and the charge equals the value
returned by the paper-local map. Paper-local interpretation predicates
determine model use, representation, theory consequence, and physical truth.
-/
def toTheoryModelContext
    (selectedContext :
      ChargeAssignmentContext Carrier Charge Regime)
    {Theory : Type x} {World : Type y}
    (interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime) :
    TheoryModelContext
      (ChargeWorld World Carrier Charge Regime)
      (ChargeTheory Theory Carrier Charge Regime)
      (ChargeModel Carrier Charge Regime)
      Charge Unit where
  modelOf := fun model theory =>
    theory.model = model ∧
      selectedContext.SelectedChargeAssignmentSetupAt model ∧
        interpretation.theoryUsesChargeModel theory.theory model
  represents := fun model world _scope =>
    world.model = model ∧
      selectedContext.SelectedChargeAssignmentSetupAt model ∧
        interpretation.chargeModelRepresentsWorld
          model world.world model.regime
  modelEntails := fun model charge _scope =>
    selectedContext.SelectedChargeSemanticsAt model ∧
      model.SelectedCarrierAdmissible ∧
        model.chargeAt model.carrier model.regime = charge
  theoryEntails := fun theory charge _scope =>
    interpretation.theoryCarriesCharge
      theory.theory theory.model charge theory.model.regime
  trueIn := fun world charge _scope =>
    interpretation.physicalCarriesCharge
      world.world world.model charge world.model.regime

/--
Interpret every shared technical charge-assignment claim without identifying
the selected charge model with its containing theory or represented carrier.
-/
def toAssignmentTheoryModelContext
    (selectedContext :
      ChargeAssignmentContext Carrier Charge Regime)
    {Theory : Type x} {World : Type y}
    (interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime) :
    TheoryModelContext
      (ChargeWorld World Carrier Charge Regime)
      (ChargeTheory Theory Carrier Charge Regime)
      (ChargeModel Carrier Charge Regime)
      ChargeAssignmentClaim Unit where
  modelOf := fun model theory =>
    theory.model = model ∧
      selectedContext.SelectedChargeAssignmentSetupAt model ∧
        interpretation.theoryUsesChargeModel theory.theory model
  represents := fun model world _scope =>
    world.model = model ∧
      selectedContext.SelectedChargeAssignmentSetupAt model ∧
        interpretation.chargeModelRepresentsWorld
          model world.world model.regime
  modelEntails := fun model claim _scope =>
    selectedContext.SelectedChargeSemanticsAt model ∧
      selectedContext.ClaimHoldsAt model claim
  theoryEntails := fun theory claim _scope =>
    interpretation.theoryAssignmentClaim
      theory.theory theory.model claim theory.model.regime
  trueIn := fun world claim _scope =>
    interpretation.physicalAssignmentClaim
      world.world world.model claim world.model.regime

/--
The selected numerical charge is grounded when equality with the paper-local
charge map transfers to the corresponding theory carrier and represented
physical carrier.
-/
def ChargeValueTheoryModelGroundingAt
    (selectedContext :
      ChargeAssignmentContext Carrier Charge Regime)
    {Theory : Type x} {World : Type y}
    (interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime)
    (theory : Theory) (world : World)
    (model : ChargeModel Carrier Charge Regime) : Prop :=
  (selectedContext.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (chargeTheoryAt theory model) ()) ∧
    (selectedContext.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
      model (chargeWorldAt world model) ())

/--
Every shared technical assignment claim is grounded when model conclusions
transfer to the paper-local theory and are sound for the represented carrier.
-/
def AssignmentClaimTheoryModelGroundingAt
    (selectedContext :
      ChargeAssignmentContext Carrier Charge Regime)
    {Theory : Type x} {World : Type y}
    (interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime)
    (theory : Theory) (world : World)
    (model : ChargeModel Carrier Charge Regime) : Prop :=
  (selectedContext.toAssignmentTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (chargeTheoryAt theory model) ()) ∧
    (selectedContext.toAssignmentTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
      model (chargeWorldAt world model) ())

/--
Complete grounding retains both the selected numerical charge and all seven
technical assignment claims.
-/
def TheoryModelGroundingAt
    (selectedContext :
      ChargeAssignmentContext Carrier Charge Regime)
    {Theory : Type x} {World : Type y}
    (interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime)
    (theory : Theory) (world : World)
    (model : ChargeModel Carrier Charge Regime) : Prop :=
  selectedContext.ChargeValueTheoryModelGroundingAt
      interpretation theory world model ∧
    selectedContext.AssignmentClaimTheoryModelGroundingAt
      interpretation theory world model

/--
The grounded result retains the exact functional assignment route, selected
sector occupancy, charge well-definedness, and both philosophy-layer transfer
bridges.
-/
def TheoryModelGroundedFunctionalChargeAssignmentAt
    {Theory : Type x} {World : Type y}
    (interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime)
    (theory : Theory) (world : World)
    (model : ChargeModel Carrier Charge Regime) : Prop :=
  context.EstablishedFunctionalChargeAssignmentAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

/--
Represent one grounded charge assignment as a mathematical quantity and a
physical quantity without identifying those roles. The adapter is anchored to
the selected model and represented world. Mathematical assignment is the
retained charge relation; physical possession is the paper-local
`physicalCarriesCharge` relation.
-/
def toQuantityRepresentationContext
    {Theory : Type x} {World : Type y}
    (interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime)
    (world : World)
    (model : ChargeModel Carrier Charge Regime) :
    QuantityRepresentationContext
      Carrier World (ChargeModel Carrier Charge Regime)
        (PhysicalChargeQuantity Carrier)
          (MathematicalChargeQuantity Carrier)
            Charge Charge Regime where
  physicallyHasValueAt :=
    fun physicalQuantity physicalState carrier physicalValue regime =>
      physicalState = world ∧
        physicalQuantity.carrier = carrier ∧
          carrier = model.carrier ∧
            regime = model.regime ∧
              interpretation.physicalCarriesCharge
                world model physicalValue regime
  mathematicalStateAdmissibleAt := fun candidate regime =>
    candidate = model ∧
      regime = model.regime ∧
        context.SelectedChargeAssignmentSetupAt candidate
  mathematicalQuantityAdmissibleAt := fun quantity regime =>
    quantity.carrier = model.carrier ∧ regime = model.regime
  representsStateAt := fun candidate physicalState carrier regime =>
    candidate = model ∧
      physicalState = world ∧
        carrier = model.carrier ∧
          regime = model.regime ∧
            interpretation.chargeModelRepresentsWorld
              model world model.regime
  representsQuantityAt :=
    fun mathematicalQuantity physicalQuantity carrier regime =>
      mathematicalQuantity.carrier = carrier ∧
        physicalQuantity.carrier = carrier ∧
          carrier = model.carrier ∧ regime = model.regime
  assignsValueAt := fun quantity candidate charge regime =>
    quantity.carrier = candidate.carrier ∧
      candidate.carriesCharge quantity.carrier charge regime
  representsValueAt :=
    fun mathematicalValue physicalValue _ _ _ =>
      mathematicalValue = physicalValue

/--
Two carriers occupy the same charge sector when one charge is assigned to
both admissible carriers in the same regime. This does not identify the
carriers themselves.
-/
def SameChargeSectorAt
    (left right : Carrier) (regime : Regime) : Prop :=
  ∃ charge,
    context.OccupiesChargeSectorAt left charge regime ∧
      context.OccupiesChargeSectorAt right charge regime

def DistinctChargeSectorsAt
    (left right : Carrier) (regime : Regime) : Prop :=
  context.admissibleCarrier left regime ∧
    context.admissibleCarrier right regime ∧
      ¬context.SameChargeSectorAt left right regime

/-- The carriers on which charge-sector equivalence is well defined. -/
def WellDefinedCarrierAt (regime : Regime) :=
  { carrier : Carrier // context.ChargeWellDefinedAt carrier regime }

/-- Shared-sector relation restricted to well-defined charged carriers. -/
def SameWellDefinedChargeSectorAt
    (regime : Regime)
    (left right : context.WellDefinedCarrierAt regime) : Prop :=
  context.SameChargeSectorAt left.1 right.1 regime

theorem ofFunction_charge_well_defined
    (admissible : Carrier → Regime → Prop)
    (chargeAt : Carrier → Regime → Charge)
    {carrier : Carrier} {regime : Regime}
    (carrierAdmissible : admissible carrier regime) :
    (ofFunction admissible chargeAt carrier regime).ChargeWellDefinedAt
      carrier regime := by
  refine
    ⟨carrierAdmissible,
      ⟨chargeAt carrier regime, carrierAdmissible, rfl⟩,
      ?_⟩
  intro left right leftCharge rightCharge
  exact leftCharge.2.symm.trans rightCharge.2

theorem ofFunction_is_functionally_realized_by
    (admissible : Carrier → Regime → Prop)
    (chargeAt : Carrier → Regime → Charge)
    (selectedCarrier : Carrier) (selectedRegime : Regime) :
    (ofFunction admissible chargeAt selectedCarrier selectedRegime)
      |>.FunctionallyRealizedBy chargeAt :=
  fun _ _ _ => Iff.rfl

theorem ofFunction_is_functionally_realized
    (admissible : Carrier → Regime → Prop)
    (chargeAt : Carrier → Regime → Charge)
    (selectedCarrier : Carrier) (selectedRegime : Regime) :
    (ofFunction admissible chargeAt selectedCarrier selectedRegime)
      |>.FunctionallyRealized := by
  exact
    ⟨chargeAt,
      ofFunction_is_functionally_realized_by admissible chargeAt
        selectedCarrier selectedRegime⟩

theorem functionally_realized_charge_is_unique
    (realization : context.FunctionallyRealized)
    (carrier : Carrier) (regime : Regime) :
    context.ChargeUniqueAt carrier regime := by
  rcases realization with ⟨chargeAt, realizes⟩
  intro left right leftCharge rightCharge
  have leftData := (realizes carrier left regime).mp leftCharge
  have rightData := (realizes carrier right regime).mp rightCharge
  exact leftData.2.symm.trans rightData.2

theorem functionally_realized_admissible_charge_is_well_defined
    (realization : context.FunctionallyRealized)
    {carrier : Carrier} {regime : Regime}
    (carrierAdmissible : context.admissibleCarrier carrier regime) :
    context.ChargeWellDefinedAt carrier regime := by
  rcases realization with ⟨chargeAt, realizes⟩
  refine
    ⟨carrierAdmissible,
      ⟨chargeAt carrier regime,
        (realizes carrier (chargeAt carrier regime) regime).mpr
          ⟨carrierAdmissible, rfl⟩⟩,
      ?_⟩
  intro left right leftCharge rightCharge
  have leftData := (realizes carrier left regime).mp leftCharge
  have rightData := (realizes carrier right regime).mp rightCharge
  exact leftData.2.symm.trans rightData.2

theorem functional_realization_and_admissibility_make_assignment_applicable
    (realization : context.FunctionallyRealized)
    {carrier : Carrier} {regime : Regime}
    (carrierAdmissible : context.admissibleCarrier carrier regime) :
    context.FunctionalAssignmentApplicableAt carrier regime :=
  ⟨realization, carrierAdmissible⟩

theorem functional_realization_by_and_admissibility_make_route_applicable
    (realization : context.FunctionallyRealizedBy context.selectedChargeAt)
    (carrierAdmissible :
      context.admissibleCarrier context.selectedCarrier
        context.selectedRegime) :
    context.FunctionalAssignmentRouteApplicableAt
      context.selectedModel :=
  ⟨rfl, realization, carrierAdmissible⟩

theorem applicable_route_establishes_functional_charge_assignment
    {model : ChargeModel Carrier Charge Regime}
    (applicable :
      context.FunctionalAssignmentRouteApplicableAt model) :
    context.EstablishedFunctionalChargeAssignmentAt model := by
  have carries :
      model.carriesCharge
        model.carrier (model.chargeAt model.carrier model.regime)
          model.regime :=
    (applicable.2.1
      model.carrier (model.chargeAt model.carrier model.regime)
        model.regime).mpr
      ⟨applicable.2.2, rfl⟩
  have unique : model.SelectedChargeUnique := by
    intro left right leftCharge rightCharge
    have leftData :=
      (applicable.2.1 model.carrier left model.regime).mp leftCharge
    have rightData :=
      (applicable.2.1 model.carrier right model.regime).mp rightCharge
    exact leftData.2.symm.trans rightData.2
  exact
    ⟨applicable.1,
      applicable.2.1,
      ⟨applicable.2.2, carries⟩,
      ⟨applicable.2.2,
        ⟨model.chargeAt model.carrier model.regime, carries⟩,
        unique⟩⟩

/--
The raw functional-realization and admissibility route structurally explains
the selected charge assignment without consuming the output-led endpoint.
-/
theorem
    applicable_route_realizes_structural_functional_charge_assignment_explanation
    {model : ChargeModel Carrier Charge Regime}
    (applicable :
      context.FunctionalAssignmentRouteApplicableAt model) :
    context.DirectStructuralFunctionalChargeAssignmentExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedFunctionalChargeAssignmentConstraint
      model.selectedFunctionalChargeAssignmentPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _scope, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_functional_charge_assignment
        candidateRoute
    exact ⟨rfl, rfl, rfl, established.2⟩

/--
A realized typed paper derivation and raw functional-assignment route explain
the selected charge without consuming the established endpoint or ordinary
explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_functional_charge_assignment_explanation
    {model : ChargeModel Carrier Charge Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.FunctionalAssignmentRouteApplicableAt model) :
    context.DirectSourceStructuralFunctionalChargeAssignmentExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedFunctionalChargeAssignmentDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedFunctionalChargeAssignmentPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_functional_charge_assignment
        candidateRoute
    exact ⟨rfl, rfl, rfl, established.2⟩

/-- Source-sensitive explanation exposes its typed paper derivation. -/
theorem
    source_structural_functional_charge_assignment_explanation_exposes_derivation
    {model : ChargeModel Carrier Charge Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralFunctionalChargeAssignmentExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary structural explanation. -/
theorem
    source_structural_functional_charge_assignment_explanation_entails_ordinary_explanation
    {model : ChargeModel Carrier Charge Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralFunctionalChargeAssignmentExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralFunctionalChargeAssignmentExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_functional_charge_assignment_explanation
        satisfies.2.2.2.2.2.2.2

/-- Structural explanation entails the selected output-led assignment. -/
theorem
    structural_functional_charge_assignment_explanation_entails_established_assignment
    {model : ChargeModel Carrier Charge Regime}
    (explanation :
      context.DirectStructuralFunctionalChargeAssignmentExplanationAt model) :
    context.EstablishedFunctionalChargeAssignmentAt model := by
  rcases explanation with ⟨_constraint, satisfies, necessitates⟩
  have obtains := necessitates model satisfies
  exact ⟨satisfies.2.2.2.1, obtains.2.2.2⟩

/-- Every established exact assignment exhibits an occupied charge sector. -/
theorem established_assignment_exhibits_nonvacuous_functional_route
    {model : ChargeModel Carrier Charge Regime}
    (established : context.EstablishedFunctionalChargeAssignmentAt model) :
    model.NonvacuousFunctionalChargeAssignmentAt := by
  exact established.2

theorem established_assignment_realizes_every_shared_claim
    {model : ChargeModel Carrier Charge Regime}
    (established :
      context.EstablishedFunctionalChargeAssignmentAt model) :
    ∀ claim,
      context.ClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedChargeSemantics => exact established.1
  | functionalRealization => exact established.2.1
  | carrierAdmissible => exact established.2.2.1.1
  | routeApplicable =>
      exact ⟨established.1, established.2.1, established.2.2.1.1⟩
  | selectedSectorOccupancy => exact established.2.2.1
  | chargeWellDefined => exact established.2.2.2
  | establishedAssignment => exact established

/--
An exact charge model with an admissible selected carrier can be connected to
a containing theory and represented physical carrier before functional
realization, occupancy, uniqueness, or an established assignment is supplied.
The charge and assignment transfers remain conditional: they say what follows
if the selected model entails the corresponding conclusion.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type x} {World : Type y}
    (interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime)
    (theory : Theory) (world : World)
    (model : ChargeModel Carrier Charge Regime)
    (setup : context.SelectedChargeAssignmentSetupAt model)
    (theoryUses :
      interpretation.theoryUsesChargeModel theory model)
    (represents :
      interpretation.chargeModelRepresentsWorld
        model world model.regime)
    (theoryChargeTransfer :
      ∀ charge,
        model.SelectedCarrierAdmissible ∧
            model.chargeAt model.carrier model.regime = charge →
          interpretation.theoryCarriesCharge theory
            model charge model.regime)
    (physicalChargeTransfer :
      ∀ charge,
        model.SelectedCarrierAdmissible ∧
            model.chargeAt model.carrier model.regime = charge →
          interpretation.physicalCarriesCharge world
            model charge model.regime)
    (theoryClaimTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryAssignmentClaim theory
            model claim model.regime)
    (physicalClaimTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalAssignmentClaim world
            model claim model.regime) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  change
    ((context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory
        model (chargeTheoryAt theory model) ()) ∧
      (context.toTheoryModelContext interpretation
        |>.ModelConclusionsAreWorldSound
          model (chargeWorldAt world model) ())) ∧
      ((context.toAssignmentTheoryModelContext interpretation
        |>.ModelConclusionsTransferToTheory
          model (chargeTheoryAt theory model) ()) ∧
        (context.toAssignmentTheoryModelContext interpretation
          |>.ModelConclusionsAreWorldSound
            model (chargeWorldAt world model) ()))
  constructor
  · constructor
    · constructor
      · exact ⟨rfl, setup, theoryUses⟩
      · intro charge modelConclusion
        exact theoryChargeTransfer charge modelConclusion.2
    · constructor
      · exact ⟨rfl, setup, represents⟩
      · intro charge modelConclusion
        exact physicalChargeTransfer charge modelConclusion.2
  · constructor
    · constructor
      · exact ⟨rfl, setup, theoryUses⟩
      · intro claim modelConclusion
        exact theoryClaimTransfer claim modelConclusion.2
    · constructor
      · exact ⟨rfl, setup, represents⟩
      · intro claim modelConclusion
        exact physicalClaimTransfer claim modelConclusion.2

theorem established_assignment_and_grounding_establish_theory_model_grounded_assignment
    {Theory : Type x} {World : Type y}
    (interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime)
    {theory : Theory} {world : World}
    {model : ChargeModel Carrier Charge Regime}
    (established :
      context.EstablishedFunctionalChargeAssignmentAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedFunctionalChargeAssignmentAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem established_assignment_exposes_complete_route
    {model : ChargeModel Carrier Charge Regime}
    (established :
      context.EstablishedFunctionalChargeAssignmentAt model) :
    context.FunctionalAssignmentRouteApplicableAt model :=
  ⟨established.1, established.2.1, established.2.2.1.1⟩

theorem established_assignment_exposes_realizing_map
    {model : ChargeModel Carrier Charge Regime}
    (established :
      context.EstablishedFunctionalChargeAssignmentAt model) :
    context.FunctionallyRealizedBy model.chargeAt := by
  rcases established with
    ⟨selected, realization, _occupies, _wellDefined⟩
  have admissibleRelation :
      model.admissibleCarrier = context.admissibleCarrier := by
    simpa [modelAt] using
      congrArg (fun selectedModel => selectedModel.admissibleCarrier) selected
  have chargeRelation : model.carriesCharge = context.carriesCharge := by
    simpa [modelAt] using
      congrArg (fun selectedModel => selectedModel.carriesCharge) selected
  unfold FunctionallyRealizedBy
  rw [← admissibleRelation, ← chargeRelation]
  exact realization

theorem established_assignment_occupies_selected_charge_sector
    {model : ChargeModel Carrier Charge Regime}
    (established :
      context.EstablishedFunctionalChargeAssignmentAt model) :
    context.OccupiesChargeSectorAt
      model.carrier (model.chargeAt model.carrier model.regime)
        model.regime := by
  rcases established with
    ⟨selected, _realization, occupies, _wellDefined⟩
  have admissibleRelation :
      model.admissibleCarrier = context.admissibleCarrier := by
    simpa [modelAt] using
      congrArg (fun selectedModel => selectedModel.admissibleCarrier) selected
  have chargeRelation : model.carriesCharge = context.carriesCharge := by
    simpa [modelAt] using
      congrArg (fun selectedModel => selectedModel.carriesCharge) selected
  unfold OccupiesChargeSectorAt
  rw [← admissibleRelation, ← chargeRelation]
  exact occupies

theorem established_assignment_exposes_well_defined_charge
    {model : ChargeModel Carrier Charge Regime}
    (established :
      context.EstablishedFunctionalChargeAssignmentAt model) :
    context.ChargeWellDefinedAt model.carrier model.regime := by
  rcases established with
    ⟨selected, _realization, _occupies, wellDefined⟩
  have admissibleRelation :
      model.admissibleCarrier = context.admissibleCarrier := by
    simpa [modelAt] using
      congrArg (fun selectedModel => selectedModel.admissibleCarrier) selected
  have chargeRelation : model.carriesCharge = context.carriesCharge := by
    simpa [modelAt] using
      congrArg (fun selectedModel => selectedModel.carriesCharge) selected
  unfold ChargeWellDefinedAt ChargeExistsAt ChargeUniqueAt
  rw [← admissibleRelation, ← chargeRelation]
  exact wellDefined

theorem grounded_assignment_exposes_complete_technical_route
    {Theory : Type x} {World : Type y}
    {interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime}
    {theory : Theory} {world : World}
    {model : ChargeModel Carrier Charge Regime}
    (grounded :
      context.TheoryModelGroundedFunctionalChargeAssignmentAt
        interpretation theory world model) :
    context.FunctionalAssignmentRouteApplicableAt model :=
  context.established_assignment_exposes_complete_route grounded.1

theorem grounded_assignment_exposes_theory_and_world_bridges
    {Theory : Type x} {World : Type y}
    {interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime}
    {theory : Theory} {world : World}
    {model : ChargeModel Carrier Charge Regime}
    (grounded :
      context.TheoryModelGroundedFunctionalChargeAssignmentAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_assigned_charge_holds_in_theory_and_world
    {Theory : Type x} {World : Type y}
    {interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime}
    {theory : Theory} {world : World}
    {model : ChargeModel Carrier Charge Regime}
    (grounded :
      context.TheoryModelGroundedFunctionalChargeAssignmentAt
        interpretation theory world model) :
    (context.toTheoryModelContext interpretation).theoryEntails
        (chargeTheoryAt theory model)
        (model.chargeAt model.carrier model.regime) () ∧
      (context.toTheoryModelContext interpretation).trueIn
        (chargeWorldAt world model)
        (model.chargeAt model.carrier model.regime) () := by
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model (model.chargeAt model.carrier model.regime) () :=
    ⟨grounded.1.1, grounded.1.2.2.1.1, rfl⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (chargeTheoryAt theory model)
        (model.chargeAt model.carrier model.regime) ()
        modelConclusion grounded.2.1.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (chargeWorldAt world model)
        (model.chargeAt model.carrier model.regime) ()
        modelConclusion grounded.2.1.2⟩

/--
A grounded functional assignment supplies a concrete mathematical charge
assignment, its represented physical carrier and quantity, and the identity
representation of the paper-local charge value. Physical possession of that
value remains outside this proposition.
-/
theorem grounded_assignment_realizes_assigned_charge_representation
    {Theory : Type x} {World : Type y}
    {interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime}
    {theory : Theory} {world : World}
    {model : ChargeModel Carrier Charge Regime}
    (grounded :
      context.TheoryModelGroundedFunctionalChargeAssignmentAt
        interpretation theory world model) :
    (context.toQuantityRepresentationContext interpretation world model)
      |>.AssignedRepresentedValueAt
        model world model.selectedMathematicalChargeQuantity
          model.selectedPhysicalChargeQuantity
            (model.chargeAt model.carrier model.regime)
              (model.chargeAt model.carrier model.regime)
                model.carrier model.regime := by
  refine ⟨?_, ?_, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact
        ⟨rfl, rfl,
          ⟨grounded.1.1, grounded.1.2.2.1.1⟩⟩
    · exact ⟨rfl, rfl⟩
    · exact
        ⟨rfl, rfl, rfl, rfl,
          grounded.2.1.2.1.2.2⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, grounded.1.2.2.1.2⟩

/--
World grounding turns the selected functional charge assignment into a
nonvacuous faithful mathematical representation of the corresponding
physical charge quantity.
-/
theorem grounded_assignment_realizes_faithful_charge_representation
    {Theory : Type x} {World : Type y}
    {interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime}
    {theory : Theory} {world : World}
    {model : ChargeModel Carrier Charge Regime}
    (grounded :
      context.TheoryModelGroundedFunctionalChargeAssignmentAt
        interpretation theory world model) :
    (context.toQuantityRepresentationContext interpretation world model)
      |>.FaithfullyRepresentsAt
        model.selectedMathematicalChargeQuantity
          model.selectedPhysicalChargeQuantity
            model.carrier model.regime := by
  let representation :=
    context.toQuantityRepresentationContext interpretation world model
  have assigned :=
    context.grounded_assignment_realizes_assigned_charge_representation
      grounded
  refine ⟨⟨model, world, _, _, assigned⟩, ?_⟩
  rintro candidate physicalState mathematicalValue physicalValue
    ⟨setup, assignment, valueRepresentation⟩
  rcases setup.1 with ⟨candidateEq, _regimeEq, _selectedSetup⟩
  rcases setup.2.2.1 with
    ⟨_sameCandidate, physicalStateEq, _sameCarrier, _sameRegime,
      _representsWorld⟩
  subst candidate
  subst physicalState
  have assignedCharge :
      model.carriesCharge
        model.carrier mathematicalValue model.regime := by
    simpa [ChargeModel.selectedMathematicalChargeQuantity] using
      assignment.2
  have selectedValue :
      model.chargeAt model.carrier model.regime = mathematicalValue :=
    (grounded.1.2.1
      model.carrier mathematicalValue model.regime).mp assignedCharge |>.2
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model mathematicalValue () :=
    ⟨grounded.1.1, grounded.1.2.2.1.1, selectedValue⟩
  have physicalCharge :
      interpretation.physicalCarriesCharge
        world model mathematicalValue model.regime :=
    grounded.2.1.2.2 mathematicalValue modelConclusion
  subst physicalValue
  exact ⟨rfl, rfl, rfl, rfl, physicalCharge⟩

/--
The faithful bridge discharges the final step from a mathematical charge
assignment to an established physical charge value.
-/
theorem grounded_assignment_establishes_represented_physical_charge_value
    {Theory : Type x} {World : Type y}
    {interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime}
    {theory : Theory} {world : World}
    {model : ChargeModel Carrier Charge Regime}
    (grounded :
      context.TheoryModelGroundedFunctionalChargeAssignmentAt
        interpretation theory world model) :
    (context.toQuantityRepresentationContext interpretation world model)
      |>.EstablishedRepresentedValueAt
        model world model.selectedMathematicalChargeQuantity
          model.selectedPhysicalChargeQuantity
            (model.chargeAt model.carrier model.regime)
              (model.chargeAt model.carrier model.regime)
                model.carrier model.regime := by
  have assigned :=
    context.grounded_assignment_realizes_assigned_charge_representation
      grounded
  have faithful :=
    context.grounded_assignment_realizes_faithful_charge_representation
      grounded
  exact
    faithful_assignment_establishes_physical_quantity_value
      (context.toQuantityRepresentationContext interpretation world model)
      model world model.selectedMathematicalChargeQuantity
        model.selectedPhysicalChargeQuantity
          (model.chargeAt model.carrier model.regime)
            (model.chargeAt model.carrier model.regime)
              model.carrier model.regime assigned.1 assigned.2.1
                assigned.2.2 faithful

theorem grounded_assignment_transfers_every_shared_claim
    {Theory : Type x} {World : Type y}
    {interpretation :
      ChargeInterpretation Theory World Carrier Charge Regime}
    {theory : Theory} {world : World}
    {model : ChargeModel Carrier Charge Regime}
    (grounded :
      context.TheoryModelGroundedFunctionalChargeAssignmentAt
        interpretation theory world model) :
    ∀ claim,
      (context.toAssignmentTheoryModelContext interpretation).theoryEntails
          (chargeTheoryAt theory model) claim () ∧
        (context.toAssignmentTheoryModelContext interpretation).trueIn
          (chargeWorldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toAssignmentTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_assignment_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toAssignmentTheoryModelContext interpretation)
        model (chargeTheoryAt theory model)
        claim () modelConclusion grounded.2.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toAssignmentTheoryModelContext interpretation)
        model (chargeWorldAt world model)
        claim () modelConclusion grounded.2.2.2⟩

theorem applicable_functional_assignment_establishes_well_defined_charge
    {carrier : Carrier} {regime : Regime}
    (applicable :
      context.FunctionalAssignmentApplicableAt carrier regime) :
    context.ChargeWellDefinedAt carrier regime :=
  context.functionally_realized_admissible_charge_is_well_defined
    applicable.1 applicable.2

theorem applicable_functional_assignment_establishes_unique_sector_occupancy
    {carrier : Carrier} {regime : Regime}
    (applicable :
      context.FunctionalAssignmentApplicableAt carrier regime) :
    ∃ charge,
      context.OccupiesChargeSectorAt carrier charge regime ∧
        ∀ otherCharge,
          context.OccupiesChargeSectorAt carrier otherCharge regime →
            otherCharge = charge := by
  have wellDefined :=
    context.applicable_functional_assignment_establishes_well_defined_charge
      applicable
  rcases wellDefined.2.1 with ⟨charge, carries⟩
  refine ⟨charge, ⟨wellDefined.1, carries⟩, ?_⟩
  intro otherCharge otherOccupies
  exact wellDefined.2.2 otherCharge charge otherOccupies.2 carries

theorem ofFunction_occupies_assigned_sector
    (admissible : Carrier → Regime → Prop)
    (chargeAt : Carrier → Regime → Charge)
    {carrier : Carrier} {regime : Regime}
    (carrierAdmissible : admissible carrier regime) :
    (ofFunction admissible chargeAt carrier regime).OccupiesChargeSectorAt
      carrier (chargeAt carrier regime) regime :=
  ⟨carrierAdmissible, carrierAdmissible, rfl⟩

theorem ofFunction_same_sector_iff
    (admissible : Carrier → Regime → Prop)
    (chargeAt : Carrier → Regime → Charge)
    {left right : Carrier} {regime : Regime} :
    (ofFunction admissible chargeAt left regime).SameChargeSectorAt
        left right regime ↔
      admissible left regime ∧
        admissible right regime ∧
          chargeAt left regime = chargeAt right regime := by
  constructor
  · rintro
      ⟨charge, ⟨leftAdmissible, _, leftCharge⟩,
        ⟨rightAdmissible, _, rightCharge⟩⟩
    exact
      ⟨leftAdmissible, rightAdmissible,
        leftCharge.trans rightCharge.symm⟩
  · rintro ⟨leftAdmissible, rightAdmissible, chargesAgree⟩
    exact
      ⟨chargeAt left regime,
        ⟨leftAdmissible, leftAdmissible, rfl⟩,
        ⟨rightAdmissible, rightAdmissible, chargesAgree.symm⟩⟩

theorem ofFunction_distinct_sectors_iff
    (admissible : Carrier → Regime → Prop)
    (chargeAt : Carrier → Regime → Charge)
    {left right : Carrier} {regime : Regime}
    (leftAdmissible : admissible left regime)
    (rightAdmissible : admissible right regime) :
    (ofFunction admissible chargeAt left regime).DistinctChargeSectorsAt
        left right regime ↔
      chargeAt left regime ≠ chargeAt right regime := by
  rw [DistinctChargeSectorsAt, ofFunction_same_sector_iff]
  simp [ofFunction, leftAdmissible, rightAdmissible]

theorem well_defined_charge_exists
    {carrier : Carrier} {regime : Regime}
    (wellDefined : context.ChargeWellDefinedAt carrier regime) :
    context.ChargeExistsAt carrier regime :=
  wellDefined.2.1

theorem well_defined_charge_is_unique
    {carrier : Carrier} {regime : Regime}
    (wellDefined : context.ChargeWellDefinedAt carrier regime) :
    context.ChargeUniqueAt carrier regime :=
  wellDefined.2.2

theorem well_defined_carrier_occupies_a_charge_sector
    {carrier : Carrier} {regime : Regime}
    (wellDefined : context.ChargeWellDefinedAt carrier regime) :
    ∃ charge, context.OccupiesChargeSectorAt carrier charge regime := by
  rcases wellDefined.2.1 with ⟨charge, carries⟩
  exact ⟨charge, wellDefined.1, carries⟩

theorem same_charge_sector_has_admissible_carriers
    {left right : Carrier} {regime : Regime}
    (sameSector : context.SameChargeSectorAt left right regime) :
    context.admissibleCarrier left regime ∧
      context.admissibleCarrier right regime := by
  rcases sameSector with
    ⟨_, ⟨leftAdmissible, _⟩, ⟨rightAdmissible, _⟩⟩
  exact ⟨leftAdmissible, rightAdmissible⟩

theorem same_charge_sector_is_symmetric
    {left right : Carrier} {regime : Regime}
    (sameSector : context.SameChargeSectorAt left right regime) :
    context.SameChargeSectorAt right left regime := by
  rcases sameSector with ⟨charge, leftCharge, rightCharge⟩
  exact ⟨charge, rightCharge, leftCharge⟩

theorem same_charge_sector_is_transitive_when_middle_charge_is_unique
    {left middle right : Carrier} {regime : Regime}
    (leftMiddle : context.SameChargeSectorAt left middle regime)
    (middleRight : context.SameChargeSectorAt middle right regime)
    (middleUnique : context.ChargeUniqueAt middle regime) :
    context.SameChargeSectorAt left right regime := by
  rcases leftMiddle with
    ⟨leftCharge, leftSector, middleSectorLeft⟩
  rcases middleRight with
    ⟨rightCharge, middleSectorRight, rightSector⟩
  have chargesAgree : leftCharge = rightCharge :=
    middleUnique leftCharge rightCharge
      middleSectorLeft.2 middleSectorRight.2
  exact
    ⟨leftCharge, leftSector,
      ⟨rightSector.1, chargesAgree ▸ rightSector.2⟩⟩

/--
For carriers with uniquely assigned occupied charges, sharing a charge sector
is exactly equality of those charges. This uses only the relational interface.
-/
theorem same_charge_sector_iff_equal_unique_occupied_charges
    {left right : Carrier} {leftCharge rightCharge : Charge}
    {regime : Regime}
    (leftOccupies :
      context.OccupiesChargeSectorAt left leftCharge regime)
    (rightOccupies :
      context.OccupiesChargeSectorAt right rightCharge regime)
    (leftUnique : context.ChargeUniqueAt left regime)
    (rightUnique : context.ChargeUniqueAt right regime) :
    context.SameChargeSectorAt left right regime ↔
      leftCharge = rightCharge := by
  constructor
  · rintro
      ⟨sharedCharge, ⟨_, leftShared⟩, ⟨_, rightShared⟩⟩
    have sharedEqualsLeft :=
      leftUnique sharedCharge leftCharge leftShared leftOccupies.2
    have sharedEqualsRight :=
      rightUnique sharedCharge rightCharge rightShared rightOccupies.2
    exact sharedEqualsLeft.symm.trans sharedEqualsRight
  · intro chargesAgree
    exact
      ⟨leftCharge, leftOccupies,
        ⟨rightOccupies.1, chargesAgree ▸ rightOccupies.2⟩⟩

/--
Under the same uniqueness conditions, physical sector distinction is exactly
inequality of the occupied charges.
-/
theorem distinct_charge_sectors_iff_unequal_unique_occupied_charges
    {left right : Carrier} {leftCharge rightCharge : Charge}
    {regime : Regime}
    (leftOccupies :
      context.OccupiesChargeSectorAt left leftCharge regime)
    (rightOccupies :
      context.OccupiesChargeSectorAt right rightCharge regime)
    (leftUnique : context.ChargeUniqueAt left regime)
    (rightUnique : context.ChargeUniqueAt right regime) :
    context.DistinctChargeSectorsAt left right regime ↔
      leftCharge ≠ rightCharge := by
  rw [DistinctChargeSectorsAt,
    context.same_charge_sector_iff_equal_unique_occupied_charges
      leftOccupies rightOccupies leftUnique rightUnique]
  simp [leftOccupies.1, rightOccupies.1]

/--
Once existence, admissibility, and uniqueness are established for every
carrier under consideration, common charge-sector membership has the expected
equivalence-relation behavior.
-/
theorem same_well_defined_charge_sector_is_equivalence
    (regime : Regime) :
    Equivalence (context.SameWellDefinedChargeSectorAt regime) := by
  constructor
  · intro carrier
    rcases
        context.well_defined_carrier_occupies_a_charge_sector
          carrier.property with
      ⟨charge, sector⟩
    exact ⟨charge, sector, sector⟩
  · intro left right sameSector
    exact context.same_charge_sector_is_symmetric sameSector
  · intro left middle right leftMiddle middleRight
    exact
      context.same_charge_sector_is_transitive_when_middle_charge_is_unique
        leftMiddle middleRight middle.property.2.2

theorem unequal_unique_charges_give_distinct_sectors
    {left right : Carrier} {leftCharge rightCharge : Charge}
    {regime : Regime}
    (leftOccupies :
      context.OccupiesChargeSectorAt left leftCharge regime)
    (rightOccupies :
      context.OccupiesChargeSectorAt right rightCharge regime)
    (leftUnique : context.ChargeUniqueAt left regime)
    (rightUnique : context.ChargeUniqueAt right regime)
    (chargesDiffer : leftCharge ≠ rightCharge) :
    context.DistinctChargeSectorsAt left right regime := by
  exact
    (context.distinct_charge_sectors_iff_unequal_unique_occupied_charges
      leftOccupies rightOccupies leftUnique rightUnique).2 chargesDiffer

namespace Countermodels

theorem admissibility_does_not_supply_charge :
    ∃ context : ChargeAssignmentContext Unit Unit Unit,
      context.admissibleCarrier () () ∧
        ¬context.ChargeExistsAt () () := by
  let context : ChargeAssignmentContext Unit Unit Unit :=
    { selectedChargeAt := fun _ _ => ()
      selectedCarrier := ()
      selectedRegime := ()
      admissibleCarrier := fun _ _ => True
      carriesCharge := fun _ _ _ => False }
  refine ⟨context, trivial, ?_⟩
  intro chargeExists
  rcases chargeExists with ⟨charge, carries⟩
  exact carries

theorem charge_existence_does_not_imply_uniqueness :
    ∃ context : ChargeAssignmentContext Unit Bool Unit,
      context.ChargeExistsAt () () ∧
        ¬context.ChargeUniqueAt () () := by
  let context : ChargeAssignmentContext Unit Bool Unit :=
    { selectedChargeAt := fun _ _ => false
      selectedCarrier := ()
      selectedRegime := ()
      admissibleCarrier := fun _ _ => True
      carriesCharge := fun _ _ _ => True }
  refine ⟨context, ⟨false, trivial⟩, ?_⟩
  intro uniqueCharge
  have falseEqualsTrue : false = true :=
    uniqueCharge false true trivial trivial
  exact Bool.noConfusion falseEqualsTrue

theorem relational_charge_assignment_need_not_be_functional :
    ∃ context : ChargeAssignmentContext Unit Bool Unit,
      context.ChargeExistsAt () () ∧
        ¬context.FunctionallyRealized := by
  let context : ChargeAssignmentContext Unit Bool Unit :=
    { selectedChargeAt := fun _ _ => false
      selectedCarrier := ()
      selectedRegime := ()
      admissibleCarrier := fun _ _ => True
      carriesCharge := fun _ _ _ => True }
  refine ⟨context, ⟨false, trivial⟩, ?_⟩
  intro realization
  have unique :=
    context.functionally_realized_charge_is_unique realization () ()
  exact Bool.noConfusion (unique false true trivial trivial)

theorem applicable_functional_assignment_does_not_fix_arbitrary_requested_charge :
    let context :=
      ChargeAssignmentContext.ofFunction
        (fun (_ : Unit) (_ : Unit) => True)
        (fun _ _ => false)
        () ()
    context.FunctionalAssignmentApplicableAt () () ∧
      ¬context.OccupiesChargeSectorAt () true () := by
  dsimp
  constructor
  · exact
      ⟨ChargeAssignmentContext.ofFunction_is_functionally_realized
          (fun (_ : Unit) (_ : Unit) => True)
          (fun _ _ => false) () (),
        trivial⟩
  · intro occupies
    exact Bool.noConfusion occupies.2.2

def singleFalseChargeContext :
    ChargeAssignmentContext Unit Bool Unit :=
  ChargeAssignmentContext.ofFunction
    (fun _ _ => True)
    (fun _ _ => false)
    () ()

def relationalChargeInterpretation
    {Carrier : Type u} {Charge : Type v} {Regime : Type w}
    (context : ChargeAssignmentContext Carrier Charge Regime) :
    ChargeInterpretation Unit Carrier Carrier Charge Regime where
  theoryUsesChargeModel := fun _ _ => True
  chargeModelRepresentsWorld := fun model world regime =>
    world = model.carrier ∧
      context.admissibleCarrier world regime
  theoryCarriesCharge := fun _ model charge regime =>
    context.carriesCharge model.carrier charge regime
  physicalCarriesCharge := fun world model charge regime =>
    world = model.carrier ∧
      context.carriesCharge world charge regime
  theoryAssignmentClaim := fun _ model claim _regime =>
    context.ClaimHoldsAt model claim
  physicalAssignmentClaim := fun world model claim regime =>
    world = model.carrier ∧
      context.admissibleCarrier world regime ∧
        context.ClaimHoldsAt model claim

def rejectedChargeInterpretation
    {Carrier : Type u} {Charge : Type v} {Regime : Type w} :
    ChargeInterpretation Unit Carrier Carrier Charge Regime where
  theoryUsesChargeModel := fun _ _ => True
  chargeModelRepresentsWorld := fun model world _ =>
    world = model.carrier
  theoryCarriesCharge := fun _ _ _ _ => False
  physicalCarriesCharge := fun _ _ _ _ => True
  theoryAssignmentClaim := fun _ _ _ _ => False
  physicalAssignmentClaim := fun _ _ _ _ => True

/--
The mathematical model and selected carrier are represented, but no physical
charge value is possessed. This isolates the physical-value bridge from the
technical functional assignment.
-/
def absentPhysicalChargeInterpretation :
    ChargeInterpretation Unit Unit Unit Bool Unit where
  theoryUsesChargeModel := fun _ _ => True
  chargeModelRepresentsWorld := fun _ _ _ => True
  theoryCarriesCharge := fun _ _ _ _ => True
  physicalCarriesCharge := fun _ _ _ _ => False
  theoryAssignmentClaim := fun _ _ _ _ => True
  physicalAssignmentClaim := fun _ _ _ _ => True

def declaredChargeInterpretation :
    ChargeInterpretation Unit Unit Bool Bool Unit where
  theoryUsesChargeModel := fun _ _ => True
  chargeModelRepresentsWorld := fun _ _ _ => True
  theoryCarriesCharge := fun _ _ _ _ => True
  physicalCarriesCharge := fun _ _ _ _ => True
  theoryAssignmentClaim := fun _ _ _ _ => True
  physicalAssignmentClaim := fun _ _ _ _ => True

def singleFalseChargeModel : ChargeModel Unit Bool Unit :=
  singleFalseChargeContext.selectedModel

def singleWrongChargeModel : ChargeModel Unit Bool Unit :=
  singleFalseChargeContext.modelAt (fun _ _ => true) () ()

theorem single_false_charge_route_is_applicable :
    singleFalseChargeContext.FunctionalAssignmentRouteApplicableAt
      singleFalseChargeModel :=
  ⟨rfl,
    ofFunction_is_functionally_realized_by
      (fun (_ : Unit) (_ : Unit) => True)
      (fun _ _ => false) () (),
    trivial⟩

theorem
    single_false_charge_route_realizes_structural_functional_charge_assignment_explanation :
    singleFalseChargeContext
      |>.DirectStructuralFunctionalChargeAssignmentExplanationAt
        singleFalseChargeModel :=
  singleFalseChargeContext
    |>.applicable_route_realizes_structural_functional_charge_assignment_explanation
      single_false_charge_route_is_applicable

/--
The completed assignment and ordinary explanation do not manufacture paper
provenance when the selected source relation is false.
-/
theorem
    completed_functional_assignment_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    singleFalseChargeContext.FunctionalAssignmentRouteApplicableAt
        singleFalseChargeModel ∧
      singleFalseChargeContext.EstablishedFunctionalChargeAssignmentAt
          singleFalseChargeModel ∧
        (singleFalseChargeContext
          |>.DirectStructuralFunctionalChargeAssignmentExplanationAt
            singleFalseChargeModel) ∧
          ¬(singleFalseChargeContext
            |>.DirectSourceStructuralFunctionalChargeAssignmentExplanationAt
              singleFalseChargeModel () (fun _derivation : Unit => False)) := by
  have established :=
    singleFalseChargeContext
      |>.applicable_route_establishes_functional_charge_assignment
        single_false_charge_route_is_applicable
  refine
    ⟨single_false_charge_route_is_applicable, established,
      single_false_charge_route_realizes_structural_functional_charge_assignment_explanation,
      ?_⟩
  intro sourced
  exact
    singleFalseChargeContext
      |>.source_structural_functional_charge_assignment_explanation_exposes_derivation
        sourced

theorem wrong_charge_map_is_rejected_by_exact_selection :
    (¬singleFalseChargeContext.SelectedChargeSemanticsAt
        singleWrongChargeModel) ∧
      (¬(singleFalseChargeContext.toTheoryModelContext
        (relationalChargeInterpretation singleFalseChargeContext)
          |>.modelEntails singleWrongChargeModel true ())) ∧
      ¬singleFalseChargeContext.TheoryModelGroundingAt
        (relationalChargeInterpretation singleFalseChargeContext)
        () () singleWrongChargeModel := by
  have notSelected :
      ¬singleFalseChargeContext.SelectedChargeSemanticsAt
        singleWrongChargeModel := by
    intro selected
    have changed :=
      congrArg (fun model => model.chargeAt () ()) selected
    simp [singleWrongChargeModel, singleFalseChargeContext, selectedModel,
      modelAt, ChargeAssignmentContext.ofFunction] at changed
  refine ⟨notSelected, ?_, ?_⟩
  · intro modelConclusion
    exact notSelected modelConclusion.1
  · intro grounding
    exact notSelected grounding.1.1.1.2.1.1

theorem completed_functional_assignment_does_not_supply_theory_model_grounding :
    singleFalseChargeContext.EstablishedFunctionalChargeAssignmentAt
        singleFalseChargeModel ∧
      ¬singleFalseChargeContext.TheoryModelGroundingAt
        rejectedChargeInterpretation
        () () singleFalseChargeModel := by
  have applicable :
      singleFalseChargeContext.FunctionalAssignmentRouteApplicableAt
        singleFalseChargeModel :=
    ⟨rfl,
      ofFunction_is_functionally_realized_by
          (fun (_ : Unit) (_ : Unit) => True)
          (fun _ _ => false) () (),
      trivial⟩
  refine
    ⟨singleFalseChargeContext
      |>.applicable_route_establishes_functional_charge_assignment
        applicable,
      ?_⟩
  intro grounding
  exact grounding.1.1.2 false ⟨rfl, trivial, rfl⟩

theorem mathematical_charge_assignment_without_physical_charge_value_is_not_faithful :
    singleFalseChargeContext.EstablishedFunctionalChargeAssignmentAt
        singleFalseChargeModel ∧
      ((singleFalseChargeContext.toQuantityRepresentationContext
          absentPhysicalChargeInterpretation () singleFalseChargeModel)
        |>.AssignedRepresentedValueAt
          singleFalseChargeModel ()
            singleFalseChargeModel.selectedMathematicalChargeQuantity
              singleFalseChargeModel.selectedPhysicalChargeQuantity
                false false () ()) ∧
        ¬((singleFalseChargeContext.toQuantityRepresentationContext
            absentPhysicalChargeInterpretation () singleFalseChargeModel)
          |>.FaithfullyRepresentsAt
            singleFalseChargeModel.selectedMathematicalChargeQuantity
              singleFalseChargeModel.selectedPhysicalChargeQuantity
                () ()) := by
  let representation :=
    singleFalseChargeContext.toQuantityRepresentationContext
      absentPhysicalChargeInterpretation () singleFalseChargeModel
  have established :=
    completed_functional_assignment_does_not_supply_theory_model_grounding.1
  have assigned :
      representation.AssignedRepresentedValueAt
        singleFalseChargeModel ()
          singleFalseChargeModel.selectedMathematicalChargeQuantity
            singleFalseChargeModel.selectedPhysicalChargeQuantity
              false false () () := by
    refine ⟨?_, ?_, rfl⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · exact
          ⟨rfl, rfl,
            ⟨established.1, established.2.2.1.1⟩⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, trivial⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, established.2.2.1.2⟩
  refine ⟨established, assigned, ?_⟩
  intro faithful
  have physical :=
    faithful.2 singleFalseChargeModel () false false assigned
  exact physical.2.2.2.2

theorem existential_assignment_does_not_validate_a_wrong_charge_map :
    singleFalseChargeContext.FunctionalAssignmentApplicableAt () () ∧
      ¬singleFalseChargeContext.FunctionalAssignmentRouteApplicableAt
        singleWrongChargeModel ∧
      ¬singleFalseChargeContext.EstablishedFunctionalChargeAssignmentAt
        singleWrongChargeModel := by
  have applicable :
      singleFalseChargeContext.FunctionalAssignmentApplicableAt () () :=
    ⟨ofFunction_is_functionally_realized
        (fun (_ : Unit) (_ : Unit) => True)
        (fun _ _ => false) () (),
      trivial⟩
  have wrongMap :
      ¬singleFalseChargeContext.FunctionalAssignmentRouteApplicableAt
        singleWrongChargeModel := by
    intro route
    exact wrong_charge_map_is_rejected_by_exact_selection.1 route.1
  exact
    ⟨applicable, wrongMap,
      fun established =>
        wrongMap
          (singleFalseChargeContext
            |>.established_assignment_exposes_complete_route established)⟩

def locallyWellDefinedButNotGloballyFunctional :
    ChargeAssignmentContext Bool Bool Unit where
  selectedChargeAt := fun _ _ => false
  selectedCarrier := true
  selectedRegime := ()
  admissibleCarrier := fun _ _ => True
  carriesCharge carrier charge _ :=
    if carrier then True else charge = false

theorem one_well_defined_charge_does_not_establish_global_functional_realization :
    locallyWellDefinedButNotGloballyFunctional.ChargeWellDefinedAt
        false () ∧
      ¬locallyWellDefinedButNotGloballyFunctional.FunctionallyRealized := by
  constructor
  · refine ⟨trivial, ⟨false, by simp [
      locallyWellDefinedButNotGloballyFunctional]⟩, ?_⟩
    intro left right leftCharge rightCharge
    simp [locallyWellDefinedButNotGloballyFunctional] at leftCharge rightCharge
    exact leftCharge.trans rightCharge.symm
  · intro realization
    have uniqueAtTrue :=
      locallyWellDefinedButNotGloballyFunctional.functionally_realized_charge_is_unique
        realization true ()
    exact Bool.noConfusion
      (uniqueAtTrue false true
        (by simp [locallyWellDefinedButNotGloballyFunctional])
        (by simp [locallyWellDefinedButNotGloballyFunctional]))

theorem assigned_charge_without_admissibility_does_not_occupy_sector :
    ∃ context : ChargeAssignmentContext Unit Unit Unit,
      context.carriesCharge () () () ∧
        ¬context.OccupiesChargeSectorAt () () () := by
  let context : ChargeAssignmentContext Unit Unit Unit :=
    { selectedChargeAt := fun _ _ => ()
      selectedCarrier := ()
      selectedRegime := ()
      admissibleCarrier := fun _ _ => False
      carriesCharge := fun _ _ _ => True }
  refine ⟨context, trivial, ?_⟩
  intro sector
  exact sector.1

def inadmissibleAssignedChargeContext :
    ChargeAssignmentContext Unit Unit Unit where
  selectedChargeAt := fun _ _ => ()
  selectedCarrier := ()
  selectedRegime := ()
  admissibleCarrier := fun _ _ => False
  carriesCharge := fun _ _ _ => True

theorem model_charge_without_admissibility_is_not_physically_grounded :
    let model :=
      inadmissibleAssignedChargeContext.modelAt (fun _ _ => ()) () ()
    (¬(inadmissibleAssignedChargeContext.toTheoryModelContext
      (relationalChargeInterpretation inadmissibleAssignedChargeContext)
        |>.modelEntails
        model () ()) ∧
      ¬inadmissibleAssignedChargeContext.TheoryModelGroundingAt
        (relationalChargeInterpretation inadmissibleAssignedChargeContext)
        () () model) := by
  dsimp
  constructor
  · intro modelConclusion
    exact modelConclusion.2.1
  · intro grounding
    exact grounding.1.2.1.2.2.2

theorem physical_charge_truth_does_not_reconstruct_functional_assignment_route :
    let model :=
      locallyWellDefinedButNotGloballyFunctional.modelAt
        (fun _ _ => false) true ()
    (locallyWellDefinedButNotGloballyFunctional.toTheoryModelContext
      (relationalChargeInterpretation
        locallyWellDefinedButNotGloballyFunctional)
        |>.trueIn
          (chargeWorldAt true model) false ()) ∧
      ¬locallyWellDefinedButNotGloballyFunctional.FunctionalAssignmentRouteApplicableAt
        model := by
  dsimp
  constructor
  · exact ⟨rfl, trivial⟩
  · intro route
    exact
      one_well_defined_charge_does_not_establish_global_functional_realization.2
        ⟨(fun _ _ => false), route.2.1⟩

theorem theory_and_world_charge_claims_do_not_reconstruct_functional_assignment_route :
    let chargeAt : Bool → Unit → Bool := fun _ _ => false
    let model :=
      locallyWellDefinedButNotGloballyFunctional.modelAt chargeAt true ()
    let theory := chargeTheoryAt () model
    let world := chargeWorldAt () model
    let semantic :=
      locallyWellDefinedButNotGloballyFunctional
        |>.toAssignmentTheoryModelContext declaredChargeInterpretation
    (∀ claim,
      semantic.theoryEntails theory claim () ∧
        semantic.trueIn world claim ()) ∧
      ¬(locallyWellDefinedButNotGloballyFunctional
        |>.FunctionalAssignmentRouteApplicableAt model) := by
  dsimp
  constructor
  · intro claim
    cases claim <;> exact ⟨trivial, trivial⟩
  · intro route
    exact
      one_well_defined_charge_does_not_establish_global_functional_realization.2
        ⟨(fun _ _ => false), route.2.1⟩

/--
Exact theory/model/world grounding does not supply the global functional
realization required by the charge-assignment route.
-/
theorem theory_model_grounding_does_not_supply_functional_assignment_route :
    let chargeAt : Bool → Unit → Bool := fun _ _ => false
    let model :=
      locallyWellDefinedButNotGloballyFunctional.modelAt chargeAt true ()
    locallyWellDefinedButNotGloballyFunctional.TheoryModelGroundingAt
        declaredChargeInterpretation
        () () model ∧
      ¬(locallyWellDefinedButNotGloballyFunctional
        |>.FunctionalAssignmentRouteApplicableAt model) := by
  dsimp
  constructor
  · exact
      locallyWellDefinedButNotGloballyFunctional
        |>.theory_model_inputs_establish_grounding
          declaredChargeInterpretation
          () ()
          (locallyWellDefinedButNotGloballyFunctional.modelAt
            (fun _ _ => false) true ())
          ⟨rfl, trivial⟩ trivial trivial
          (fun _ _ => trivial)
          (fun _ _ => trivial)
          (fun _ _ => trivial)
          (fun _ _ => trivial)
  · intro route
    exact
      one_well_defined_charge_does_not_establish_global_functional_realization.2
        ⟨(fun _ _ => false), route.2.1⟩

/--
Even exact, admissible setup and complete conditional theory/world transfer do
not supply a functional, occupied, well-defined charge assignment.
-/
theorem setup_bounded_grounding_does_not_supply_direct_charge_assignment :
    let chargeAt : Bool → Unit → Bool := fun _ _ => false
    let model :=
      locallyWellDefinedButNotGloballyFunctional.modelAt chargeAt true ()
    locallyWellDefinedButNotGloballyFunctional.SelectedChargeAssignmentSetupAt
        model ∧
      locallyWellDefinedButNotGloballyFunctional.TheoryModelGroundingAt
        declaredChargeInterpretation () () model ∧
      ¬model.NonvacuousFunctionalChargeAssignmentAt := by
  dsimp
  have grounded :=
    theory_model_grounding_does_not_supply_functional_assignment_route
  refine ⟨⟨rfl, trivial⟩, grounded.1, ?_⟩
  intro directAssignment
  exact grounded.2 ⟨rfl, directAssignment.1, directAssignment.2.1.1⟩

theorem inadmissibility_does_not_establish_sector_distinction :
    ∃ context : ChargeAssignmentContext Unit Unit Unit,
      ¬context.admissibleCarrier () () ∧
        ¬context.DistinctChargeSectorsAt () () () := by
  let context : ChargeAssignmentContext Unit Unit Unit :=
    { selectedChargeAt := fun _ _ => ()
      selectedCarrier := ()
      selectedRegime := ()
      admissibleCarrier := fun _ _ => False
      carriesCharge := fun _ _ _ => False }
  exact ⟨context, id, fun distinct => distinct.1⟩

inductive SectorCarrier where
  | left
  | middle
  | right
deriving DecidableEq

def nontransitiveSectorContext :
    ChargeAssignmentContext SectorCarrier Bool Unit where
  selectedChargeAt := fun _ _ => false
  selectedCarrier := .left
  selectedRegime := ()
  admissibleCarrier := fun _ _ => True
  carriesCharge carrier charge _ :=
    match carrier with
    | .left => charge = false
    | .middle => True
    | .right => charge = true

theorem same_sector_need_not_be_transitive_without_unique_middle_charge :
    nontransitiveSectorContext.SameChargeSectorAt
        .left .middle () ∧
      nontransitiveSectorContext.SameChargeSectorAt
        .middle .right () ∧
      ¬nontransitiveSectorContext.SameChargeSectorAt
        .left .right () := by
  constructor
  · exact ⟨false, ⟨trivial, rfl⟩, ⟨trivial, trivial⟩⟩
  · constructor
    · exact ⟨true, ⟨trivial, trivial⟩, ⟨trivial, rfl⟩⟩
    · rintro ⟨charge, ⟨_, leftCharge⟩, ⟨_, rightCharge⟩⟩
      exact Bool.noConfusion (leftCharge.symm.trans rightCharge)

theorem same_charge_sector_does_not_identify_carriers :
    ∃ context : ChargeAssignmentContext Bool Unit Unit,
      context.SameChargeSectorAt false true () ∧ false ≠ true := by
  let context : ChargeAssignmentContext Bool Unit Unit :=
    { selectedChargeAt := fun _ _ => ()
      selectedCarrier := false
      selectedRegime := ()
      admissibleCarrier := fun _ _ => True
      carriesCharge := fun _ _ _ => True }
  exact
    ⟨context,
      ⟨(), ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
      Bool.false_ne_true⟩

theorem unequal_occupied_charges_do_not_establish_distinct_sectors_without_uniqueness :
    ∃ context : ChargeAssignmentContext Unit Bool Unit,
      context.OccupiesChargeSectorAt () false () ∧
        context.OccupiesChargeSectorAt () true () ∧
        false ≠ true ∧
        ¬context.DistinctChargeSectorsAt () () () := by
  let context : ChargeAssignmentContext Unit Bool Unit :=
    { selectedChargeAt := fun _ _ => false
      selectedCarrier := ()
      selectedRegime := ()
      admissibleCarrier := fun _ _ => True
      carriesCharge := fun _ _ _ => True }
  refine
    ⟨context, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      Bool.false_ne_true, ?_⟩
  intro distinct
  exact distinct.2.2
    ⟨false, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

/-! Exact-model sensitivity audit. -/

def selectedSemanticsContext :
    ChargeAssignmentContext Bool Bool Bool where
  selectedChargeAt := fun carrier regime => carrier || regime
  selectedCarrier := false
  selectedRegime := false
  admissibleCarrier := fun carrier regime =>
    carrier = false ∧ regime = false
  carriesCharge := fun carrier charge regime =>
    carrier = false ∧ regime = false ∧ charge = (carrier || regime)

def selectedSemanticsModel : ChargeModel Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedCarrierModel : ChargeModel Bool Bool Bool :=
  { selectedSemanticsModel with carrier := true }

def changedRegimeModel : ChargeModel Bool Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedChargeMapModel : ChargeModel Bool Bool Bool :=
  { selectedSemanticsModel with chargeAt := fun _ _ => true }

def changedAdmissibilityModel : ChargeModel Bool Bool Bool :=
  { selectedSemanticsModel with admissibleCarrier := fun _ _ => False }

def changedChargeRelationModel : ChargeModel Bool Bool Bool :=
  { selectedSemanticsModel with carriesCharge := fun _ _ _ => True }

theorem selected_charge_model_realizes_nonvacuous_functional_route :
    selectedSemanticsContext.SelectedChargeSemanticsAt
        selectedSemanticsModel ∧
      selectedSemanticsModel.NonvacuousFunctionalChargeAssignmentAt := by
  constructor
  · rfl
  · simp [ChargeModel.NonvacuousFunctionalChargeAssignmentAt,
      ChargeModel.FunctionallyRealized,
      ChargeModel.OccupiesSelectedChargeSector,
      ChargeModel.SelectedChargeWellDefined,
      ChargeModel.SelectedCarrierAdmissible,
      ChargeModel.SelectedChargeExists,
      ChargeModel.SelectedChargeUnique,
      selectedSemanticsModel, selectedModel, modelAt,
      selectedSemanticsContext]

inductive SelectedChargeDataComponent where
  | carrier
  | regime
  | chargeMap
deriving DecidableEq, Repr

def mutateSelectedChargeData :
    SelectedChargeDataComponent → ChargeModel Bool Bool Bool
  | .carrier => changedCarrierModel
  | .regime => changedRegimeModel
  | .chargeMap => changedChargeMapModel

inductive ChargeRelationComponent where
  | admissibility
  | assignment
deriving DecidableEq, Repr

def mutateChargeRelation :
    ChargeRelationComponent → ChargeModel Bool Bool Bool
  | .admissibility => changedAdmissibilityModel
  | .assignment => changedChargeRelationModel

theorem all_three_selected_charge_data_change_route_used_semantics
    (component : SelectedChargeDataComponent) :
    selectedSemanticsModel.NonvacuousFunctionalChargeAssignmentAt ∧
      ¬((mutateSelectedChargeData component)
        |>.NonvacuousFunctionalChargeAssignmentAt) := by
  refine
    ⟨selected_charge_model_realizes_nonvacuous_functional_route.2, ?_⟩
  cases component <;>
    simp [mutateSelectedChargeData, changedCarrierModel, changedRegimeModel,
      changedChargeMapModel,
      ChargeModel.NonvacuousFunctionalChargeAssignmentAt,
      ChargeModel.FunctionallyRealized,
      ChargeModel.OccupiesSelectedChargeSector,
      ChargeModel.SelectedChargeWellDefined,
      ChargeModel.SelectedChargeExists,
      ChargeModel.SelectedChargeUnique,
      selectedSemanticsModel, selectedModel, modelAt,
      selectedSemanticsContext]

theorem all_two_charge_relation_families_change_route_used_semantics
    (component : ChargeRelationComponent) :
    selectedSemanticsModel.NonvacuousFunctionalChargeAssignmentAt ∧
      ¬((mutateChargeRelation component)
        |>.NonvacuousFunctionalChargeAssignmentAt) := by
  refine
    ⟨selected_charge_model_realizes_nonvacuous_functional_route.2, ?_⟩
  cases component <;>
    simp [mutateChargeRelation, changedAdmissibilityModel,
      changedChargeRelationModel,
      ChargeModel.NonvacuousFunctionalChargeAssignmentAt,
      ChargeModel.FunctionallyRealized,
      ChargeModel.OccupiesSelectedChargeSector,
      ChargeModel.SelectedChargeWellDefined,
      ChargeModel.SelectedChargeExists,
      ChargeModel.SelectedChargeUnique,
      selectedSemanticsModel, selectedModel, modelAt,
      selectedSemanticsContext]

theorem all_three_selected_charge_data_are_observable :
    selectedSemanticsContext.SelectedChargeSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedCarrierModel) ∧
      (¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedRegimeModel) ∧
      ¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedChargeMapModel := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.carrier) selected
    simp [changedCarrierModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.chargeAt false false) selected
    simp [changedChargeMapModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed

theorem all_two_charge_relation_families_are_observable :
    (¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedAdmissibilityModel) ∧
      ¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedChargeRelationModel := by
  constructor
  · intro selected
    have changed :=
      congrArg (fun model => model.admissibleCarrier false false) selected
    simp [changedAdmissibilityModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.carriesCharge false true false) selected
    simp [changedChargeRelationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed

theorem selected_charge_indices_are_distinct :
    selectedSemanticsContext.SelectedChargeSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedCarrierModel) ∧
      (¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedRegimeModel) ∧
      ¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedChargeMapModel :=
  all_three_selected_charge_data_are_observable

theorem selected_charge_map_and_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedChargeMapModel) ∧
      (¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedAdmissibilityModel) ∧
      ¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedChargeRelationModel :=
  ⟨all_three_selected_charge_data_are_observable.2.2.2,
    all_two_charge_relation_families_are_observable⟩

theorem selected_charge_model_retains_every_component :
    (selectedSemanticsContext.SelectedChargeSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedCarrierModel) ∧
      (¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedRegimeModel) ∧
      ¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedChargeMapModel) ∧
    ((¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedAdmissibilityModel) ∧
      ¬selectedSemanticsContext.SelectedChargeSemanticsAt
        changedChargeRelationModel) :=
  ⟨all_three_selected_charge_data_are_observable,
    all_two_charge_relation_families_are_observable⟩

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalChargeSource where
  | laughlin1983FractionalExcitations
  | haldane1983SphericalHierarchy
  | arovasSchriefferWilczek1984AdiabaticStatistics
  | witten1982SupersymmetricIndex
  | seibergWitten1994ElectromagneticDuality
  | polchinski1995RamondRamondBranes
  | maldacena1997D3NearHorizonLimit
  | generalizedGlobalSymmetries2014HigherFormMaxwell
deriving DecidableEq, Repr

inductive PhysicalChargeCarrier where
  | hallQuasihole
  | hallQuasielectron
  | cartanGluinoPairTowerLevel
  | bpsMonopole
  | bpsDyon
  | electricRamondRamondBrane
  | d3BraneStack
  | wilsonLine
  | tHooftLine
  | surfaceAttachedNongenuineLine
deriving DecidableEq, Repr

inductive PhysicalChargeKind where
  | fractionalHallElectricCharge
  | discreteChiralZeroFormCharge
  | electricMagneticBPSLatticeCharge
  | ramondRamondHigherFormGaugeCharge
  | selfDualD3FiveFormFluxCharge
  | electricOneFormGlobalCharge
  | magneticOneFormGlobalCharge
deriving DecidableEq, Repr

inductive PhysicalChargeDerivation where
  | plasmaScreeningAndAdiabaticFluxCounting
  | sphericalMonopoleAndFixedFieldExcitationCounting
  | normalizedQuasiholeBerryTransportAndExchange
  | anomalyRestrictedCartanPairCreationTower
  | integralChargeLatticeAndCentralChargePeriods
  | annulusFactorizationAndMinimalRamondRamondDiracPairing
  | quantizedSelfDualFiveFormAndD3NearHorizonRadius
  | topologicalLinkedMaxwellOneFormCharge
  | dynamicalMatterScreensElectricOneFormSymmetry
  | openTopologicalSurfaceAttachesNongenuineLine
deriving DecidableEq, Repr

inductive PhysicalChargeInterpretiveClaim where
  | selectedSourceChargeAssignmentIsEstablished
  | fractionalHallExcitationCarriesFullElectronCharge
  | oppositeHallExcitationsHaveTheSameCharge
  | plasmaScreeningAndSphericalCountingAreTheSameDerivation
  | chargeLatticeLabelAutomaticallySuppliesPhysicalBPSParticle
  | thetaRelabelingChangesPhysicalElectricCharge
  | minimalDiracProductAloneFixesIndividualRamondRamondCharges
  | arbitraryRealFiveFormFluxDefinesTheD3BraneStack
  | higherFormGlobalChargeIsAnOrdinaryParticleCharge
  | electricAndMagneticOneFormSymmetriesCanBothBeGauged
  | surfaceAttachedLineIsAutomaticallyGenuine
  | wittenFiniteVolumeTowerProvesInfiniteVolumeChiralBreaking
deriving DecidableEq, Repr

structure PhysicalChargeReadout where
  source : PhysicalChargeSource
  carrier : PhysicalChargeCarrier
  kind : PhysicalChargeKind
  derivation : PhysicalChargeDerivation
  spacetimeDimension : Nat
  carrierSpatialDimension : Nat
  chargeFormDegree : Nat
  chargedOperatorSupportDimension : Nat
  topologicalDefectSupportDimension : Nat
  electronChargeMagnitude : ℚ
  oddHallDenominator : Nat
  hallFillingFraction : ℚ
  selectedSignedCharge : ℚ
  quasiholeCharge : ℚ
  quasielectronCharge : ℚ
  insertedFluxQuanta : Int
  plasmaPhantomCharge : ℚ
  screenedElectronicCharge : ℚ
  hallParticleCount : Nat
  fixedFieldAddedElectronCount : Nat
  fixedFieldExcitationMultiplicity : Nat
  sphereMonopoleFluxQuanta : Nat
  sphereLowestLandauDegeneracy : Nat
  loopEnclosedFluxQuanta : ℚ
  berryEncirclingPhaseOverTwoPi : ℚ
  mutualQuasiholeEncirclingPhaseOverTwoPi : ℚ
  berryExchangePhaseOverPi : ℚ
  colorCount : Nat
  gaugeRank : Nat
  towerStateCount : Nat
  towerLevel : Nat
  towerChiralCharge : Nat
  towerFermionNumber : Nat
  discreteChiralGroupOrder : Nat
  unbrokenChiralGroupOrder : Nat
  chiralOrbitCount : Nat
  magneticCharge : Int
  electricCharge : Int
  comparisonMagneticCharge : Int
  comparisonElectricCharge : Int
  diracPairing : Int
  electricPeriod : ℚ
  magneticPeriod : ℚ
  centralCharge : ℚ
  bpsMassSquared : ℚ
  thetaOverTwoPi : ℚ
  physicalThetaShiftedElectricCharge : ℚ
  thetaShiftOverTwoPi : ℚ
  relabeledElectricCharge : Int
  transformedPhysicalElectricCharge : ℚ
  monopoleHiggsWinding : Int
  monopoleFluxUnits : Int
  monopoleCandidateCount : Nat
  braneSpatialDimension : Int
  dualBraneSpatialDimension : Int
  rrPotentialDegree : Nat
  rrFieldStrengthDegree : Nat
  rrLinkingSphereDimension : Nat
  rrElectricSourceStrength : ℚ
  rrMagneticSourceStrength : ℚ
  rrKineticNormalization : ℚ
  rrLinkingFlux : ℚ
  normalizedRamondRamondDiracPairing : ℚ
  diracQuantum : Nat
  braneCount : Nat
  fiveFormFluxUnits : Nat
  fiveFormFieldStrengthDegree : Nat
  stringCoupling : ℚ
  harmonicCoefficientOverFourPi : ℚ
  radiusFourthPowerOverFourPiAlphaPrimeSquared : ℚ
  maxwellElectricFluxUnits : ℚ
  maxwellMagneticFluxUnits : ℚ
  oneFormElectricCharge : Int
  oneFormMagneticCharge : Int
  matterElectricCharge : Nat
  residualElectricOneFormOrder : Nat
  linkingNumber : Int
  symmetryParameterOverTwoPi : ℚ
  symmetryActionExponentOverTwoPi : ℚ
  symmetryActionSign : Int
  carrierAdmissible : Bool
  chargeAssignmentFunctionallyRealized : Bool
  selectedChargeSectorOccupied : Bool
  sourceSpecificChargeDerivationObtains : Bool
  electronChargeSetsNormalization : Bool
  hallDenominatorOdd : Bool
  plasmaAnalogyEstablished : Bool
  plasmaPerfectScreeningEstablished : Bool
  adiabaticFluxInsertionEstablished : Bool
  fixedFieldExcitationCountingEstablished : Bool
  sphericalDiracMonopoleBackgroundEstablished : Bool
  quasiholeAndQuasielectronSignsDistinguished : Bool
  normalizedBerryTransportEstablished : Bool
  densityPhaseCalculationEstablished : Bool
  separateExchangeComparisonEstablished : Bool
  fermionicPairCreationEstablished : Bool
  towerTerminatedByFermiStatistics : Bool
  chiralAnomalyRestrictsContinuousSymmetry : Bool
  discreteChiralBreakingSuggested : Bool
  discreteChiralBreakingEstablished : Bool
  infiniteVolumeVacuaIdentifiedWithTower : Bool
  bpsBoundEstablished : Bool
  centralChargePeriodPairingEstablished : Bool
  magneticChargeFluxAndHiggsWindingEstablished : Bool
  masslessBPSParticleExists : Bool
  thetaRelabelingPreservesPhysicalCharge : Bool
  monopoleElementaryInBothDualityFrames : Bool
  boundaryStateRamondSectorEstablished : Bool
  annulusClosedChannelFactorizationEstablished : Bool
  electricMagneticDualBraneDimensionsEstablished : Bool
  minimalRamondRamondDiracQuantumEstablished : Bool
  dualityFixesIndividualRamondRamondNormalization : Bool
  diracPairingAloneFixesIndividualRamondRamondNormalization : Bool
  d3SelfDualFiveFormEstablished : Bool
  nearHorizonLimitTaken : Bool
  fiveFormFluxQuantizationEstablished : Bool
  radiusFluxRelationEstablished : Bool
  higherFormDefectTopological : Bool
  positiveFormSymmetryGroupAbelian : Bool
  higherFormGlobalSymmetryDistinctFromGaugeRedundancy : Bool
  chargedLineGenuine : Bool
  surfaceAttachmentRequired : Bool
  electricOneFormUnbroken : Bool
  magneticOneFormUnbroken : Bool
  chargedMatterScreensElectricOneForm : Bool
  electricMagneticOneFormMixedAnomaly : Bool
  bothOneFormsSimultaneouslyGaugeable : Bool
  higherFormChargeIdentifiedWithOrdinaryParticleCharge : Bool

def physicalLaughlin1983QuasiholeReadout : PhysicalChargeReadout where
  source := .laughlin1983FractionalExcitations
  carrier := .hallQuasihole
  kind := .fractionalHallElectricCharge
  derivation := .plasmaScreeningAndAdiabaticFluxCounting
  spacetimeDimension := 3
  carrierSpatialDimension := 0
  chargeFormDegree := 0
  chargedOperatorSupportDimension := 0
  topologicalDefectSupportDimension := 2
  electronChargeMagnitude := 1
  oddHallDenominator := 3
  hallFillingFraction := 1 / 3
  selectedSignedCharge := 1 / 3
  quasiholeCharge := 1 / 3
  quasielectronCharge := -1 / 3
  insertedFluxQuanta := 1
  plasmaPhantomCharge := 1
  screenedElectronicCharge := 1 / 3
  hallParticleCount := 3
  fixedFieldAddedElectronCount := 1
  fixedFieldExcitationMultiplicity := 3
  sphereMonopoleFluxQuanta := 6
  sphereLowestLandauDegeneracy := 7
  loopEnclosedFluxQuanta := 3
  berryEncirclingPhaseOverTwoPi := 1
  mutualQuasiholeEncirclingPhaseOverTwoPi := 1 / 3
  berryExchangePhaseOverPi := 1 / 3
  colorCount := 0
  gaugeRank := 0
  towerStateCount := 0
  towerLevel := 0
  towerChiralCharge := 0
  towerFermionNumber := 0
  discreteChiralGroupOrder := 0
  unbrokenChiralGroupOrder := 0
  chiralOrbitCount := 0
  magneticCharge := 0
  electricCharge := 0
  comparisonMagneticCharge := 0
  comparisonElectricCharge := 0
  diracPairing := 0
  electricPeriod := 0
  magneticPeriod := 0
  centralCharge := 0
  bpsMassSquared := 0
  thetaOverTwoPi := 0
  physicalThetaShiftedElectricCharge := 0
  thetaShiftOverTwoPi := 0
  relabeledElectricCharge := 0
  transformedPhysicalElectricCharge := 0
  monopoleHiggsWinding := 0
  monopoleFluxUnits := 0
  monopoleCandidateCount := 0
  braneSpatialDimension := 0
  dualBraneSpatialDimension := 0
  rrPotentialDegree := 0
  rrFieldStrengthDegree := 0
  rrLinkingSphereDimension := 0
  rrElectricSourceStrength := 0
  rrMagneticSourceStrength := 0
  rrKineticNormalization := 0
  rrLinkingFlux := 0
  normalizedRamondRamondDiracPairing := 0
  diracQuantum := 0
  braneCount := 0
  fiveFormFluxUnits := 0
  fiveFormFieldStrengthDegree := 0
  stringCoupling := 0
  harmonicCoefficientOverFourPi := 0
  radiusFourthPowerOverFourPiAlphaPrimeSquared := 0
  maxwellElectricFluxUnits := 0
  maxwellMagneticFluxUnits := 0
  oneFormElectricCharge := 0
  oneFormMagneticCharge := 0
  matterElectricCharge := 0
  residualElectricOneFormOrder := 0
  linkingNumber := 0
  symmetryParameterOverTwoPi := 0
  symmetryActionExponentOverTwoPi := 0
  symmetryActionSign := 0
  carrierAdmissible := true
  chargeAssignmentFunctionallyRealized := true
  selectedChargeSectorOccupied := true
  sourceSpecificChargeDerivationObtains := true
  electronChargeSetsNormalization := true
  hallDenominatorOdd := true
  plasmaAnalogyEstablished := true
  plasmaPerfectScreeningEstablished := true
  adiabaticFluxInsertionEstablished := true
  fixedFieldExcitationCountingEstablished := false
  sphericalDiracMonopoleBackgroundEstablished := false
  quasiholeAndQuasielectronSignsDistinguished := true
  normalizedBerryTransportEstablished := false
  densityPhaseCalculationEstablished := false
  separateExchangeComparisonEstablished := false
  fermionicPairCreationEstablished := false
  towerTerminatedByFermiStatistics := false
  chiralAnomalyRestrictsContinuousSymmetry := false
  discreteChiralBreakingSuggested := false
  discreteChiralBreakingEstablished := false
  infiniteVolumeVacuaIdentifiedWithTower := false
  bpsBoundEstablished := false
  centralChargePeriodPairingEstablished := false
  magneticChargeFluxAndHiggsWindingEstablished := false
  masslessBPSParticleExists := false
  thetaRelabelingPreservesPhysicalCharge := false
  monopoleElementaryInBothDualityFrames := false
  boundaryStateRamondSectorEstablished := false
  annulusClosedChannelFactorizationEstablished := false
  electricMagneticDualBraneDimensionsEstablished := false
  minimalRamondRamondDiracQuantumEstablished := false
  dualityFixesIndividualRamondRamondNormalization := false
  diracPairingAloneFixesIndividualRamondRamondNormalization := false
  d3SelfDualFiveFormEstablished := false
  nearHorizonLimitTaken := false
  fiveFormFluxQuantizationEstablished := false
  radiusFluxRelationEstablished := false
  higherFormDefectTopological := false
  positiveFormSymmetryGroupAbelian := false
  higherFormGlobalSymmetryDistinctFromGaugeRedundancy := false
  chargedLineGenuine := false
  surfaceAttachmentRequired := false
  electricOneFormUnbroken := false
  magneticOneFormUnbroken := false
  chargedMatterScreensElectricOneForm := false
  electricMagneticOneFormMixedAnomaly := false
  bothOneFormsSimultaneouslyGaugeable := false
  higherFormChargeIdentifiedWithOrdinaryParticleCharge := false

def physicalLaughlin1983QuasielectronReadout :=
  { physicalLaughlin1983QuasiholeReadout with
      carrier := .hallQuasielectron
      selectedSignedCharge := -1 / 3 }

def physicalHaldane1983SphericalQuasiholeReadout :=
  { physicalLaughlin1983QuasiholeReadout with
      source := .haldane1983SphericalHierarchy
      derivation := .sphericalMonopoleAndFixedFieldExcitationCounting
      plasmaAnalogyEstablished := false
      plasmaPerfectScreeningEstablished := false
      adiabaticFluxInsertionEstablished := false
      fixedFieldExcitationCountingEstablished := true
      sphericalDiracMonopoleBackgroundEstablished := true }

def physicalArovas1984BerryQuasiholeReadout :=
  { physicalLaughlin1983QuasiholeReadout with
      source := .arovasSchriefferWilczek1984AdiabaticStatistics
      derivation := .normalizedQuasiholeBerryTransportAndExchange
      plasmaAnalogyEstablished := false
      plasmaPerfectScreeningEstablished := false
      adiabaticFluxInsertionEstablished := false
      normalizedBerryTransportEstablished := true
      densityPhaseCalculationEstablished := true
      separateExchangeComparisonEstablished := true }

def physicalWitten1982CartanChiralChargeReadout :=
  { physicalLaughlin1983QuasiholeReadout with
      source := .witten1982SupersymmetricIndex
      carrier := .cartanGluinoPairTowerLevel
      kind := .discreteChiralZeroFormCharge
      derivation := .anomalyRestrictedCartanPairCreationTower
      spacetimeDimension := 4
      topologicalDefectSupportDimension := 3
      electronChargeMagnitude := 0
      oddHallDenominator := 0
      hallFillingFraction := 0
      selectedSignedCharge := 2
      quasiholeCharge := 0
      quasielectronCharge := 0
      colorCount := 3
      gaugeRank := 2
      towerStateCount := 3
      towerLevel := 1
      towerChiralCharge := 2
      towerFermionNumber := 2
      discreteChiralGroupOrder := 6
      unbrokenChiralGroupOrder := 2
      chiralOrbitCount := 3
      electronChargeSetsNormalization := false
      hallDenominatorOdd := false
      plasmaAnalogyEstablished := false
      plasmaPerfectScreeningEstablished := false
      adiabaticFluxInsertionEstablished := false
      quasiholeAndQuasielectronSignsDistinguished := false
      fermionicPairCreationEstablished := true
      towerTerminatedByFermiStatistics := true
      chiralAnomalyRestrictsContinuousSymmetry := true
      discreteChiralBreakingSuggested := true }

def physicalSeibergWitten1994MonopoleReadout :=
  { physicalLaughlin1983QuasiholeReadout with
      source := .seibergWitten1994ElectromagneticDuality
      carrier := .bpsMonopole
      kind := .electricMagneticBPSLatticeCharge
      derivation := .integralChargeLatticeAndCentralChargePeriods
      spacetimeDimension := 4
      topologicalDefectSupportDimension := 3
      electronChargeMagnitude := 0
      oddHallDenominator := 0
      hallFillingFraction := 0
      selectedSignedCharge := 0
      quasiholeCharge := 0
      quasielectronCharge := 0
      magneticCharge := 1
      electricCharge := 0
      comparisonMagneticCharge := 0
      comparisonElectricCharge := 1
      diracPairing := 1
      electricPeriod := 1
      magneticPeriod := 0
      centralCharge := 0
      bpsMassSquared := 0
      thetaOverTwoPi := 1 / 2
      physicalThetaShiftedElectricCharge := 1 / 2
      thetaShiftOverTwoPi := 2
      relabeledElectricCharge := -2
      transformedPhysicalElectricCharge := 1 / 2
      monopoleHiggsWinding := 1
      monopoleFluxUnits := 1
      monopoleCandidateCount := 1
      electronChargeSetsNormalization := false
      hallDenominatorOdd := false
      plasmaAnalogyEstablished := false
      plasmaPerfectScreeningEstablished := false
      adiabaticFluxInsertionEstablished := false
      quasiholeAndQuasielectronSignsDistinguished := false
      bpsBoundEstablished := true
      centralChargePeriodPairingEstablished := true
      magneticChargeFluxAndHiggsWindingEstablished := true
      masslessBPSParticleExists := true
      thetaRelabelingPreservesPhysicalCharge := true }

def physicalSeibergWitten1994DyonReadout :=
  { physicalSeibergWitten1994MonopoleReadout with
      carrier := .bpsDyon
      electricCharge := -1
      magneticPeriod := 1
      physicalThetaShiftedElectricCharge := -1 / 2
      relabeledElectricCharge := -3
      transformedPhysicalElectricCharge := -1 / 2 }

def physicalPolchinski1995RamondRamondBraneReadout :=
  { physicalLaughlin1983QuasiholeReadout with
      source := .polchinski1995RamondRamondBranes
      carrier := .electricRamondRamondBrane
      kind := .ramondRamondHigherFormGaugeCharge
      derivation := .annulusFactorizationAndMinimalRamondRamondDiracPairing
      spacetimeDimension := 10
      carrierSpatialDimension := 2
      chargeFormDegree := 2
      chargedOperatorSupportDimension := 2
      topologicalDefectSupportDimension := 7
      braneSpatialDimension := 2
      dualBraneSpatialDimension := 4
      rrPotentialDegree := 3
      rrFieldStrengthDegree := 4
      rrLinkingSphereDimension := 6
      rrElectricSourceStrength := 2
      rrMagneticSourceStrength := 1
      rrKineticNormalization := 2
      rrLinkingFlux := 1
      normalizedRamondRamondDiracPairing := 1
      diracQuantum := 1
      electronChargeSetsNormalization := false
      hallDenominatorOdd := false
      plasmaAnalogyEstablished := false
      plasmaPerfectScreeningEstablished := false
      adiabaticFluxInsertionEstablished := false
      quasiholeAndQuasielectronSignsDistinguished := false
      boundaryStateRamondSectorEstablished := true
      annulusClosedChannelFactorizationEstablished := true
      electricMagneticDualBraneDimensionsEstablished := true
      minimalRamondRamondDiracQuantumEstablished := true
      dualityFixesIndividualRamondRamondNormalization := true }

def physicalMaldacena1997D3FiveFormChargeReadout :=
  { physicalPolchinski1995RamondRamondBraneReadout with
      source := .maldacena1997D3NearHorizonLimit
      carrier := .d3BraneStack
      kind := .selfDualD3FiveFormFluxCharge
      derivation := .quantizedSelfDualFiveFormAndD3NearHorizonRadius
      carrierSpatialDimension := 3
      chargeFormDegree := 3
      chargedOperatorSupportDimension := 3
      topologicalDefectSupportDimension := 6
      braneSpatialDimension := 3
      dualBraneSpatialDimension := 3
      rrPotentialDegree := 4
      rrFieldStrengthDegree := 5
      rrLinkingSphereDimension := 5
      braneCount := 4
      fiveFormFluxUnits := 4
      fiveFormFieldStrengthDegree := 5
      stringCoupling := 1 / 2
      harmonicCoefficientOverFourPi := 2
      radiusFourthPowerOverFourPiAlphaPrimeSquared := 2
      boundaryStateRamondSectorEstablished := false
      annulusClosedChannelFactorizationEstablished := false
      minimalRamondRamondDiracQuantumEstablished := false
      dualityFixesIndividualRamondRamondNormalization := false
      d3SelfDualFiveFormEstablished := true
      nearHorizonLimitTaken := true
      fiveFormFluxQuantizationEstablished := true
      radiusFluxRelationEstablished := true }

def physicalGeneralizedGlobal2014ElectricWilsonLineReadout :=
  { physicalLaughlin1983QuasiholeReadout with
      source := .generalizedGlobalSymmetries2014HigherFormMaxwell
      carrier := .wilsonLine
      kind := .electricOneFormGlobalCharge
      derivation := .topologicalLinkedMaxwellOneFormCharge
      spacetimeDimension := 4
      chargeFormDegree := 1
      chargedOperatorSupportDimension := 1
      topologicalDefectSupportDimension := 2
      electronChargeMagnitude := 0
      oddHallDenominator := 0
      hallFillingFraction := 0
      selectedSignedCharge := 1
      quasiholeCharge := 0
      quasielectronCharge := 0
      maxwellElectricFluxUnits := 1
      maxwellMagneticFluxUnits := 1
      oneFormElectricCharge := 1
      oneFormMagneticCharge := 0
      linkingNumber := 1
      symmetryParameterOverTwoPi := 1 / 2
      symmetryActionExponentOverTwoPi := 1 / 2
      symmetryActionSign := -1
      electronChargeSetsNormalization := false
      hallDenominatorOdd := false
      plasmaAnalogyEstablished := false
      plasmaPerfectScreeningEstablished := false
      adiabaticFluxInsertionEstablished := false
      quasiholeAndQuasielectronSignsDistinguished := false
      higherFormDefectTopological := true
      positiveFormSymmetryGroupAbelian := true
      higherFormGlobalSymmetryDistinctFromGaugeRedundancy := true
      chargedLineGenuine := true
      electricOneFormUnbroken := true
      magneticOneFormUnbroken := true
      electricMagneticOneFormMixedAnomaly := true }

def physicalGeneralizedGlobal2014MagneticTHooftLineReadout :=
  { physicalGeneralizedGlobal2014ElectricWilsonLineReadout with
      carrier := .tHooftLine
      kind := .magneticOneFormGlobalCharge
      oneFormElectricCharge := 0
      oneFormMagneticCharge := 1 }

def physicalGeneralizedGlobal2014MatterScreenedWilsonLineReadout :=
  { physicalGeneralizedGlobal2014ElectricWilsonLineReadout with
      derivation := .dynamicalMatterScreensElectricOneFormSymmetry
      matterElectricCharge := 2
      residualElectricOneFormOrder := 2
      electricOneFormUnbroken := false
      chargedMatterScreensElectricOneForm := true
      electricMagneticOneFormMixedAnomaly := false }

def physicalGeneralizedGlobal2014NongenuineAttachedLineReadout :=
  { physicalGeneralizedGlobal2014ElectricWilsonLineReadout with
      carrier := .surfaceAttachedNongenuineLine
      derivation := .openTopologicalSurfaceAttachesNongenuineLine
      chargedLineGenuine := false
      surfaceAttachmentRequired := true }

def PhysicalCommonChargeAt (readout : PhysicalChargeReadout) : Prop :=
  selectedSemanticsModel.NonvacuousFunctionalChargeAssignmentAt ∧
    0 < readout.spacetimeDimension ∧
      readout.carrierAdmissible = true ∧
        readout.chargeAssignmentFunctionallyRealized = true ∧
          readout.selectedChargeSectorOccupied = true ∧
            readout.sourceSpecificChargeDerivationObtains = true

def PhysicalFractionalHallChargeAt (readout : PhysicalChargeReadout) : Prop :=
  PhysicalCommonChargeAt readout ∧
    readout.kind = .fractionalHallElectricCharge ∧
      readout.spacetimeDimension = 3 ∧
        readout.carrierSpatialDimension = 0 ∧
          readout.chargeFormDegree = 0 ∧
            readout.electronChargeSetsNormalization = true ∧
              0 < readout.electronChargeMagnitude ∧
                readout.oddHallDenominator = 3 ∧
                  readout.hallDenominatorOdd = true ∧
                    readout.hallFillingFraction *
                        (readout.oddHallDenominator : ℚ) = 1 ∧
                      readout.quasiholeCharge =
                          readout.hallFillingFraction *
                            readout.electronChargeMagnitude ∧
                        readout.quasielectronCharge =
                            -readout.quasiholeCharge ∧
                          readout.quasiholeAndQuasielectronSignsDistinguished =
                              true ∧
                            ((readout.carrier = .hallQuasihole ∧
                                  readout.selectedSignedCharge =
                                    readout.quasiholeCharge) ∨
                              (readout.carrier = .hallQuasielectron ∧
                                  readout.selectedSignedCharge =
                                    readout.quasielectronCharge))

def PhysicalLaughlinPlasmaScreeningAt
    (readout : PhysicalChargeReadout) : Prop :=
  readout.source = .laughlin1983FractionalExcitations ∧
    readout.derivation = .plasmaScreeningAndAdiabaticFluxCounting ∧
      PhysicalFractionalHallChargeAt readout ∧
        readout.plasmaAnalogyEstablished = true ∧
          readout.plasmaPerfectScreeningEstablished = true ∧
            readout.plasmaPhantomCharge = readout.electronChargeMagnitude ∧
              (readout.oddHallDenominator : ℚ) *
                    readout.screenedElectronicCharge =
                  readout.plasmaPhantomCharge ∧
                readout.screenedElectronicCharge = readout.quasiholeCharge ∧
                  readout.adiabaticFluxInsertionEstablished = true ∧
                    readout.insertedFluxQuanta = 1

def PhysicalHaldaneSphericalCountingAt
    (readout : PhysicalChargeReadout) : Prop :=
  readout.source = .haldane1983SphericalHierarchy ∧
    readout.derivation = .sphericalMonopoleAndFixedFieldExcitationCounting ∧
      PhysicalFractionalHallChargeAt readout ∧
        readout.sphericalDiracMonopoleBackgroundEstablished = true ∧
          readout.sphereMonopoleFluxQuanta =
              readout.oddHallDenominator *
                (readout.hallParticleCount - 1) ∧
            readout.sphereLowestLandauDegeneracy =
                readout.sphereMonopoleFluxQuanta + 1 ∧
              readout.fixedFieldExcitationCountingEstablished = true ∧
                readout.fixedFieldAddedElectronCount = 1 ∧
                  readout.fixedFieldExcitationMultiplicity =
                    readout.oddHallDenominator

def PhysicalArovasBerryChargeAt
    (readout : PhysicalChargeReadout) : Prop :=
  readout.source = .arovasSchriefferWilczek1984AdiabaticStatistics ∧
    readout.derivation = .normalizedQuasiholeBerryTransportAndExchange ∧
      PhysicalFractionalHallChargeAt readout ∧
        readout.normalizedBerryTransportEstablished = true ∧
          readout.densityPhaseCalculationEstablished = true ∧
            readout.berryEncirclingPhaseOverTwoPi =
                readout.hallFillingFraction * readout.loopEnclosedFluxQuanta ∧
              readout.separateExchangeComparisonEstablished = true ∧
                readout.mutualQuasiholeEncirclingPhaseOverTwoPi =
                    readout.hallFillingFraction ∧
                  readout.berryExchangePhaseOverPi =
                    readout.mutualQuasiholeEncirclingPhaseOverTwoPi

def PhysicalWittenCartanChiralChargeAt
    (readout : PhysicalChargeReadout) : Prop :=
  readout.source = .witten1982SupersymmetricIndex ∧
    readout.carrier = .cartanGluinoPairTowerLevel ∧
      readout.kind = .discreteChiralZeroFormCharge ∧
        readout.derivation = .anomalyRestrictedCartanPairCreationTower ∧
          PhysicalCommonChargeAt readout ∧
            readout.spacetimeDimension = 4 ∧
              readout.chargeFormDegree = 0 ∧
                readout.colorCount = readout.gaugeRank + 1 ∧
                  readout.towerStateCount = readout.colorCount ∧
                    readout.towerLevel < readout.towerStateCount ∧
                      readout.towerChiralCharge = 2 * readout.towerLevel ∧
                        readout.towerFermionNumber =
                            readout.towerChiralCharge ∧
                          readout.discreteChiralGroupOrder =
                              2 * readout.colorCount ∧
                            readout.unbrokenChiralGroupOrder = 2 ∧
                              readout.chiralOrbitCount = readout.colorCount ∧
                                readout.fermionicPairCreationEstablished = true ∧
                                  readout.towerTerminatedByFermiStatistics =
                                      true ∧
                                    readout.chiralAnomalyRestrictsContinuousSymmetry =
                                        true ∧
                                      readout.discreteChiralBreakingSuggested =
                                          true ∧
                                        readout.discreteChiralBreakingEstablished =
                                            false ∧
                                          readout.infiniteVolumeVacuaIdentifiedWithTower =
                                            false

def PhysicalSeibergWittenBPSChargeAt
    (readout : PhysicalChargeReadout) : Prop :=
  readout.source = .seibergWitten1994ElectromagneticDuality ∧
    readout.kind = .electricMagneticBPSLatticeCharge ∧
      readout.derivation = .integralChargeLatticeAndCentralChargePeriods ∧
        PhysicalCommonChargeAt readout ∧
          readout.spacetimeDimension = 4 ∧
            readout.chargeFormDegree = 0 ∧
              readout.magneticCharge ≠ 0 ∧
                readout.diracPairing =
                    readout.magneticCharge * readout.comparisonElectricCharge -
                      readout.electricCharge *
                        readout.comparisonMagneticCharge ∧
                  readout.diracPairing ≠ 0 ∧
                    readout.centralCharge =
                        (readout.electricCharge : ℚ) * readout.electricPeriod +
                          (readout.magneticCharge : ℚ) *
                            readout.magneticPeriod ∧
                      readout.bpsMassSquared =
                          2 * readout.centralCharge ^ 2 ∧
                        readout.monopoleHiggsWinding = readout.magneticCharge ∧
                          readout.monopoleFluxUnits = readout.magneticCharge ∧
                            0 < readout.monopoleCandidateCount ∧
                              readout.bpsBoundEstablished = true ∧
                                readout.centralChargePeriodPairingEstablished =
                                    true ∧
                                  readout.magneticChargeFluxAndHiggsWindingEstablished =
                                      true ∧
                                    readout.masslessBPSParticleExists = true ∧
                                      readout.physicalThetaShiftedElectricCharge =
                                          (readout.electricCharge : ℚ) +
                                            readout.thetaOverTwoPi *
                                              (readout.magneticCharge : ℚ) ∧
                                        (readout.relabeledElectricCharge : ℚ) =
                                            (readout.electricCharge : ℚ) -
                                              readout.thetaShiftOverTwoPi *
                                                (readout.magneticCharge : ℚ) ∧
                                          readout.transformedPhysicalElectricCharge =
                                              (readout.relabeledElectricCharge : ℚ) +
                                                (readout.thetaOverTwoPi +
                                                    readout.thetaShiftOverTwoPi) *
                                                  (readout.magneticCharge : ℚ) ∧
                                            readout.transformedPhysicalElectricCharge =
                                                readout.physicalThetaShiftedElectricCharge ∧
                                              readout.thetaRelabelingPreservesPhysicalCharge =
                                                  true ∧
                                                readout.monopoleElementaryInBothDualityFrames =
                                                    false ∧
                                                  ((readout.carrier = .bpsMonopole ∧
                                                        readout.electricCharge = 0 ∧
                                                        readout.magneticPeriod = 0) ∨
                                                    (readout.carrier = .bpsDyon ∧
                                                        readout.electricCharge = -1 ∧
                                                        readout.electricPeriod =
                                                          readout.magneticPeriod))

def PhysicalPolchinskiRamondRamondChargeAt
    (readout : PhysicalChargeReadout) : Prop :=
  readout.source = .polchinski1995RamondRamondBranes ∧
    readout.carrier = .electricRamondRamondBrane ∧
      readout.kind = .ramondRamondHigherFormGaugeCharge ∧
        readout.derivation =
            .annulusFactorizationAndMinimalRamondRamondDiracPairing ∧
          PhysicalCommonChargeAt readout ∧
            readout.spacetimeDimension = 10 ∧
              readout.braneSpatialDimension = 2 ∧
                readout.dualBraneSpatialDimension =
                    6 - readout.braneSpatialDimension ∧
                  readout.rrPotentialDegree = 3 ∧
                    readout.rrFieldStrengthDegree =
                        readout.rrPotentialDegree + 1 ∧
                      readout.rrLinkingSphereDimension = 6 ∧
                        0 < readout.rrKineticNormalization ∧
                          readout.rrLinkingFlux =
                              readout.rrElectricSourceStrength /
                                readout.rrKineticNormalization ∧
                            readout.normalizedRamondRamondDiracPairing =
                                readout.rrElectricSourceStrength *
                                    readout.rrMagneticSourceStrength /
                                  readout.rrKineticNormalization ∧
                              readout.normalizedRamondRamondDiracPairing =
                                  (readout.diracQuantum : ℚ) ∧
                                readout.diracQuantum = 1 ∧
                                  readout.boundaryStateRamondSectorEstablished =
                                      true ∧
                                    readout.annulusClosedChannelFactorizationEstablished =
                                        true ∧
                                      readout.electricMagneticDualBraneDimensionsEstablished =
                                          true ∧
                                        readout.minimalRamondRamondDiracQuantumEstablished =
                                            true ∧
                                          readout.dualityFixesIndividualRamondRamondNormalization =
                                              true ∧
                                            readout.diracPairingAloneFixesIndividualRamondRamondNormalization =
                                              false

def PhysicalMaldacenaD3FiveFormChargeAt
    (readout : PhysicalChargeReadout) : Prop :=
  readout.source = .maldacena1997D3NearHorizonLimit ∧
    readout.carrier = .d3BraneStack ∧
      readout.kind = .selfDualD3FiveFormFluxCharge ∧
        readout.derivation = .quantizedSelfDualFiveFormAndD3NearHorizonRadius ∧
          PhysicalCommonChargeAt readout ∧
            readout.spacetimeDimension = 10 ∧
              readout.braneSpatialDimension = 3 ∧
                readout.dualBraneSpatialDimension = 3 ∧
                  readout.fiveFormFieldStrengthDegree = 5 ∧
                    readout.rrLinkingSphereDimension = 5 ∧
                      0 < readout.stringCoupling ∧
                        0 < readout.braneCount ∧
                          readout.fiveFormFluxUnits = readout.braneCount ∧
                            readout.harmonicCoefficientOverFourPi =
                                readout.stringCoupling *
                                  (readout.braneCount : ℚ) ∧
                              readout.radiusFourthPowerOverFourPiAlphaPrimeSquared =
                                  readout.harmonicCoefficientOverFourPi ∧
                                readout.d3SelfDualFiveFormEstablished = true ∧
                                  readout.nearHorizonLimitTaken = true ∧
                                    readout.fiveFormFluxQuantizationEstablished =
                                        true ∧
                                      readout.radiusFluxRelationEstablished = true

def PhysicalHigherFormChargeAt (readout : PhysicalChargeReadout) : Prop :=
  readout.source = .generalizedGlobalSymmetries2014HigherFormMaxwell ∧
    PhysicalCommonChargeAt readout ∧
      readout.spacetimeDimension = 4 ∧
        readout.chargeFormDegree = 1 ∧
          readout.chargedOperatorSupportDimension =
              readout.chargeFormDegree ∧
            readout.topologicalDefectSupportDimension +
                  readout.chargeFormDegree + 1 =
                readout.spacetimeDimension ∧
              readout.linkingNumber = 1 ∧
                readout.higherFormDefectTopological = true ∧
                  readout.positiveFormSymmetryGroupAbelian = true ∧
                    readout.higherFormGlobalSymmetryDistinctFromGaugeRedundancy =
                        true ∧
                      readout.higherFormChargeIdentifiedWithOrdinaryParticleCharge =
                        false

def PhysicalGeneralizedGlobalElectricLineAt
    (readout : PhysicalChargeReadout) : Prop :=
  PhysicalHigherFormChargeAt readout ∧
    readout.carrier = .wilsonLine ∧
      readout.kind = .electricOneFormGlobalCharge ∧
        readout.derivation = .topologicalLinkedMaxwellOneFormCharge ∧
          readout.oneFormElectricCharge = 1 ∧
            readout.oneFormMagneticCharge = 0 ∧
              readout.symmetryActionExponentOverTwoPi =
                  readout.symmetryParameterOverTwoPi *
                    (readout.oneFormElectricCharge : ℚ) *
                      (readout.linkingNumber : ℚ) ∧
                readout.symmetryActionSign = -1 ∧
                  readout.chargedLineGenuine = true ∧
                    readout.surfaceAttachmentRequired = false ∧
                      readout.electricOneFormUnbroken = true ∧
                        readout.magneticOneFormUnbroken = true ∧
                          readout.electricMagneticOneFormMixedAnomaly = true ∧
                            readout.bothOneFormsSimultaneouslyGaugeable = false

def PhysicalGeneralizedGlobalMagneticLineAt
    (readout : PhysicalChargeReadout) : Prop :=
  PhysicalHigherFormChargeAt readout ∧
    readout.carrier = .tHooftLine ∧
      readout.kind = .magneticOneFormGlobalCharge ∧
        readout.derivation = .topologicalLinkedMaxwellOneFormCharge ∧
          readout.oneFormElectricCharge = 0 ∧
            readout.oneFormMagneticCharge = 1 ∧
              readout.symmetryActionExponentOverTwoPi =
                  readout.symmetryParameterOverTwoPi *
                    (readout.oneFormMagneticCharge : ℚ) *
                      (readout.linkingNumber : ℚ) ∧
                readout.symmetryActionSign = -1 ∧
                  readout.chargedLineGenuine = true ∧
                    readout.electricOneFormUnbroken = true ∧
                      readout.magneticOneFormUnbroken = true ∧
                        readout.electricMagneticOneFormMixedAnomaly = true ∧
                          readout.bothOneFormsSimultaneouslyGaugeable = false

def PhysicalGeneralizedGlobalScreenedElectricLineAt
    (readout : PhysicalChargeReadout) : Prop :=
  PhysicalHigherFormChargeAt readout ∧
    readout.carrier = .wilsonLine ∧
      readout.kind = .electricOneFormGlobalCharge ∧
        readout.derivation =
            .dynamicalMatterScreensElectricOneFormSymmetry ∧
          0 < readout.matterElectricCharge ∧
            readout.residualElectricOneFormOrder =
                readout.matterElectricCharge ∧
              readout.chargedMatterScreensElectricOneForm = true ∧
                readout.electricOneFormUnbroken = false ∧
                  readout.magneticOneFormUnbroken = true

def PhysicalGeneralizedGlobalNongenuineLineAt
    (readout : PhysicalChargeReadout) : Prop :=
  PhysicalHigherFormChargeAt readout ∧
    readout.carrier = .surfaceAttachedNongenuineLine ∧
      readout.kind = .electricOneFormGlobalCharge ∧
        readout.derivation = .openTopologicalSurfaceAttachesNongenuineLine ∧
          readout.chargedLineGenuine = false ∧
            readout.surfaceAttachmentRequired = true

def PhysicalSourceChargeAt
    (source : PhysicalChargeSource) (readout : PhysicalChargeReadout) : Prop :=
  readout.source = source ∧
    ((source = .laughlin1983FractionalExcitations ∧
          PhysicalLaughlinPlasmaScreeningAt readout) ∨
      (source = .haldane1983SphericalHierarchy ∧
          PhysicalHaldaneSphericalCountingAt readout) ∨
      (source = .arovasSchriefferWilczek1984AdiabaticStatistics ∧
          PhysicalArovasBerryChargeAt readout) ∨
      (source = .witten1982SupersymmetricIndex ∧
          PhysicalWittenCartanChiralChargeAt readout) ∨
      (source = .seibergWitten1994ElectromagneticDuality ∧
          PhysicalSeibergWittenBPSChargeAt readout) ∨
      (source = .polchinski1995RamondRamondBranes ∧
          PhysicalPolchinskiRamondRamondChargeAt readout) ∨
      (source = .maldacena1997D3NearHorizonLimit ∧
          PhysicalMaldacenaD3FiveFormChargeAt readout) ∨
      (source = .generalizedGlobalSymmetries2014HigherFormMaxwell ∧
          (PhysicalGeneralizedGlobalElectricLineAt readout ∨
            PhysicalGeneralizedGlobalMagneticLineAt readout ∨
            PhysicalGeneralizedGlobalScreenedElectricLineAt readout ∨
            PhysicalGeneralizedGlobalNongenuineLineAt readout)))

def physicalChargeInterpretationPossibility :
    PossibilityStatusContext PhysicalChargeInterpretiveClaim PhysicalChargeSource where
  consideredPossibleAt := fun _ _ => True

def physicalChargeInterpretationEstablishment :
    EstablishmentStatusContext PhysicalChargeInterpretiveClaim PhysicalChargeSource where
  establishedAt := fun claim _ =>
    claim = .selectedSourceChargeAssignmentIsEstablished

def physicalLaughlinFullElectronChargeControl :=
  { physicalLaughlin1983QuasiholeReadout with quasiholeCharge := 1 }

def physicalLaughlinSameSignExcitationsControl :=
  { physicalLaughlin1983QuasiholeReadout with quasielectronCharge := 1 / 3 }

def physicalLaughlinMissingPlasmaScreeningControl :=
  { physicalLaughlin1983QuasiholeReadout with
      plasmaPerfectScreeningEstablished := false }

def physicalLaughlinWrongPhantomNormalizationControl :=
  { physicalLaughlin1983QuasiholeReadout with plasmaPhantomCharge := 2 }

def physicalLaughlinMissingFluxInsertionControl :=
  { physicalLaughlin1983QuasiholeReadout with
      adiabaticFluxInsertionEstablished := false }

def physicalHallEvenDenominatorControl :=
  { physicalLaughlin1983QuasiholeReadout with hallDenominatorOdd := false }

def physicalHaldaneMissingSphericalMonopoleControl :=
  { physicalHaldane1983SphericalQuasiholeReadout with
      sphericalDiracMonopoleBackgroundEstablished := false }

def physicalHaldaneWrongMonopoleFluxControl :=
  { physicalHaldane1983SphericalQuasiholeReadout with
      sphereMonopoleFluxQuanta := 5 }

def physicalHaldaneWrongLandauDegeneracyControl :=
  { physicalHaldane1983SphericalQuasiholeReadout with
      sphereLowestLandauDegeneracy := 6 }

def physicalHaldaneWrongFixedFieldMultiplicityControl :=
  { physicalHaldane1983SphericalQuasiholeReadout with
      fixedFieldExcitationMultiplicity := 1 }

def physicalArovasMissingNormalizedBerryTransportControl :=
  { physicalArovas1984BerryQuasiholeReadout with
      normalizedBerryTransportEstablished := false }

def physicalArovasWrongElectromagneticLoopPhaseControl :=
  { physicalArovas1984BerryQuasiholeReadout with
      berryEncirclingPhaseOverTwoPi := 1 / 3 }

def physicalArovasMissingExchangeComparisonControl :=
  { physicalArovas1984BerryQuasiholeReadout with
      separateExchangeComparisonEstablished := false }

def physicalArovasWrongExchangeStatisticsControl :=
  { physicalArovas1984BerryQuasiholeReadout with
      berryExchangePhaseOverPi := 1 }

def physicalWittenWrongTowerChargeControl :=
  { physicalWitten1982CartanChiralChargeReadout with towerChiralCharge := 1 }

def physicalWittenMissingFermiTerminationControl :=
  { physicalWitten1982CartanChiralChargeReadout with
      towerTerminatedByFermiStatistics := false }

def physicalWittenWrongAnomalyReducedGroupControl :=
  { physicalWitten1982CartanChiralChargeReadout with
      discreteChiralGroupOrder := 3 }

def physicalWittenChiralBreakingClaimedProvedControl :=
  { physicalWitten1982CartanChiralChargeReadout with
      discreteChiralBreakingEstablished := true }

def physicalWittenInfiniteVolumeVacuaClaimedIdentifiedControl :=
  { physicalWitten1982CartanChiralChargeReadout with
      infiniteVolumeVacuaIdentifiedWithTower := true }

def physicalSeibergWittenWrongMagneticChargeControl :=
  { physicalSeibergWitten1994MonopoleReadout with magneticCharge := 0 }

def physicalSeibergWittenWrongDiracPairingControl :=
  { physicalSeibergWitten1994MonopoleReadout with diracPairing := 0 }

def physicalSeibergWittenWrongCentralChargeControl :=
  { physicalSeibergWitten1994DyonReadout with centralCharge := 1 }

def physicalSeibergWittenChargeLabelWithoutParticleControl :=
  { physicalSeibergWitten1994MonopoleReadout with
      monopoleCandidateCount := 0 }

def physicalSeibergWittenMissingFluxWindingControl :=
  { physicalSeibergWitten1994MonopoleReadout with
      magneticChargeFluxAndHiggsWindingEstablished := false }

def physicalSeibergWittenThetaRelabelingChangesChargeControl :=
  { physicalSeibergWitten1994MonopoleReadout with
      transformedPhysicalElectricCharge := 5 / 2 }

def physicalSeibergWittenMonopoleElementaryInBothFramesControl :=
  { physicalSeibergWitten1994MonopoleReadout with
      monopoleElementaryInBothDualityFrames := true }

def physicalPolchinskiWrongMagneticDualDimensionControl :=
  { physicalPolchinski1995RamondRamondBraneReadout with
      dualBraneSpatialDimension := 5 }

def physicalPolchinskiMissingAnnulusFactorizationControl :=
  { physicalPolchinski1995RamondRamondBraneReadout with
      annulusClosedChannelFactorizationEstablished := false }

def physicalPolchinskiWrongLinkingFluxControl :=
  { physicalPolchinski1995RamondRamondBraneReadout with rrLinkingFlux := 2 }

def physicalPolchinskiNonminimalDiracQuantumControl :=
  { physicalPolchinski1995RamondRamondBraneReadout with diracQuantum := 2 }

def physicalPolchinskiProductAloneFixesIndividualChargesControl :=
  { physicalPolchinski1995RamondRamondBraneReadout with
      diracPairingAloneFixesIndividualRamondRamondNormalization := true }

def physicalMaldacenaWrongFiveFormFluxControl :=
  { physicalMaldacena1997D3FiveFormChargeReadout with fiveFormFluxUnits := 3 }

def physicalMaldacenaWrongSelfDualFieldRankControl :=
  { physicalMaldacena1997D3FiveFormChargeReadout with
      fiveFormFieldStrengthDegree := 4 }

def physicalMaldacenaMissingNearHorizonLimitControl :=
  { physicalMaldacena1997D3FiveFormChargeReadout with
      nearHorizonLimitTaken := false }

def physicalMaldacenaWrongRadiusFluxRelationControl :=
  { physicalMaldacena1997D3FiveFormChargeReadout with
      radiusFourthPowerOverFourPiAlphaPrimeSquared := 4 }

def physicalGeneralizedGlobalZeroFormChargeControl :=
  { physicalGeneralizedGlobal2014ElectricWilsonLineReadout with
      chargeFormDegree := 0 }

def physicalGeneralizedGlobalWrongDefectCodimensionControl :=
  { physicalGeneralizedGlobal2014ElectricWilsonLineReadout with
      topologicalDefectSupportDimension := 3 }

def physicalGeneralizedGlobalMissingLinkingControl :=
  { physicalGeneralizedGlobal2014ElectricWilsonLineReadout with
      linkingNumber := 0 }

def physicalGeneralizedGlobalNontopologicalDefectControl :=
  { physicalGeneralizedGlobal2014ElectricWilsonLineReadout with
      higherFormDefectTopological := false }

def physicalGeneralizedGlobalNonabelianPositiveFormControl :=
  { physicalGeneralizedGlobal2014ElectricWilsonLineReadout with
      positiveFormSymmetryGroupAbelian := false }

def physicalGeneralizedGlobalWrongWilsonLineChargeControl :=
  { physicalGeneralizedGlobal2014ElectricWilsonLineReadout with
      oneFormElectricCharge := 0 }

def physicalGeneralizedGlobalWrongTHooftLineChargeControl :=
  { physicalGeneralizedGlobal2014MagneticTHooftLineReadout with
      oneFormMagneticCharge := 0 }

def physicalGeneralizedGlobalBothAnomalousOneFormsGaugeableControl :=
  { physicalGeneralizedGlobal2014ElectricWilsonLineReadout with
      bothOneFormsSimultaneouslyGaugeable := true }

def physicalGeneralizedGlobalMatterFailsToScreenControl :=
  { physicalGeneralizedGlobal2014MatterScreenedWilsonLineReadout with
      electricOneFormUnbroken := true }

def physicalGeneralizedGlobalWrongResidualSymmetryOrderControl :=
  { physicalGeneralizedGlobal2014MatterScreenedWilsonLineReadout with
      residualElectricOneFormOrder := 1 }

def physicalGeneralizedGlobalAttachedLineClaimedGenuineControl :=
  { physicalGeneralizedGlobal2014NongenuineAttachedLineReadout with
      chargedLineGenuine := true }

def physicalGeneralizedGlobalMissingAttachedSurfaceControl :=
  { physicalGeneralizedGlobal2014NongenuineAttachedLineReadout with
      surfaceAttachmentRequired := false }

theorem physical_laughlin_fractional_quasihole_charge_is_nonvacuous :
    PhysicalSourceChargeAt .laughlin1983FractionalExcitations
        physicalLaughlin1983QuasiholeReadout ∧
      PhysicalLaughlinPlasmaScreeningAt
        physicalLaughlin1983QuasiholeReadout := by
  have laughlin : PhysicalLaughlinPlasmaScreeningAt
      physicalLaughlin1983QuasiholeReadout := by
    norm_num [PhysicalLaughlinPlasmaScreeningAt,
      PhysicalFractionalHallChargeAt, PhysicalCommonChargeAt,
      physicalLaughlin1983QuasiholeReadout,
      selected_charge_model_realizes_nonvacuous_functional_route]
  exact ⟨⟨rfl, Or.inl ⟨rfl, laughlin⟩⟩, laughlin⟩

theorem physical_laughlin_fractional_quasielectron_charge_is_nonvacuous :
    PhysicalLaughlinPlasmaScreeningAt
      physicalLaughlin1983QuasielectronReadout := by
  norm_num [PhysicalLaughlinPlasmaScreeningAt,
    PhysicalFractionalHallChargeAt, PhysicalCommonChargeAt,
    physicalLaughlin1983QuasielectronReadout,
    physicalLaughlin1983QuasiholeReadout,
    selected_charge_model_realizes_nonvacuous_functional_route]

theorem physical_haldane_spherical_fractional_charge_is_nonvacuous :
    PhysicalHaldaneSphericalCountingAt
      physicalHaldane1983SphericalQuasiholeReadout := by
  norm_num [PhysicalHaldaneSphericalCountingAt,
    PhysicalFractionalHallChargeAt, PhysicalCommonChargeAt,
    physicalHaldane1983SphericalQuasiholeReadout,
    physicalLaughlin1983QuasiholeReadout,
    selected_charge_model_realizes_nonvacuous_functional_route]

theorem physical_arovas_adiabatic_fractional_charge_is_nonvacuous :
    PhysicalArovasBerryChargeAt physicalArovas1984BerryQuasiholeReadout := by
  norm_num [PhysicalArovasBerryChargeAt, PhysicalFractionalHallChargeAt,
    PhysicalCommonChargeAt, physicalArovas1984BerryQuasiholeReadout,
    physicalLaughlin1983QuasiholeReadout,
    selected_charge_model_realizes_nonvacuous_functional_route]

theorem physical_witten_cartan_chiral_charge_is_nonvacuous :
    PhysicalWittenCartanChiralChargeAt
      physicalWitten1982CartanChiralChargeReadout := by
  norm_num [PhysicalWittenCartanChiralChargeAt, PhysicalCommonChargeAt,
    physicalWitten1982CartanChiralChargeReadout,
    physicalLaughlin1983QuasiholeReadout,
    selected_charge_model_realizes_nonvacuous_functional_route]

theorem physical_seiberg_witten_monopole_charge_is_nonvacuous :
    PhysicalSeibergWittenBPSChargeAt
      physicalSeibergWitten1994MonopoleReadout := by
  norm_num [PhysicalSeibergWittenBPSChargeAt, PhysicalCommonChargeAt,
    physicalSeibergWitten1994MonopoleReadout,
    physicalLaughlin1983QuasiholeReadout,
    selected_charge_model_realizes_nonvacuous_functional_route]

theorem physical_seiberg_witten_dyon_charge_is_nonvacuous :
    PhysicalSeibergWittenBPSChargeAt physicalSeibergWitten1994DyonReadout := by
  norm_num [PhysicalSeibergWittenBPSChargeAt, PhysicalCommonChargeAt,
    physicalSeibergWitten1994DyonReadout,
    physicalSeibergWitten1994MonopoleReadout,
    physicalLaughlin1983QuasiholeReadout,
    selected_charge_model_realizes_nonvacuous_functional_route]

theorem physical_polchinski_ramond_ramond_brane_charge_is_nonvacuous :
    PhysicalPolchinskiRamondRamondChargeAt
      physicalPolchinski1995RamondRamondBraneReadout := by
  norm_num [PhysicalPolchinskiRamondRamondChargeAt, PhysicalCommonChargeAt,
    physicalPolchinski1995RamondRamondBraneReadout,
    physicalLaughlin1983QuasiholeReadout,
    selected_charge_model_realizes_nonvacuous_functional_route]

theorem physical_maldacena_d3_five_form_flux_charge_is_nonvacuous :
    PhysicalMaldacenaD3FiveFormChargeAt
      physicalMaldacena1997D3FiveFormChargeReadout := by
  norm_num [PhysicalMaldacenaD3FiveFormChargeAt, PhysicalCommonChargeAt,
    physicalMaldacena1997D3FiveFormChargeReadout,
    physicalPolchinski1995RamondRamondBraneReadout,
    physicalLaughlin1983QuasiholeReadout,
    selected_charge_model_realizes_nonvacuous_functional_route]

theorem physical_generalized_global_electric_wilson_line_charge_is_nonvacuous :
    PhysicalGeneralizedGlobalElectricLineAt
      physicalGeneralizedGlobal2014ElectricWilsonLineReadout := by
  norm_num [PhysicalGeneralizedGlobalElectricLineAt, PhysicalHigherFormChargeAt,
    PhysicalCommonChargeAt, physicalGeneralizedGlobal2014ElectricWilsonLineReadout,
    physicalLaughlin1983QuasiholeReadout,
    selected_charge_model_realizes_nonvacuous_functional_route]

theorem physical_generalized_global_magnetic_thooft_line_charge_is_nonvacuous :
    PhysicalGeneralizedGlobalMagneticLineAt
      physicalGeneralizedGlobal2014MagneticTHooftLineReadout := by
  norm_num [PhysicalGeneralizedGlobalMagneticLineAt, PhysicalHigherFormChargeAt,
    PhysicalCommonChargeAt,
    physicalGeneralizedGlobal2014MagneticTHooftLineReadout,
    physicalGeneralizedGlobal2014ElectricWilsonLineReadout,
    physicalLaughlin1983QuasiholeReadout,
    selected_charge_model_realizes_nonvacuous_functional_route]

theorem physical_generalized_global_matter_screened_charge_is_nonvacuous :
    PhysicalGeneralizedGlobalScreenedElectricLineAt
      physicalGeneralizedGlobal2014MatterScreenedWilsonLineReadout := by
  norm_num [PhysicalGeneralizedGlobalScreenedElectricLineAt,
    PhysicalHigherFormChargeAt, PhysicalCommonChargeAt,
    physicalGeneralizedGlobal2014MatterScreenedWilsonLineReadout,
    physicalGeneralizedGlobal2014ElectricWilsonLineReadout,
    physicalLaughlin1983QuasiholeReadout,
    selected_charge_model_realizes_nonvacuous_functional_route]

theorem physical_generalized_global_nongenuine_line_charge_is_nonvacuous :
    PhysicalGeneralizedGlobalNongenuineLineAt
      physicalGeneralizedGlobal2014NongenuineAttachedLineReadout := by
  norm_num [PhysicalGeneralizedGlobalNongenuineLineAt,
    PhysicalHigherFormChargeAt, PhysicalCommonChargeAt,
    physicalGeneralizedGlobal2014NongenuineAttachedLineReadout,
    physicalGeneralizedGlobal2014ElectricWilsonLineReadout,
    physicalLaughlin1983QuasiholeReadout,
    selected_charge_model_realizes_nonvacuous_functional_route]

theorem
    laughlin_fractional_charge_requires_screening_flux_insertion_and_opposite_excitation_signs :
    PhysicalLaughlinPlasmaScreeningAt physicalLaughlin1983QuasiholeReadout ∧
      PhysicalLaughlinPlasmaScreeningAt
          physicalLaughlin1983QuasielectronReadout ∧
        physicalLaughlin1983QuasiholeReadout.quasiholeCharge = 1 / 3 ∧
          physicalLaughlin1983QuasielectronReadout.selectedSignedCharge =
              -1 / 3 ∧
            ¬PhysicalLaughlinPlasmaScreeningAt
                physicalLaughlinFullElectronChargeControl ∧
              ¬PhysicalLaughlinPlasmaScreeningAt
                  physicalLaughlinSameSignExcitationsControl ∧
                ¬PhysicalLaughlinPlasmaScreeningAt
                    physicalLaughlinMissingPlasmaScreeningControl ∧
                  ¬PhysicalLaughlinPlasmaScreeningAt
                      physicalLaughlinWrongPhantomNormalizationControl ∧
                    ¬PhysicalLaughlinPlasmaScreeningAt
                        physicalLaughlinMissingFluxInsertionControl ∧
                      ¬PhysicalFractionalHallChargeAt
                        physicalHallEvenDenominatorControl := by
  obtain ⟨_, laughlin⟩ :=
    physical_laughlin_fractional_quasihole_charge_is_nonvacuous
  refine ⟨laughlin, physical_laughlin_fractional_quasielectron_charge_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalLaughlinPlasmaScreeningAt,
      PhysicalFractionalHallChargeAt, physicalLaughlinFullElectronChargeControl,
      physicalLaughlinSameSignExcitationsControl,
      physicalLaughlinMissingPlasmaScreeningControl,
      physicalLaughlinWrongPhantomNormalizationControl,
      physicalLaughlinMissingFluxInsertionControl, physicalHallEvenDenominatorControl,
      physicalLaughlin1983QuasiholeReadout]

theorem
    haldane_spherical_flux_counting_and_laughlin_plasma_screening_are_distinct_charge_routes :
    PhysicalHaldaneSphericalCountingAt
        physicalHaldane1983SphericalQuasiholeReadout ∧
      physicalHaldane1983SphericalQuasiholeReadout.sphereMonopoleFluxQuanta =
          6 ∧
        physicalHaldane1983SphericalQuasiholeReadout.sphereLowestLandauDegeneracy =
            7 ∧
          physicalHaldane1983SphericalQuasiholeReadout.fixedFieldExcitationMultiplicity =
              3 ∧
            physicalHaldane1983SphericalQuasiholeReadout.plasmaPerfectScreeningEstablished =
                false ∧
              ¬PhysicalHaldaneSphericalCountingAt
                  physicalHaldaneMissingSphericalMonopoleControl ∧
                ¬PhysicalHaldaneSphericalCountingAt
                    physicalHaldaneWrongMonopoleFluxControl ∧
                  ¬PhysicalHaldaneSphericalCountingAt
                      physicalHaldaneWrongLandauDegeneracyControl ∧
                    ¬PhysicalHaldaneSphericalCountingAt
                      physicalHaldaneWrongFixedFieldMultiplicityControl := by
  refine ⟨physical_haldane_spherical_fractional_charge_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHaldaneSphericalCountingAt,
      physicalHaldaneMissingSphericalMonopoleControl,
      physicalHaldaneWrongMonopoleFluxControl,
      physicalHaldaneWrongLandauDegeneracyControl,
      physicalHaldaneWrongFixedFieldMultiplicityControl,
      physicalHaldane1983SphericalQuasiholeReadout,
      physicalLaughlin1983QuasiholeReadout]

theorem
    arovas_berry_charge_and_exchange_statistics_require_distinct_loop_calculations :
    PhysicalArovasBerryChargeAt physicalArovas1984BerryQuasiholeReadout ∧
      physicalArovas1984BerryQuasiholeReadout.berryEncirclingPhaseOverTwoPi =
          1 ∧
        physicalArovas1984BerryQuasiholeReadout.mutualQuasiholeEncirclingPhaseOverTwoPi =
            1 / 3 ∧
          physicalArovas1984BerryQuasiholeReadout.berryExchangePhaseOverPi =
              1 / 3 ∧
            ¬PhysicalArovasBerryChargeAt
                physicalArovasMissingNormalizedBerryTransportControl ∧
              ¬PhysicalArovasBerryChargeAt
                  physicalArovasWrongElectromagneticLoopPhaseControl ∧
                ¬PhysicalArovasBerryChargeAt
                    physicalArovasMissingExchangeComparisonControl ∧
                  ¬PhysicalArovasBerryChargeAt
                    physicalArovasWrongExchangeStatisticsControl := by
  refine ⟨physical_arovas_adiabatic_fractional_charge_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalArovasBerryChargeAt,
      physicalArovasMissingNormalizedBerryTransportControl,
      physicalArovasWrongElectromagneticLoopPhaseControl,
      physicalArovasMissingExchangeComparisonControl,
      physicalArovasWrongExchangeStatisticsControl,
      physicalArovas1984BerryQuasiholeReadout,
      physicalLaughlin1983QuasiholeReadout]

theorem
    witten_cartan_chiral_charges_do_not_prove_infinite_volume_symmetry_breaking :
    PhysicalWittenCartanChiralChargeAt
        physicalWitten1982CartanChiralChargeReadout ∧
      physicalWitten1982CartanChiralChargeReadout.towerChiralCharge = 2 ∧
        physicalWitten1982CartanChiralChargeReadout.discreteChiralGroupOrder =
            6 ∧
          physicalWitten1982CartanChiralChargeReadout.chiralOrbitCount = 3 ∧
            physicalWitten1982CartanChiralChargeReadout.discreteChiralBreakingSuggested =
                true ∧
              physicalWitten1982CartanChiralChargeReadout.discreteChiralBreakingEstablished =
                  false ∧
                ¬PhysicalWittenCartanChiralChargeAt
                    physicalWittenWrongTowerChargeControl ∧
                  ¬PhysicalWittenCartanChiralChargeAt
                      physicalWittenMissingFermiTerminationControl ∧
                    ¬PhysicalWittenCartanChiralChargeAt
                        physicalWittenWrongAnomalyReducedGroupControl ∧
                      ¬PhysicalWittenCartanChiralChargeAt
                          physicalWittenChiralBreakingClaimedProvedControl ∧
                        ¬PhysicalWittenCartanChiralChargeAt
                          physicalWittenInfiniteVolumeVacuaClaimedIdentifiedControl := by
  refine ⟨physical_witten_cartan_chiral_charge_is_nonvacuous,
    rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalWittenCartanChiralChargeAt,
      physicalWittenWrongTowerChargeControl,
      physicalWittenMissingFermiTerminationControl,
      physicalWittenWrongAnomalyReducedGroupControl,
      physicalWittenChiralBreakingClaimedProvedControl,
      physicalWittenInfiniteVolumeVacuaClaimedIdentifiedControl,
      physicalWitten1982CartanChiralChargeReadout,
      physicalLaughlin1983QuasiholeReadout]

theorem
    seiberg_witten_dyonic_lattice_flux_periods_and_theta_relabeling_remain_distinct :
    PhysicalSeibergWittenBPSChargeAt
        physicalSeibergWitten1994MonopoleReadout ∧
      PhysicalSeibergWittenBPSChargeAt
          physicalSeibergWitten1994DyonReadout ∧
        physicalSeibergWitten1994MonopoleReadout.magneticCharge = 1 ∧
          physicalSeibergWitten1994MonopoleReadout.electricCharge = 0 ∧
            physicalSeibergWitten1994DyonReadout.electricCharge = -1 ∧
              physicalSeibergWitten1994MonopoleReadout.diracPairing = 1 ∧
                physicalSeibergWitten1994MonopoleReadout.physicalThetaShiftedElectricCharge =
                    1 / 2 ∧
                  physicalSeibergWitten1994MonopoleReadout.transformedPhysicalElectricCharge =
                      1 / 2 ∧
                    ¬PhysicalSeibergWittenBPSChargeAt
                        physicalSeibergWittenWrongMagneticChargeControl ∧
                      ¬PhysicalSeibergWittenBPSChargeAt
                          physicalSeibergWittenWrongDiracPairingControl ∧
                        ¬PhysicalSeibergWittenBPSChargeAt
                            physicalSeibergWittenWrongCentralChargeControl ∧
                          ¬PhysicalSeibergWittenBPSChargeAt
                              physicalSeibergWittenChargeLabelWithoutParticleControl ∧
                            ¬PhysicalSeibergWittenBPSChargeAt
                                physicalSeibergWittenMissingFluxWindingControl ∧
                              ¬PhysicalSeibergWittenBPSChargeAt
                                  physicalSeibergWittenThetaRelabelingChangesChargeControl ∧
                                ¬PhysicalSeibergWittenBPSChargeAt
                                  physicalSeibergWittenMonopoleElementaryInBothFramesControl := by
  refine ⟨physical_seiberg_witten_monopole_charge_is_nonvacuous,
    physical_seiberg_witten_dyon_charge_is_nonvacuous,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalSeibergWittenBPSChargeAt,
      physicalSeibergWittenWrongMagneticChargeControl,
      physicalSeibergWittenWrongDiracPairingControl,
      physicalSeibergWittenWrongCentralChargeControl,
      physicalSeibergWittenChargeLabelWithoutParticleControl,
      physicalSeibergWittenMissingFluxWindingControl,
      physicalSeibergWittenThetaRelabelingChangesChargeControl,
      physicalSeibergWittenMonopoleElementaryInBothFramesControl,
      physicalSeibergWitten1994DyonReadout,
      physicalSeibergWitten1994MonopoleReadout,
      physicalLaughlin1983QuasiholeReadout]

theorem
    polchinski_ramond_ramond_dirac_unit_does_not_alone_fix_individual_normalizations :
    PhysicalPolchinskiRamondRamondChargeAt
        physicalPolchinski1995RamondRamondBraneReadout ∧
      physicalPolchinski1995RamondRamondBraneReadout.braneSpatialDimension =
          2 ∧
        physicalPolchinski1995RamondRamondBraneReadout.dualBraneSpatialDimension =
            4 ∧
          physicalPolchinski1995RamondRamondBraneReadout.rrLinkingFlux = 1 ∧
            physicalPolchinski1995RamondRamondBraneReadout.normalizedRamondRamondDiracPairing =
                1 ∧
              physicalPolchinski1995RamondRamondBraneReadout.diracPairingAloneFixesIndividualRamondRamondNormalization =
                  false ∧
                ¬PhysicalPolchinskiRamondRamondChargeAt
                    physicalPolchinskiWrongMagneticDualDimensionControl ∧
                  ¬PhysicalPolchinskiRamondRamondChargeAt
                      physicalPolchinskiMissingAnnulusFactorizationControl ∧
                    ¬PhysicalPolchinskiRamondRamondChargeAt
                        physicalPolchinskiWrongLinkingFluxControl ∧
                      ¬PhysicalPolchinskiRamondRamondChargeAt
                          physicalPolchinskiNonminimalDiracQuantumControl ∧
                        ¬PhysicalPolchinskiRamondRamondChargeAt
                          physicalPolchinskiProductAloneFixesIndividualChargesControl := by
  refine ⟨physical_polchinski_ramond_ramond_brane_charge_is_nonvacuous,
    rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalPolchinskiRamondRamondChargeAt,
      physicalPolchinskiWrongMagneticDualDimensionControl,
      physicalPolchinskiMissingAnnulusFactorizationControl,
      physicalPolchinskiWrongLinkingFluxControl,
      physicalPolchinskiNonminimalDiracQuantumControl,
      physicalPolchinskiProductAloneFixesIndividualChargesControl,
      physicalPolchinski1995RamondRamondBraneReadout,
      physicalLaughlin1983QuasiholeReadout]

theorem maldacena_d3_radius_tracks_integer_self_dual_five_form_flux :
    PhysicalMaldacenaD3FiveFormChargeAt
        physicalMaldacena1997D3FiveFormChargeReadout ∧
      physicalMaldacena1997D3FiveFormChargeReadout.braneCount = 4 ∧
        physicalMaldacena1997D3FiveFormChargeReadout.fiveFormFluxUnits = 4 ∧
          physicalMaldacena1997D3FiveFormChargeReadout.stringCoupling =
              1 / 2 ∧
            physicalMaldacena1997D3FiveFormChargeReadout.harmonicCoefficientOverFourPi =
                2 ∧
              physicalMaldacena1997D3FiveFormChargeReadout.radiusFourthPowerOverFourPiAlphaPrimeSquared =
                  2 ∧
                ¬PhysicalMaldacenaD3FiveFormChargeAt
                    physicalMaldacenaWrongFiveFormFluxControl ∧
                  ¬PhysicalMaldacenaD3FiveFormChargeAt
                      physicalMaldacenaWrongSelfDualFieldRankControl ∧
                    ¬PhysicalMaldacenaD3FiveFormChargeAt
                        physicalMaldacenaMissingNearHorizonLimitControl ∧
                      ¬PhysicalMaldacenaD3FiveFormChargeAt
                        physicalMaldacenaWrongRadiusFluxRelationControl := by
  refine ⟨physical_maldacena_d3_five_form_flux_charge_is_nonvacuous,
    rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalMaldacenaD3FiveFormChargeAt,
      physicalMaldacenaWrongFiveFormFluxControl,
      physicalMaldacenaWrongSelfDualFieldRankControl,
      physicalMaldacenaMissingNearHorizonLimitControl,
      physicalMaldacenaWrongRadiusFluxRelationControl,
      physicalMaldacena1997D3FiveFormChargeReadout,
      physicalPolchinski1995RamondRamondBraneReadout,
      physicalLaughlin1983QuasiholeReadout]

theorem
    higher_form_wilson_and_thooft_charges_require_linking_topology_and_anomaly_scope :
    PhysicalGeneralizedGlobalElectricLineAt
        physicalGeneralizedGlobal2014ElectricWilsonLineReadout ∧
      PhysicalGeneralizedGlobalMagneticLineAt
          physicalGeneralizedGlobal2014MagneticTHooftLineReadout ∧
        physicalGeneralizedGlobal2014ElectricWilsonLineReadout.chargeFormDegree =
            1 ∧
          physicalGeneralizedGlobal2014ElectricWilsonLineReadout.topologicalDefectSupportDimension =
              2 ∧
            physicalGeneralizedGlobal2014ElectricWilsonLineReadout.symmetryActionExponentOverTwoPi =
                1 / 2 ∧
              physicalGeneralizedGlobal2014ElectricWilsonLineReadout.symmetryActionSign =
                  -1 ∧
                ¬PhysicalGeneralizedGlobalElectricLineAt
                    physicalGeneralizedGlobalZeroFormChargeControl ∧
                  ¬PhysicalGeneralizedGlobalElectricLineAt
                      physicalGeneralizedGlobalWrongDefectCodimensionControl ∧
                    ¬PhysicalGeneralizedGlobalElectricLineAt
                        physicalGeneralizedGlobalMissingLinkingControl ∧
                      ¬PhysicalGeneralizedGlobalElectricLineAt
                          physicalGeneralizedGlobalNontopologicalDefectControl ∧
                        ¬PhysicalGeneralizedGlobalElectricLineAt
                            physicalGeneralizedGlobalNonabelianPositiveFormControl ∧
                          ¬PhysicalGeneralizedGlobalElectricLineAt
                              physicalGeneralizedGlobalWrongWilsonLineChargeControl ∧
                            ¬PhysicalGeneralizedGlobalMagneticLineAt
                                physicalGeneralizedGlobalWrongTHooftLineChargeControl ∧
                              ¬PhysicalGeneralizedGlobalElectricLineAt
                                physicalGeneralizedGlobalBothAnomalousOneFormsGaugeableControl := by
  refine ⟨physical_generalized_global_electric_wilson_line_charge_is_nonvacuous,
    physical_generalized_global_magnetic_thooft_line_charge_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalGeneralizedGlobalElectricLineAt,
      PhysicalGeneralizedGlobalMagneticLineAt, PhysicalHigherFormChargeAt,
      physicalGeneralizedGlobalZeroFormChargeControl,
      physicalGeneralizedGlobalWrongDefectCodimensionControl,
      physicalGeneralizedGlobalMissingLinkingControl,
      physicalGeneralizedGlobalNontopologicalDefectControl,
      physicalGeneralizedGlobalNonabelianPositiveFormControl,
      physicalGeneralizedGlobalWrongWilsonLineChargeControl,
      physicalGeneralizedGlobalWrongTHooftLineChargeControl,
      physicalGeneralizedGlobalBothAnomalousOneFormsGaugeableControl,
      physicalGeneralizedGlobal2014MagneticTHooftLineReadout,
      physicalGeneralizedGlobal2014ElectricWilsonLineReadout,
      physicalLaughlin1983QuasiholeReadout]

theorem
    dynamical_matter_screens_electric_one_form_symmetry_and_attached_lines_are_not_genuine :
    PhysicalGeneralizedGlobalScreenedElectricLineAt
        physicalGeneralizedGlobal2014MatterScreenedWilsonLineReadout ∧
      PhysicalGeneralizedGlobalNongenuineLineAt
          physicalGeneralizedGlobal2014NongenuineAttachedLineReadout ∧
        physicalGeneralizedGlobal2014MatterScreenedWilsonLineReadout.matterElectricCharge =
            2 ∧
          physicalGeneralizedGlobal2014MatterScreenedWilsonLineReadout.residualElectricOneFormOrder =
              2 ∧
            physicalGeneralizedGlobal2014NongenuineAttachedLineReadout.chargedLineGenuine =
                false ∧
              ¬PhysicalGeneralizedGlobalScreenedElectricLineAt
                  physicalGeneralizedGlobalMatterFailsToScreenControl ∧
                ¬PhysicalGeneralizedGlobalScreenedElectricLineAt
                    physicalGeneralizedGlobalWrongResidualSymmetryOrderControl ∧
                  ¬PhysicalGeneralizedGlobalNongenuineLineAt
                      physicalGeneralizedGlobalAttachedLineClaimedGenuineControl ∧
                    ¬PhysicalGeneralizedGlobalNongenuineLineAt
                      physicalGeneralizedGlobalMissingAttachedSurfaceControl := by
  refine ⟨physical_generalized_global_matter_screened_charge_is_nonvacuous,
    physical_generalized_global_nongenuine_line_charge_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalGeneralizedGlobalScreenedElectricLineAt,
      PhysicalGeneralizedGlobalNongenuineLineAt,
      physicalGeneralizedGlobalMatterFailsToScreenControl,
      physicalGeneralizedGlobalWrongResidualSymmetryOrderControl,
      physicalGeneralizedGlobalAttachedLineClaimedGenuineControl,
      physicalGeneralizedGlobalMissingAttachedSurfaceControl,
      physicalGeneralizedGlobal2014MatterScreenedWilsonLineReadout,
      physicalGeneralizedGlobal2014NongenuineAttachedLineReadout,
      physicalGeneralizedGlobal2014ElectricWilsonLineReadout,
      physicalLaughlin1983QuasiholeReadout]

theorem charge_source_overclaims_remain_epistemically_open :
    physicalChargeInterpretationPossibility.TentativeAt
        physicalChargeInterpretationEstablishment
          .fractionalHallExcitationCarriesFullElectronCharge
            .laughlin1983FractionalExcitations ∧
      physicalChargeInterpretationPossibility.TentativeAt
          physicalChargeInterpretationEstablishment
            .oppositeHallExcitationsHaveTheSameCharge
              .laughlin1983FractionalExcitations ∧
        physicalChargeInterpretationPossibility.TentativeAt
            physicalChargeInterpretationEstablishment
              .plasmaScreeningAndSphericalCountingAreTheSameDerivation
                .haldane1983SphericalHierarchy ∧
          physicalChargeInterpretationPossibility.TentativeAt
              physicalChargeInterpretationEstablishment
                .wittenFiniteVolumeTowerProvesInfiniteVolumeChiralBreaking
                  .witten1982SupersymmetricIndex ∧
            physicalChargeInterpretationPossibility.TentativeAt
                physicalChargeInterpretationEstablishment
                  .chargeLatticeLabelAutomaticallySuppliesPhysicalBPSParticle
                    .seibergWitten1994ElectromagneticDuality ∧
              physicalChargeInterpretationPossibility.TentativeAt
                  physicalChargeInterpretationEstablishment
                    .thetaRelabelingChangesPhysicalElectricCharge
                      .seibergWitten1994ElectromagneticDuality ∧
                physicalChargeInterpretationPossibility.TentativeAt
                    physicalChargeInterpretationEstablishment
                      .minimalDiracProductAloneFixesIndividualRamondRamondCharges
                        .polchinski1995RamondRamondBranes ∧
                  physicalChargeInterpretationPossibility.TentativeAt
                      physicalChargeInterpretationEstablishment
                        .arbitraryRealFiveFormFluxDefinesTheD3BraneStack
                          .maldacena1997D3NearHorizonLimit ∧
                    physicalChargeInterpretationPossibility.TentativeAt
                        physicalChargeInterpretationEstablishment
                          .higherFormGlobalChargeIsAnOrdinaryParticleCharge
                            .generalizedGlobalSymmetries2014HigherFormMaxwell ∧
                      physicalChargeInterpretationPossibility.TentativeAt
                          physicalChargeInterpretationEstablishment
                            .electricAndMagneticOneFormSymmetriesCanBothBeGauged
                              .generalizedGlobalSymmetries2014HigherFormMaxwell ∧
                        physicalChargeInterpretationPossibility.TentativeAt
                            physicalChargeInterpretationEstablishment
                              .surfaceAttachedLineIsAutomaticallyGenuine
                                .generalizedGlobalSymmetries2014HigherFormMaxwell := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalChargeInterpretationPossibility,
    physicalChargeInterpretationEstablishment]

theorem
    charge_assignments_distinguish_fractional_excitations_chiral_towers_dyons_brane_fluxes_and_higher_form_lines :
    PhysicalSourceChargeAt .laughlin1983FractionalExcitations
        physicalLaughlin1983QuasiholeReadout ∧
      PhysicalHaldaneSphericalCountingAt
          physicalHaldane1983SphericalQuasiholeReadout ∧
        PhysicalArovasBerryChargeAt physicalArovas1984BerryQuasiholeReadout ∧
          PhysicalWittenCartanChiralChargeAt
              physicalWitten1982CartanChiralChargeReadout ∧
            PhysicalSeibergWittenBPSChargeAt
                physicalSeibergWitten1994MonopoleReadout ∧
              PhysicalSeibergWittenBPSChargeAt
                  physicalSeibergWitten1994DyonReadout ∧
                PhysicalPolchinskiRamondRamondChargeAt
                    physicalPolchinski1995RamondRamondBraneReadout ∧
                  PhysicalMaldacenaD3FiveFormChargeAt
                      physicalMaldacena1997D3FiveFormChargeReadout ∧
                    PhysicalGeneralizedGlobalElectricLineAt
                        physicalGeneralizedGlobal2014ElectricWilsonLineReadout ∧
                      PhysicalGeneralizedGlobalMagneticLineAt
                          physicalGeneralizedGlobal2014MagneticTHooftLineReadout ∧
                        PhysicalGeneralizedGlobalScreenedElectricLineAt
                            physicalGeneralizedGlobal2014MatterScreenedWilsonLineReadout ∧
                          PhysicalGeneralizedGlobalNongenuineLineAt
                              physicalGeneralizedGlobal2014NongenuineAttachedLineReadout ∧
                            physicalLaughlin1983QuasiholeReadout.quasiholeCharge =
                                1 / 3 ∧
                              physicalWitten1982CartanChiralChargeReadout.towerChiralCharge =
                                  2 ∧
                                physicalSeibergWitten1994MonopoleReadout.diracPairing =
                                    1 ∧
                                  physicalPolchinski1995RamondRamondBraneReadout.diracQuantum =
                                      1 ∧
                                    physicalMaldacena1997D3FiveFormChargeReadout.fiveFormFluxUnits =
                                        4 ∧
                                      physicalGeneralizedGlobal2014ElectricWilsonLineReadout.chargeFormDegree =
                                        1 := by
  obtain ⟨laughlin, _⟩ :=
    physical_laughlin_fractional_quasihole_charge_is_nonvacuous
  exact ⟨laughlin, physical_haldane_spherical_fractional_charge_is_nonvacuous,
    physical_arovas_adiabatic_fractional_charge_is_nonvacuous,
    physical_witten_cartan_chiral_charge_is_nonvacuous,
    physical_seiberg_witten_monopole_charge_is_nonvacuous,
    physical_seiberg_witten_dyon_charge_is_nonvacuous,
    physical_polchinski_ramond_ramond_brane_charge_is_nonvacuous,
    physical_maldacena_d3_five_form_flux_charge_is_nonvacuous,
    physical_generalized_global_electric_wilson_line_charge_is_nonvacuous,
    physical_generalized_global_magnetic_thooft_line_charge_is_nonvacuous,
    physical_generalized_global_matter_screened_charge_is_nonvacuous,
    physical_generalized_global_nongenuine_line_charge_is_nonvacuous,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end Countermodels

end ChargeAssignmentContext

end PhysicsLogic.Framework
