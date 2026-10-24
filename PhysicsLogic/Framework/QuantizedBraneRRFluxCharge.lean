import PhysicsLogic.Framework.Charge
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes

/-!
# Quantized Brane Ramond-Ramond Flux Charge

Polchinski 1995 and Maldacena 1997 use different calculations to identify a
brane source with a quantized Ramond-Ramond charge. Polchinski extracts an RR
source coupling from a boundary state, fixes its normalization by annulus
factorization, and obtains one minimal Dirac unit for an electric-magnetic
brane pair. Maldacena starts from the charged D3 supergravity solution and
uses the quantized self-dual five-form flux through the linking five-sphere.

This component retains only their repeated logical boundary: an admissible
brane source, an RR field strength, a linking cycle, an integer charge unit,
an inhabited functional charge assignment, and a calculation identifying the
assigned charge with the quantized flux unit. Boundary states, annuli, Hodge
duality, Dirac strings, supergravity harmonic functions, and five-sphere flux
remain paper-local derivations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe uSource uField uCycle uRegime uTheory uWorld uDerivation

/-- The common inputs selected by one quantized brane RR-charge route. -/
structure QuantizedBraneRRFluxConstraint
    (Source : Type uSource) (FieldStrength : Type uField)
    (Cycle : Type uCycle) (Regime : Type uRegime) where
  source : Source
  fieldStrength : FieldStrength
  linkingCycle : Cycle
  chargeUnits : Int
  regime : Regime

/-- The common constraint paired with one typed paper-local derivation. -/
structure QuantizedBraneRRFluxDerivationConstraint
    (Source : Type uSource) (FieldStrength : Type uField)
    (Cycle : Type uCycle) (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  fluxConstraint :
    QuantizedBraneRRFluxConstraint Source FieldStrength Cycle Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- A brane source occupying the sector measured by quantized RR flux. -/
structure QuantizedBraneRRFluxPhenomenon
    (Source : Type uSource) (FieldStrength : Type uField)
    (Cycle : Type uCycle) (Regime : Type uRegime) where
  source : Source
  fieldStrength : FieldStrength
  linkingCycle : Cycle
  chargeUnits : Int
  regime : Regime

/-!
The proof-free model retains every selected object and relation used by the
shared route. It does not store source admissibility, flux quantization,
charge assignment, or any explanatory conclusion as a proof field.
-/
structure QuantizedBraneRRFluxChargeModel
    (Source : Type uSource) (FieldStrength : Type uField)
    (Cycle : Type uCycle) (Regime : Type uRegime) where
  source : Source
  fieldStrength : FieldStrength
  linkingCycle : Cycle
  chargeUnits : Int
  regime : Regime
  chargeAssignment : ChargeAssignmentContext Source Int Regime
  chargeAt : Source -> Regime -> Int
  rrFieldStrengthSourcedBy :
    FieldStrength -> Source -> Regime -> Prop
  linkingCycleFor : Cycle -> Source -> Regime -> Prop
  rrFluxQuantizedOn :
    FieldStrength -> Cycle -> Int -> Regime -> Prop

namespace QuantizedBraneRRFluxChargeModel

variable
  {Source : Type uSource} {FieldStrength : Type uField}
  {Cycle : Type uCycle} {Regime : Type uRegime}

def selectedChargeModel
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    ChargeModel Source Int Regime :=
  model.chargeAssignment.modelAt model.chargeAt model.source model.regime

def selectedQuantizedBraneRRFluxConstraint
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    QuantizedBraneRRFluxConstraint Source FieldStrength Cycle Regime where
  source := model.source
  fieldStrength := model.fieldStrength
  linkingCycle := model.linkingCycle
  chargeUnits := model.chargeUnits
  regime := model.regime

def selectedQuantizedBraneRRFluxDerivationConstraint
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    QuantizedBraneRRFluxDerivationConstraint
      Source FieldStrength Cycle Regime Derivation where
  fluxConstraint := model.selectedQuantizedBraneRRFluxConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedQuantizedBraneRRFluxPhenomenon
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    QuantizedBraneRRFluxPhenomenon Source FieldStrength Cycle Regime where
  source := model.source
  fieldStrength := model.fieldStrength
  linkingCycle := model.linkingCycle
  chargeUnits := model.chargeUnits
  regime := model.regime

end QuantizedBraneRRFluxChargeModel

structure QuantizedBraneRRFluxChargeTheory
    (Theory : Type uTheory)
    (Source : Type uSource) (FieldStrength : Type uField)
    (Cycle : Type uCycle) (Regime : Type uRegime) where
  theory : Theory
  model : QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime

structure QuantizedBraneRRFluxChargeWorld
    (World : Type uWorld)
    (Source : Type uSource) (FieldStrength : Type uField)
    (Cycle : Type uCycle) (Regime : Type uRegime) where
  world : World
  model : QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime

inductive QuantizedBraneRRFluxChargeClaim where
  | selectedSemantics
  | braneFluxSetup
  | establishedChargeAssignment
  | fluxChargeCalculation
  | routeApplicable
  | quantizedFlux
  | exactChargeUnits
  | occupiedChargeSector
  | establishedQuantizedCharge
  | nonvacuousQuantizedCharge
deriving DecidableEq, Repr

structure QuantizedBraneRRFluxChargeInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (Source : Type uSource) (FieldStrength : Type uField)
    (Cycle : Type uCycle) (Regime : Type uRegime) where
  theoryUsesQuantizedBraneRRFluxModel :
    Theory ->
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime ->
      Prop
  quantizedBraneRRFluxModelRepresentsWorld :
    QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime ->
        QuantizedBraneRRFluxChargeClaim -> Prop
  physicalClaim :
    World ->
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime ->
        QuantizedBraneRRFluxChargeClaim -> Prop

/-- Paper-local vocabulary and exact selections for one shared route. -/
structure QuantizedBraneRRFluxChargeContext
    (Source : Type uSource) (FieldStrength : Type uField)
    (Cycle : Type uCycle) (Regime : Type uRegime) where
  selectedSource : Source
  selectedFieldStrength : FieldStrength
  selectedLinkingCycle : Cycle
  selectedChargeUnits : Int
  selectedRegime : Regime
  chargeAssignment : ChargeAssignmentContext Source Int Regime
  chargeAt : Source -> Regime -> Int
  rrFieldStrengthSourcedBy :
    FieldStrength -> Source -> Regime -> Prop
  linkingCycleFor : Cycle -> Source -> Regime -> Prop
  rrFluxQuantizedOn :
    FieldStrength -> Cycle -> Int -> Regime -> Prop

namespace QuantizedBraneRRFluxChargeContext

variable
  {Source : Type uSource} {FieldStrength : Type uField}
  {Cycle : Type uCycle} {Regime : Type uRegime}
  (context :
    QuantizedBraneRRFluxChargeContext Source FieldStrength Cycle Regime)

def calculationModel :
    QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime where
  source := context.selectedSource
  fieldStrength := context.selectedFieldStrength
  linkingCycle := context.selectedLinkingCycle
  chargeUnits := context.selectedChargeUnits
  regime := context.selectedRegime
  chargeAssignment := context.chargeAssignment
  chargeAt := context.chargeAt
  rrFieldStrengthSourcedBy := context.rrFieldStrengthSourcedBy
  linkingCycleFor := context.linkingCycleFor
  rrFluxQuantizedOn := context.rrFluxQuantizedOn

def SelectedQuantizedBraneRRFluxSemanticsAt
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    Prop :=
  model = context.calculationModel

def BraneRRFluxSetupAt
    (_context :
      QuantizedBraneRRFluxChargeContext Source FieldStrength Cycle Regime)
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    Prop :=
  model.chargeAssignment.admissibleCarrier model.source model.regime ∧
    model.rrFieldStrengthSourcedBy
      model.fieldStrength model.source model.regime ∧
    model.linkingCycleFor model.linkingCycle model.source model.regime

/-- The calculation identifies the assigned charge with quantized RR flux. -/
def FluxChargeQuantizationCalculationAt
    (_context :
      QuantizedBraneRRFluxChargeContext Source FieldStrength Cycle Regime)
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    Prop :=
  _context.BraneRRFluxSetupAt model ->
    model.rrFluxQuantizedOn
        model.fieldStrength model.linkingCycle model.chargeUnits model.regime ∧
      model.chargeAt model.source model.regime = model.chargeUnits

def SelectedQuantizedBraneRRFluxSetupAt
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    Prop :=
  context.SelectedQuantizedBraneRRFluxSemanticsAt model ∧
    context.BraneRRFluxSetupAt model

def QuantizedBraneRRFluxChargeRouteApplicableAt
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    Prop :=
  context.SelectedQuantizedBraneRRFluxSemanticsAt model ∧
    context.BraneRRFluxSetupAt model ∧
      model.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
          model.selectedChargeModel ∧
        context.FluxChargeQuantizationCalculationAt model

def EstablishedQuantizedBraneRRFluxChargeAt
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    Prop :=
  context.SelectedQuantizedBraneRRFluxSetupAt model ∧
    model.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
        model.selectedChargeModel ∧
      model.rrFluxQuantizedOn
          model.fieldStrength model.linkingCycle model.chargeUnits model.regime ∧
        model.chargeAt model.source model.regime = model.chargeUnits ∧
          model.chargeAssignment.OccupiesChargeSectorAt
            model.source model.chargeUnits model.regime

def NonvacuousQuantizedBraneRRFluxChargeAt
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    Prop :=
  context.BraneRRFluxSetupAt model ∧
    model.selectedChargeModel.NonvacuousFunctionalChargeAssignmentAt ∧
      model.rrFluxQuantizedOn
          model.fieldStrength model.linkingCycle model.chargeUnits model.regime ∧
        model.chargeAt model.source model.regime = model.chargeUnits ∧
          model.chargeAssignment.OccupiesChargeSectorAt
            model.source model.chargeUnits model.regime

def ClaimHoldsAt
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    QuantizedBraneRRFluxChargeClaim -> Prop
  | .selectedSemantics =>
      context.SelectedQuantizedBraneRRFluxSemanticsAt model
  | .braneFluxSetup => context.BraneRRFluxSetupAt model
  | .establishedChargeAssignment =>
      model.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
        model.selectedChargeModel
  | .fluxChargeCalculation =>
      context.FluxChargeQuantizationCalculationAt model
  | .routeApplicable =>
      context.QuantizedBraneRRFluxChargeRouteApplicableAt model
  | .quantizedFlux =>
      model.rrFluxQuantizedOn
        model.fieldStrength model.linkingCycle model.chargeUnits model.regime
  | .exactChargeUnits =>
      model.chargeAt model.source model.regime = model.chargeUnits
  | .occupiedChargeSector =>
      model.chargeAssignment.OccupiesChargeSectorAt
        model.source model.chargeUnits model.regime
  | .establishedQuantizedCharge =>
      context.EstablishedQuantizedBraneRRFluxChargeAt model
  | .nonvacuousQuantizedCharge =>
      context.NonvacuousQuantizedBraneRRFluxChargeAt model

/-! The ordinary explanation retains only the repeated shared route. -/
def toStructuralExplanationContext
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    StructuralExplanationContext
      (QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime)
      (QuantizedBraneRRFluxConstraint Source FieldStrength Cycle Regime)
      (QuantizedBraneRRFluxPhenomenon Source FieldStrength Cycle Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedQuantizedBraneRRFluxConstraint ∧
        regime = model.regime ∧
          context.QuantizedBraneRRFluxChargeRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedQuantizedBraneRRFluxPhenomenon ∧
        regime = model.regime ∧
          context.NonvacuousQuantizedBraneRRFluxChargeAt candidate

def DirectStructuralQuantizedBraneRRFluxChargeExplanationAt
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedQuantizedBraneRRFluxPhenomenon model.regime

/-!
The source-sensitive explanation additionally requires one typed paper-local
derivation. The derivation relation is independent of the shared endpoint.
-/
def toSourceSensitiveStructuralExplanationContext
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime)
      (QuantizedBraneRRFluxDerivationConstraint
        Source FieldStrength Cycle Regime Derivation)
      (QuantizedBraneRRFluxPhenomenon Source FieldStrength Cycle Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedQuantizedBraneRRFluxDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.QuantizedBraneRRFluxChargeRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedQuantizedBraneRRFluxPhenomenon ∧
        regime = model.regime ∧
          context.NonvacuousQuantizedBraneRRFluxChargeAt candidate

def DirectSourceStructuralQuantizedBraneRRFluxChargeExplanationAt
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedQuantizedBraneRRFluxPhenomenon model.regime

theorem applicable_route_establishes_quantized_brane_rr_flux_charge
    {model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime}
    (applicable :
      context.QuantizedBraneRRFluxChargeRouteApplicableAt model) :
    context.EstablishedQuantizedBraneRRFluxChargeAt model := by
  rcases applicable with ⟨selected, setup, assignment, calculation⟩
  have calculationAt :
      context.FluxChargeQuantizationCalculationAt model :=
    calculation
  have outputs := calculationAt setup
  have occupiedRaw :=
    model.chargeAssignment
      |>.established_assignment_occupies_selected_charge_sector assignment
  have occupied :
      model.chargeAssignment.OccupiesChargeSectorAt
        model.source (model.chargeAt model.source model.regime) model.regime := by
    simpa [QuantizedBraneRRFluxChargeModel.selectedChargeModel,
      ChargeAssignmentContext.modelAt] using occupiedRaw
  exact
    ⟨⟨selected, setup⟩, assignment, outputs.1, outputs.2,
      outputs.2 ▸ occupied⟩

theorem established_quantized_charge_exhibits_nonvacuous_route
    {model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime}
    (established :
      context.EstablishedQuantizedBraneRRFluxChargeAt model) :
    context.NonvacuousQuantizedBraneRRFluxChargeAt model := by
  exact
    ⟨established.1.2,
      model.chargeAssignment
        |>.established_assignment_exhibits_nonvacuous_functional_route
          established.2.1,
      established.2.2.1, established.2.2.2.1,
      established.2.2.2.2⟩

/-- The established endpoint visibly retains every physical route output. -/
theorem established_quantized_charge_data_are_retained
    {model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime}
    (established :
      context.EstablishedQuantizedBraneRRFluxChargeAt model) :
    context.BraneRRFluxSetupAt model ∧
      model.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
          model.selectedChargeModel ∧
        model.rrFluxQuantizedOn
            model.fieldStrength model.linkingCycle model.chargeUnits
              model.regime ∧
          model.chargeAt model.source model.regime = model.chargeUnits ∧
            model.chargeAssignment.OccupiesChargeSectorAt
              model.source model.chargeUnits model.regime :=
  ⟨established.1.2, established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2⟩

theorem applicable_route_exhibits_quantized_brane_rr_flux_phenomenon
    {model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime}
    (applicable :
      context.QuantizedBraneRRFluxChargeRouteApplicableAt model) :
    context.NonvacuousQuantizedBraneRRFluxChargeAt model :=
  context.established_quantized_charge_exhibits_nonvacuous_route
    (context.applicable_route_establishes_quantized_brane_rr_flux_charge
      applicable)

theorem applicable_route_realizes_structural_quantized_brane_rr_flux_charge_explanation
    {model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime}
    (applicable :
      context.QuantizedBraneRRFluxChargeRouteApplicableAt model) :
    context.DirectStructuralQuantizedBraneRRFluxChargeExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedQuantizedBraneRRFluxConstraint
        model.selectedQuantizedBraneRRFluxPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, route⟩
    exact
      ⟨rfl, rfl, rfl,
        context.applicable_route_exhibits_quantized_brane_rr_flux_phenomenon
          route⟩

theorem source_derivation_and_applicable_route_realize_source_structural_quantized_brane_rr_flux_charge_explanation
    {model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.QuantizedBraneRRFluxChargeRouteApplicableAt model) :
    context.DirectSourceStructuralQuantizedBraneRRFluxChargeExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedQuantizedBraneRRFluxDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedQuantizedBraneRRFluxPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _source, route⟩
    exact
      ⟨rfl, rfl, rfl,
        context.applicable_route_exhibits_quantized_brane_rr_flux_phenomenon
          route⟩

theorem source_structural_quantized_brane_rr_flux_charge_explanation_exposes_derivation
    {model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralQuantizedBraneRRFluxChargeExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

theorem source_structural_quantized_brane_rr_flux_charge_explanation_entails_ordinary_explanation
    {model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralQuantizedBraneRRFluxChargeExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralQuantizedBraneRRFluxChargeExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_quantized_brane_rr_flux_charge_explanation
        satisfied.2.2.2.2

theorem established_quantized_charge_reconstructs_complete_route
    {model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime}
    (established :
      context.EstablishedQuantizedBraneRRFluxChargeAt model) :
    context.QuantizedBraneRRFluxChargeRouteApplicableAt model := by
  refine
    ⟨established.1.1, established.1.2, established.2.1, ?_⟩
  intro _setup
  exact ⟨established.2.2.1, established.2.2.2.1⟩

theorem established_quantized_charge_realizes_every_claim
    {model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime}
    (established :
      context.EstablishedQuantizedBraneRRFluxChargeAt model) :
    forall claim, context.ClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedSemantics => exact established.1.1
  | braneFluxSetup => exact established.1.2
  | establishedChargeAssignment => exact established.2.1
  | fluxChargeCalculation =>
      intro _setup
      exact ⟨established.2.2.1, established.2.2.2.1⟩
  | routeApplicable =>
      exact context.established_quantized_charge_reconstructs_complete_route
        established
  | quantizedFlux => exact established.2.2.1
  | exactChargeUnits => exact established.2.2.2.1
  | occupiedChargeSector => exact established.2.2.2.2
  | establishedQuantizedCharge => exact established
  | nonvacuousQuantizedCharge =>
      exact context.established_quantized_charge_exhibits_nonvacuous_route
        established

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    QuantizedBraneRRFluxChargeTheory
      Theory Source FieldStrength Cycle Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    QuantizedBraneRRFluxChargeWorld
      World Source FieldStrength Cycle Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      QuantizedBraneRRFluxChargeInterpretation
        Theory World Source FieldStrength Cycle Regime) :
    TheoryModelContext
      (QuantizedBraneRRFluxChargeWorld
        World Source FieldStrength Cycle Regime)
      (QuantizedBraneRRFluxChargeTheory
        Theory Source FieldStrength Cycle Regime)
      (QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime)
      QuantizedBraneRRFluxChargeClaim Unit where
  modelOf := fun model theory =>
    theory.model = model ∧
      context.SelectedQuantizedBraneRRFluxSetupAt model ∧
        interpretation.theoryUsesQuantizedBraneRRFluxModel
          theory.theory model
  represents := fun model world _scope =>
    world.model = model ∧
      context.SelectedQuantizedBraneRRFluxSetupAt model ∧
        interpretation.quantizedBraneRRFluxModelRepresentsWorld
          model world.world
  modelEntails := fun model claim _scope =>
    context.SelectedQuantizedBraneRRFluxSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails := fun theory claim _scope =>
    interpretation.theoryClaim theory.theory theory.model claim
  trueIn := fun world claim _scope =>
    interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      QuantizedBraneRRFluxChargeInterpretation
        Theory World Source FieldStrength Cycle Regime)
    (theory : Theory) (world : World)
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (theoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (worldAt world model) ())

def TheoryModelGroundedQuantizedBraneRRFluxChargeAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      QuantizedBraneRRFluxChargeInterpretation
        Theory World Source FieldStrength Cycle Regime)
    (theory : Theory) (world : World)
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime) :
    Prop :=
  context.EstablishedQuantizedBraneRRFluxChargeAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      QuantizedBraneRRFluxChargeInterpretation
        Theory World Source FieldStrength Cycle Regime)
    (theory : Theory) (world : World)
    (model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime)
    (setup : context.SelectedQuantizedBraneRRFluxSetupAt model)
    (theoryUses :
      interpretation.theoryUsesQuantizedBraneRRFluxModel theory model)
    (represents :
      interpretation.quantizedBraneRRFluxModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUses⟩
    · intro claim modelConclusion
      exact theoryTransfer claim modelConclusion.2
  · constructor
    · exact ⟨rfl, setup, represents⟩
    · intro claim modelConclusion
      exact physicalTransfer claim modelConclusion.2

theorem established_charge_and_grounding_establish_grounded_charge
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      QuantizedBraneRRFluxChargeInterpretation
        Theory World Source FieldStrength Cycle Regime}
    {theory : Theory} {world : World}
    {model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime}
    (established :
      context.EstablishedQuantizedBraneRRFluxChargeAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedQuantizedBraneRRFluxChargeAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_charge_transfers_every_claim
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      QuantizedBraneRRFluxChargeInterpretation
        Theory World Source FieldStrength Cycle Regime}
    {theory : Theory} {world : World}
    {model :
      QuantizedBraneRRFluxChargeModel Source FieldStrength Cycle Regime}
    (grounded :
      context.TheoryModelGroundedQuantizedBraneRRFluxChargeAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (theoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (worldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1.1,
      context.established_quantized_charge_realizes_every_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (theoryAt theory model) claim ()
        modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (worldAt world model) claim ()
        modelConclusion grounded.2.2⟩

namespace Countermodels

def completeChargeAssignment : ChargeAssignmentContext Unit Int Unit :=
  ChargeAssignmentContext.ofFunction
    (fun _ _ => True) (fun _ _ => 1) () ()

def completeContext :
    QuantizedBraneRRFluxChargeContext Unit Unit Unit Unit where
  selectedSource := ()
  selectedFieldStrength := ()
  selectedLinkingCycle := ()
  selectedChargeUnits := 1
  selectedRegime := ()
  chargeAssignment := completeChargeAssignment
  chargeAt := fun _ _ => 1
  rrFieldStrengthSourcedBy := fun _ _ _ => True
  linkingCycleFor := fun _ _ _ => True
  rrFluxQuantizedOn := fun _ _ units _ => units = 1

def completeModel :
    QuantizedBraneRRFluxChargeModel Unit Unit Unit Unit :=
  completeContext.calculationModel

theorem complete_model_has_applicable_route :
    completeContext.QuantizedBraneRRFluxChargeRouteApplicableAt
      completeModel := by
  have nestedRoute :
      completeChargeAssignment.FunctionalAssignmentRouteApplicableAt
        completeModel.selectedChargeModel := by
    refine ⟨rfl, ?_, trivial⟩
    intro carrier charge regime
    constructor
    · intro carries
      exact ⟨trivial, carries.2⟩
    · intro data
      exact ⟨trivial, data.2⟩
  exact
    ⟨rfl, ⟨trivial, trivial, trivial⟩,
      completeChargeAssignment
        |>.applicable_route_establishes_functional_charge_assignment
          nestedRoute,
      fun _setup => ⟨rfl, rfl⟩⟩

theorem completed_route_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completeContext.EstablishedQuantizedBraneRRFluxChargeAt completeModel ∧
      completeContext.DirectStructuralQuantizedBraneRRFluxChargeExplanationAt
        completeModel ∧
      ¬(completeContext
        |>.DirectSourceStructuralQuantizedBraneRRFluxChargeExplanationAt
          completeModel false
            (fun derivation : Bool => derivation = true)) := by
  have applicable := complete_model_has_applicable_route
  refine
    ⟨completeContext
        |>.applicable_route_establishes_quantized_brane_rr_flux_charge
          applicable,
      completeContext
        |>.applicable_route_realizes_structural_quantized_brane_rr_flux_charge_explanation
          applicable,
      ?_⟩
  intro sourceExplanation
  have sourceRealized :=
    completeContext
      |>.source_structural_quantized_brane_rr_flux_charge_explanation_exposes_derivation
        sourceExplanation
  exact Bool.noConfusion sourceRealized

def unquantizedContext :
    QuantizedBraneRRFluxChargeContext Unit Unit Unit Unit where
  selectedSource := ()
  selectedFieldStrength := ()
  selectedLinkingCycle := ()
  selectedChargeUnits := 1
  selectedRegime := ()
  chargeAssignment := completeChargeAssignment
  chargeAt := fun _ _ => 1
  rrFieldStrengthSourcedBy := fun _ _ _ => True
  linkingCycleFor := fun _ _ _ => True
  rrFluxQuantizedOn := fun _ _ _ _ => False

def unquantizedModel :
    QuantizedBraneRRFluxChargeModel Unit Unit Unit Unit :=
  unquantizedContext.calculationModel

theorem functional_charge_assignment_and_brane_setup_do_not_supply_flux_quantization :
    unquantizedContext.BraneRRFluxSetupAt unquantizedModel ∧
      unquantizedModel.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
        unquantizedModel.selectedChargeModel ∧
      ¬unquantizedContext.QuantizedBraneRRFluxChargeRouteApplicableAt
        unquantizedModel := by
  have nestedRoute :
      completeChargeAssignment.FunctionalAssignmentRouteApplicableAt
        unquantizedModel.selectedChargeModel := by
    refine ⟨rfl, ?_, trivial⟩
    intro carrier charge regime
    constructor
    · intro carries
      exact ⟨trivial, carries.2⟩
    · intro data
      exact ⟨trivial, data.2⟩
  have assignment :=
    completeChargeAssignment
      |>.applicable_route_establishes_functional_charge_assignment nestedRoute
  refine ⟨⟨trivial, trivial, trivial⟩, assignment, ?_⟩
  intro route
  exact (route.2.2.2 route.2.1).1

theorem quantized_flux_without_admissible_source_does_not_establish_charge :
    ∃ context : QuantizedBraneRRFluxChargeContext Unit Unit Unit Unit,
      let model := context.calculationModel
      model.rrFluxQuantizedOn
          model.fieldStrength model.linkingCycle model.chargeUnits model.regime ∧
        ¬context.EstablishedQuantizedBraneRRFluxChargeAt model := by
  let inadmissibleAssignment : ChargeAssignmentContext Unit Int Unit :=
    ChargeAssignmentContext.ofFunction
      (fun _ _ => False) (fun _ _ => 1) () ()
  let context : QuantizedBraneRRFluxChargeContext Unit Unit Unit Unit :=
    { selectedSource := ()
      selectedFieldStrength := ()
      selectedLinkingCycle := ()
      selectedChargeUnits := 1
      selectedRegime := ()
      chargeAssignment := inadmissibleAssignment
      chargeAt := fun _ _ => 1
      rrFieldStrengthSourcedBy := fun _ _ _ => True
      linkingCycleFor := fun _ _ _ => True
      rrFluxQuantizedOn := fun _ _ _ _ => True }
  refine ⟨context, trivial, ?_⟩
  intro established
  exact established.1.2.1

inductive PhysicalRRFluxSource where
  | polchinski1995TypeIIBD1
  | maldacena1997TypeIIBD3Stack
deriving DecidableEq, Repr

structure PhysicalRRFluxChargeReadout where
  source : PhysicalRRFluxSource
  bulkSpacetimeDimension : Nat
  spatialBraneDimension : Nat
  worldvolumeDimension : Nat
  electricRRPotentialDegree : Nat
  electricRRFieldStrengthDegree : Nat
  magneticDualFieldStrengthDegree : Nat
  linkingSphereDimension : Nat
  braneMultiplicity : Nat
  integerFluxUnits : Nat
  quantizedChargeUnits : Nat
  worldsheetBoundaryConditionIdentifiesSource : Bool
  annulusNSNSRRBalanceRetained : Bool
  selfDualFiveForm : Bool
  sourceAdmissible : Bool
  fullNearHorizonGeometryDerivedByChargeAssignment : Bool

def physicalPolchinski1995TypeIIBD1Flux :
    PhysicalRRFluxChargeReadout where
  source := .polchinski1995TypeIIBD1
  bulkSpacetimeDimension := 10
  spatialBraneDimension := 1
  worldvolumeDimension := 2
  electricRRPotentialDegree := 2
  electricRRFieldStrengthDegree := 3
  magneticDualFieldStrengthDegree := 7
  linkingSphereDimension := 7
  braneMultiplicity := 1
  integerFluxUnits := 1
  quantizedChargeUnits := 1
  worldsheetBoundaryConditionIdentifiesSource := true
  annulusNSNSRRBalanceRetained := true
  selfDualFiveForm := false
  sourceAdmissible := true
  fullNearHorizonGeometryDerivedByChargeAssignment := false

def physicalMaldacena1997TypeIIBD3FiveFormFlux :
    PhysicalRRFluxChargeReadout where
  source := .maldacena1997TypeIIBD3Stack
  bulkSpacetimeDimension := 10
  spatialBraneDimension := 3
  worldvolumeDimension := 4
  electricRRPotentialDegree := 4
  electricRRFieldStrengthDegree := 5
  magneticDualFieldStrengthDegree := 5
  linkingSphereDimension := 5
  braneMultiplicity := 4
  integerFluxUnits := 4
  quantizedChargeUnits := 4
  worldsheetBoundaryConditionIdentifiesSource := true
  annulusNSNSRRBalanceRetained := false
  selfDualFiveForm := true
  sourceAdmissible := true
  fullNearHorizonGeometryDerivedByChargeAssignment := false

def PhysicalPolchinskiD1RRFluxChargeAt
    (readout : PhysicalRRFluxChargeReadout) : Prop :=
  readout.source = .polchinski1995TypeIIBD1 ∧
    readout.spatialBraneDimension = 1 ∧
      readout.worldvolumeDimension =
          readout.spatialBraneDimension + 1 ∧
        readout.electricRRPotentialDegree =
            readout.spatialBraneDimension + 1 ∧
          readout.electricRRFieldStrengthDegree =
              readout.electricRRPotentialDegree + 1 ∧
            readout.magneticDualFieldStrengthDegree =
                readout.bulkSpacetimeDimension -
                  readout.electricRRFieldStrengthDegree ∧
              readout.linkingSphereDimension =
                  readout.magneticDualFieldStrengthDegree ∧
                readout.integerFluxUnits = readout.braneMultiplicity ∧
                  readout.quantizedChargeUnits = readout.integerFluxUnits ∧
                    readout.worldsheetBoundaryConditionIdentifiesSource =
                        true ∧
                      readout.annulusNSNSRRBalanceRetained = true ∧
                        readout.selfDualFiveForm = false ∧
                          readout.sourceAdmissible = true ∧
                            readout.fullNearHorizonGeometryDerivedByChargeAssignment =
                              false

def PhysicalMaldacenaD3RRFluxChargeAt
    (readout : PhysicalRRFluxChargeReadout) : Prop :=
  readout.source = .maldacena1997TypeIIBD3Stack ∧
    readout.spatialBraneDimension = 3 ∧
      readout.worldvolumeDimension = 4 ∧
        readout.electricRRPotentialDegree = 4 ∧
          readout.electricRRFieldStrengthDegree = 5 ∧
            readout.magneticDualFieldStrengthDegree = 5 ∧
              readout.linkingSphereDimension = 5 ∧
                readout.selfDualFiveForm = true ∧
                  readout.braneMultiplicity > 0 ∧
                    readout.integerFluxUnits = readout.braneMultiplicity ∧
                      readout.quantizedChargeUnits =
                          readout.integerFluxUnits ∧
                        readout.sourceAdmissible = true ∧
                          readout.fullNearHorizonGeometryDerivedByChargeAssignment =
                            false

theorem physical_polchinski_d1_rr_flux_charge_is_nonvacuous :
    PhysicalPolchinskiD1RRFluxChargeAt
      physicalPolchinski1995TypeIIBD1Flux := by
  simp [PhysicalPolchinskiD1RRFluxChargeAt,
    physicalPolchinski1995TypeIIBD1Flux]

theorem physical_maldacena_d3_rr_flux_charge_is_nonvacuous :
    PhysicalMaldacenaD3RRFluxChargeAt
      physicalMaldacena1997TypeIIBD3FiveFormFlux := by
  simp [PhysicalMaldacenaD3RRFluxChargeAt,
    physicalMaldacena1997TypeIIBD3FiveFormFlux]

def physicalPolchinskiD1WrongLinkingSphere :
    PhysicalRRFluxChargeReadout :=
  { physicalPolchinski1995TypeIIBD1Flux with linkingSphereDimension := 5 }

def physicalPolchinskiD1WithoutWorldsheetSource :
    PhysicalRRFluxChargeReadout :=
  { physicalPolchinski1995TypeIIBD1Flux with
    worldsheetBoundaryConditionIdentifiesSource := false }

def physicalMaldacenaD3WrongFluxUnits :
    PhysicalRRFluxChargeReadout :=
  { physicalMaldacena1997TypeIIBD3FiveFormFlux with integerFluxUnits := 1 }

def physicalMaldacenaD3WithoutSelfDuality :
    PhysicalRRFluxChargeReadout :=
  { physicalMaldacena1997TypeIIBD3FiveFormFlux with
    selfDualFiveForm := false }

def physicalMaldacenaD3ChargeGeometryOverclaim :
    PhysicalRRFluxChargeReadout :=
  { physicalMaldacena1997TypeIIBD3FiveFormFlux with
    fullNearHorizonGeometryDerivedByChargeAssignment := true }

theorem physical_rr_fluxes_reject_wrong_form_degrees_units_and_geometry_claims :
    ¬PhysicalPolchinskiD1RRFluxChargeAt
        physicalPolchinskiD1WrongLinkingSphere ∧
      ¬PhysicalPolchinskiD1RRFluxChargeAt
        physicalPolchinskiD1WithoutWorldsheetSource ∧
        ¬PhysicalMaldacenaD3RRFluxChargeAt
          physicalMaldacenaD3WrongFluxUnits ∧
          ¬PhysicalMaldacenaD3RRFluxChargeAt
            physicalMaldacenaD3WithoutSelfDuality ∧
            ¬PhysicalMaldacenaD3RRFluxChargeAt
              physicalMaldacenaD3ChargeGeometryOverclaim := by
  simp [PhysicalPolchinskiD1RRFluxChargeAt,
    PhysicalMaldacenaD3RRFluxChargeAt,
    physicalPolchinskiD1WrongLinkingSphere,
    physicalPolchinskiD1WithoutWorldsheetSource,
    physicalMaldacenaD3WrongFluxUnits,
    physicalMaldacenaD3WithoutSelfDuality,
    physicalMaldacenaD3ChargeGeometryOverclaim,
    physicalPolchinski1995TypeIIBD1Flux,
    physicalMaldacena1997TypeIIBD3FiveFormFlux]

theorem
    rr_flux_charges_distinguish_d1_linking_forms_d3_self_duality_and_integer_stacks :
    PhysicalPolchinskiD1RRFluxChargeAt
        physicalPolchinski1995TypeIIBD1Flux ∧
      PhysicalMaldacenaD3RRFluxChargeAt
        physicalMaldacena1997TypeIIBD3FiveFormFlux ∧
        physicalPolchinski1995TypeIIBD1Flux.electricRRFieldStrengthDegree =
            3 ∧
          physicalPolchinski1995TypeIIBD1Flux.linkingSphereDimension = 7 ∧
            physicalMaldacena1997TypeIIBD3FiveFormFlux.electricRRFieldStrengthDegree =
                5 ∧
              physicalMaldacena1997TypeIIBD3FiveFormFlux.integerFluxUnits =
                  4 ∧
                ¬PhysicalPolchinskiD1RRFluxChargeAt
                  physicalPolchinskiD1WrongLinkingSphere ∧
                  ¬PhysicalMaldacenaD3RRFluxChargeAt
                    physicalMaldacenaD3WrongFluxUnits ∧
                    ¬PhysicalMaldacenaD3RRFluxChargeAt
                      physicalMaldacenaD3ChargeGeometryOverclaim := by
  simp [PhysicalPolchinskiD1RRFluxChargeAt,
    PhysicalMaldacenaD3RRFluxChargeAt,
    physicalPolchinskiD1WrongLinkingSphere,
    physicalMaldacenaD3WrongFluxUnits,
    physicalMaldacenaD3ChargeGeometryOverclaim,
    physicalPolchinski1995TypeIIBD1Flux,
    physicalMaldacena1997TypeIIBD3FiveFormFlux]

end Countermodels

end QuantizedBraneRRFluxChargeContext

end PhysicsLogic.Framework
