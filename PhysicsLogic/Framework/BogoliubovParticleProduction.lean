import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ParticleContent
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Bogoliubov Particle Production

Parker 1969 and Hawking 1975 independently use the same narrow technical
inference. An incoming state is a vacuum for selected incoming modes, a
selected outgoing mode has a Bogoliubov expansion with selected
negative-frequency mixing data, that mixing is nonzero, and a selected
outgoing occupation represents the number expectation and equals the norm of
the mixing data. A separate positivity calculation establishes positive
occupation, and a paper-local interpretation bridge identifies that positive
occupation as particle production.

An explicit composition theorem connects a completed technical route to the
mature description-relative particle-content paradigm only when a paper
supplies its actual system, two distinct applicable descriptions, and bridges
from the retained vacuum, occupation, positivity, and production facts. Modes
are not identified with particle descriptions: Parker can use two temporal
particle operators on one selected mode, while Hawking uses asymptotic in/out
descriptions.

The source-qualified physical witnesses retain Parker's canonical
normalization, opposite-momentum pair creation, finite-time particle
definition, integrated density, adiabatic and conformal scopes, together with
Hawking's collapse-dependent late wave packets, horizon normalization,
greybody-weighted Bose and Fermi occupations, rotating/charged frequency
shifts, negative horizon flux, and semiclassical endpoint limitations. They
keep heuristic interpretation separate from derivation and do not manufacture
Fock-space constructions, field-equation calculations, or quantum-gravity
proofs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uState uMode uOperator uMixing uOccupation uTheory uWorld
  uDescription uSystem uDerivation

/--
Proof-free data selected from one Bogoliubov production argument. Besides the
six physical indices, the model retains all seven proposition-valued relation
families used by the shared route.
-/
structure BogoliubovParticleProductionModel
    (State : Type uState) (Mode : Type uMode) (Operator : Type uOperator)
    (Mixing : Type uMixing) (Occupation : Type uOccupation) where
  incomingState : State
  incomingMode : Mode
  outgoingMode : Mode
  outgoingNumberOperator : Operator
  negativeFrequencyMixing : Mixing
  outgoingOccupation : Occupation
  incomingVacuumFor : State → Mode → Prop
  outgoingModeHasBogoliubovExpansionFrom :
    Mode → Mode → Mixing → Prop
  negativeFrequencyMixingNonzero : Mixing → Prop
  outgoingNumberExpectationRepresentedBy :
    State → Operator → Mode → Occupation → Prop
  outgoingOccupationEqualsMixingNorm :
    Occupation → Mixing → Prop
  outgoingOccupationPositive : Occupation → Prop
  particlesProducedInOutgoingMode :
    State → Mode → Occupation → Prop

/--
The exact vacuum and mode-mixing data used to explain one selected outgoing
particle-production result. This constraint is proof-free and does not store
vacuum, expansion, norm, positivity, or interpretation evidence.
-/
structure VacuumModeMixingConstraint
    (State : Type uState) (Mode : Type uMode) (Operator : Type uOperator)
    (Mixing : Type uMixing) (Occupation : Type uOccupation) where
  incomingState : State
  incomingMode : Mode
  outgoingMode : Mode
  outgoingNumberOperator : Operator
  negativeFrequencyMixing : Mixing
  outgoingOccupation : Occupation

/--
Proof-free source constraint for one paper-local Bogoliubov production
derivation. It retains the exact selected model, a typed derivation token, and
its proposition-valued realization relation, but neither evidence that the
derivation obtains nor a particle-production output.
-/
structure VacuumModeMixingSourceConstraint
    (State : Type uState) (Mode : Type uMode) (Operator : Type uOperator)
    (Mixing : Type uMixing) (Occupation : Type uOccupation)
    (Derivation : Type uDerivation) where
  model :
    BogoliubovParticleProductionModel
      State Mode Operator Mixing Occupation
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The situated phenomenon explained by the shared Bogoliubov route: a selected
incoming vacuum has a positive represented occupation in one outgoing mode,
with that occupation interpreted as produced outgoing particles.
-/
structure VacuumToOutgoingParticleProductionPhenomenon
    (State : Type uState) (Mode : Type uMode) (Operator : Type uOperator)
    (Occupation : Type uOccupation) where
  incomingState : State
  incomingMode : Mode
  outgoingMode : Mode
  outgoingNumberOperator : Operator
  outgoingOccupation : Occupation

structure BogoliubovParticleProductionTheory
    (Theory : Type uTheory)
    (State : Type uState) (Mode : Type uMode) (Operator : Type uOperator)
    (Mixing : Type uMixing) (Occupation : Type uOccupation) where
  theory : Theory
  model :
    BogoliubovParticleProductionModel
      State Mode Operator Mixing Occupation

structure BogoliubovParticleProductionWorld
    (World : Type uWorld)
    (State : Type uState) (Mode : Type uMode) (Operator : Type uOperator)
    (Mixing : Type uMixing) (Occupation : Type uOccupation) where
  world : World
  model :
    BogoliubovParticleProductionModel
      State Mode Operator Mixing Occupation

inductive BogoliubovParticleProductionClaim where
  | selectedBogoliubovParticleProductionSemantics
  | incomingVacuumSetup
  | modeMixingCalculation
  | nonzeroNegativeFrequencyMixing
  | numberExpectationRepresentation
  | occupationNormCalculation
  | positiveOccupationCalculation
  | positiveOutgoingOccupation
  | particleInterpretation
  | particleProduction
  | routeApplicable
  | establishedParticleProduction
deriving DecidableEq, Repr

structure BogoliubovParticleProductionInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (State : Type uState) (Mode : Type uMode) (Operator : Type uOperator)
    (Mixing : Type uMixing) (Occupation : Type uOccupation) where
  theoryUsesProductionModel :
    Theory →
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation →
        Prop
  productionModelRepresentsWorld :
    BogoliubovParticleProductionModel
      State Mode Operator Mixing Occupation →
      World → Prop
  theoryClaim :
    Theory →
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation →
        BogoliubovParticleProductionClaim → Prop
  physicalClaim :
    World →
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation →
        BogoliubovParticleProductionClaim → Prop

/--
Shared relational semantics for the repeated production inference. The exact
mode functions, coefficient calculation, and physical meaning of the selected
particles are supplied by paper-local adapters.
-/
structure BogoliubovParticleProductionContext
    (State : Type uState) (Mode : Type uMode) (Operator : Type uOperator)
    (Mixing : Type uMixing) (Occupation : Type uOccupation) where
  selectedIncomingState : State
  selectedIncomingMode : Mode
  selectedOutgoingMode : Mode
  selectedOutgoingNumberOperator : Operator
  selectedNegativeFrequencyMixing : Mixing
  selectedOutgoingOccupation : Occupation
  incomingVacuumFor : State → Mode → Prop
  outgoingModeHasBogoliubovExpansionFrom :
    Mode → Mode → Mixing → Prop
  negativeFrequencyMixingNonzero : Mixing → Prop
  outgoingNumberExpectationRepresentedBy :
    State → Operator → Mode → Occupation → Prop
  outgoingOccupationEqualsMixingNorm :
    Occupation → Mixing → Prop
  outgoingOccupationPositive : Occupation → Prop
  particlesProducedInOutgoingMode :
    State → Mode → Occupation → Prop

namespace BogoliubovParticleProductionModel

variable
  {State : Type uState} {Mode : Type uMode} {Operator : Type uOperator}
  {Mixing : Type uMixing} {Occupation : Type uOccupation}

def IncomingVacuumSetup
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.incomingVacuumFor model.incomingState model.incomingMode

def ModeMixingCalculation
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.outgoingModeHasBogoliubovExpansionFrom
    model.outgoingMode model.incomingMode model.negativeFrequencyMixing

def NonzeroMixingCalculation
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.negativeFrequencyMixingNonzero model.negativeFrequencyMixing

def NumberExpectationRepresentation
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.outgoingNumberExpectationRepresentedBy
    model.incomingState model.outgoingNumberOperator model.outgoingMode
      model.outgoingOccupation

def OccupationNormCalculation
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.outgoingOccupationEqualsMixingNorm
    model.outgoingOccupation model.negativeFrequencyMixing

def PositiveOccupationCalculation
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.NonzeroMixingCalculation →
    model.OccupationNormCalculation →
      model.outgoingOccupationPositive model.outgoingOccupation

def ParticleProductionInterpretation
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.NumberExpectationRepresentation →
    model.outgoingOccupationPositive model.outgoingOccupation →
      model.particlesProducedInOutgoingMode
        model.incomingState model.outgoingMode model.outgoingOccupation

def TechnicalRouteApplicable
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.IncomingVacuumSetup ∧
    model.ModeMixingCalculation ∧
      model.NonzeroMixingCalculation ∧
        model.NumberExpectationRepresentation ∧
          model.OccupationNormCalculation ∧
            model.PositiveOccupationCalculation ∧
              model.ParticleProductionInterpretation

/--
The complete realized particle-production result at one proof-free model.

This direct proposition is stronger than the implication-valued positivity
and interpretation contracts: it contains an actual incoming vacuum, actual
nonzero negative-frequency mixing, the represented occupation and norm
relation, positive occupation, and the produced-particle conclusion. It
retains all six selected physical indices and all seven route-used relation
families without identifying Parker's observation-time particles with
Hawking's asymptotic outgoing particles.
-/
def NonvacuousBogoliubovParticleProductionAt
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.IncomingVacuumSetup ∧
    model.ModeMixingCalculation ∧
      model.NonzeroMixingCalculation ∧
        model.NumberExpectationRepresentation ∧
          model.OccupationNormCalculation ∧
            model.outgoingOccupationPositive model.outgoingOccupation ∧
              model.particlesProducedInOutgoingMode
                model.incomingState model.outgoingMode
                  model.outgoingOccupation

/-- The exact proof-free mode-mixing constraint selected by this model. -/
def selectedVacuumModeMixingConstraint
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) :
    VacuumModeMixingConstraint State Mode Operator Mixing Occupation where
  incomingState := model.incomingState
  incomingMode := model.incomingMode
  outgoingMode := model.outgoingMode
  outgoingNumberOperator := model.outgoingNumberOperator
  negativeFrequencyMixing := model.negativeFrequencyMixing
  outgoingOccupation := model.outgoingOccupation

/-- Exact proof-free source constraint selected by a model and derivation. -/
def selectedVacuumModeMixingSourceConstraint
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    VacuumModeMixingSourceConstraint
      State Mode Operator Mixing Occupation Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact vacuum-to-outgoing-particle phenomenon selected by this model. -/
def selectedVacuumToOutgoingParticleProductionPhenomenon
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) :
    VacuumToOutgoingParticleProductionPhenomenon
      State Mode Operator Occupation where
  incomingState := model.incomingState
  incomingMode := model.incomingMode
  outgoingMode := model.outgoingMode
  outgoingNumberOperator := model.outgoingNumberOperator
  outgoingOccupation := model.outgoingOccupation

/-- Direct occurrence of the complete selected production phenomenon. -/
def SelectedVacuumToOutgoingParticleProductionPhenomenonAt
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.IncomingVacuumSetup ∧
    model.NumberExpectationRepresentation ∧
      model.outgoingOccupationPositive model.outgoingOccupation ∧
        model.particlesProducedInOutgoingMode
          model.incomingState model.outgoingMode model.outgoingOccupation

/--
Compose a completed Bogoliubov production result with explicit paper-local
particle-description semantics. Every bridge is a separate theorem hypothesis;
the technical model stores none of this interpretation as proof data.
-/
theorem nonvacuous_bogoliubov_production_with_particle_content_semantics_realizes_description_relative_particle_content
    {Description : Type uDescription} {System : Type uSystem}
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation)
    (particleContent :
      PhysicsLogic.Paradigm.ParticleContent.ParticleContentContext
        Description System State Occupation)
    (incomingDescription outgoingDescription : Description)
    (system : System)
    (production : model.NonvacuousBogoliubovParticleProductionAt)
    (distinct : incomingDescription ≠ outgoingDescription)
    (stateOfSystem :
      particleContent.stateOfSystem model.incomingState system)
    (incomingApplies :
      particleContent.descriptionAppliesTo incomingDescription system)
    (outgoingApplies :
      particleContent.descriptionAppliesTo outgoingDescription system)
    (incomingVacuumBridge :
      model.IncomingVacuumSetup →
        particleContent.vacuumAccordingTo
          incomingDescription model.incomingState)
    (occupationBridge :
      model.NumberExpectationRepresentation →
        particleContent.occupationAccordingTo
          outgoingDescription model.incomingState model.outgoingOccupation)
    (positivityBridge :
      model.outgoingOccupationPositive model.outgoingOccupation →
        particleContent.positiveOccupation model.outgoingOccupation)
    (outgoingNonvacuumBridge :
      model.particlesProducedInOutgoingMode
          model.incomingState model.outgoingMode model.outgoingOccupation →
        ¬particleContent.vacuumAccordingTo
          outgoingDescription model.incomingState) :
    particleContent.DescriptionRelativeParticleContent :=
  ⟨incomingDescription, outgoingDescription, system,
    model.incomingState, model.outgoingOccupation,
    distinct, stateOfSystem, incomingApplies, outgoingApplies,
    incomingVacuumBridge production.1,
    occupationBridge production.2.2.2.1,
    positivityBridge production.2.2.2.2.2.1,
    outgoingNonvacuumBridge production.2.2.2.2.2.2⟩

end BogoliubovParticleProductionModel

namespace BogoliubovParticleProductionContext

variable
  {State : Type uState} {Mode : Type uMode} {Operator : Type uOperator}
  {Mixing : Type uMixing} {Occupation : Type uOccupation}
  (context :
    BogoliubovParticleProductionContext
      State Mode Operator Mixing Occupation)

def modelAt
    (incomingState : State) (incomingMode outgoingMode : Mode)
    (outgoingNumberOperator : Operator)
    (negativeFrequencyMixing : Mixing)
    (outgoingOccupation : Occupation) :
    BogoliubovParticleProductionModel
      State Mode Operator Mixing Occupation :=
  {
    incomingState := incomingState
    incomingMode := incomingMode
    outgoingMode := outgoingMode
    outgoingNumberOperator := outgoingNumberOperator
    negativeFrequencyMixing := negativeFrequencyMixing
    outgoingOccupation := outgoingOccupation
    incomingVacuumFor := context.incomingVacuumFor
    outgoingModeHasBogoliubovExpansionFrom :=
      context.outgoingModeHasBogoliubovExpansionFrom
    negativeFrequencyMixingNonzero :=
      context.negativeFrequencyMixingNonzero
    outgoingNumberExpectationRepresentedBy :=
      context.outgoingNumberExpectationRepresentedBy
    outgoingOccupationEqualsMixingNorm :=
      context.outgoingOccupationEqualsMixingNorm
    outgoingOccupationPositive := context.outgoingOccupationPositive
    particlesProducedInOutgoingMode :=
      context.particlesProducedInOutgoingMode
  }

/--
The unique production model fixed by the context's six selected physical
values and seven route-defining relation families.
-/
def selectedModel :
    BogoliubovParticleProductionModel
      State Mode Operator Mixing Occupation :=
  context.modelAt context.selectedIncomingState context.selectedIncomingMode
    context.selectedOutgoingMode context.selectedOutgoingNumberOperator
      context.selectedNegativeFrequencyMixing
        context.selectedOutgoingOccupation

/--
Exact selected semantics is equality with the context-owned model, not a model
reconstructed from the candidate's own indices.
-/
def SelectedBogoliubovParticleProductionSemanticsAt
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model = context.selectedModel

def IncomingVacuumSetupAt
    (_context :
      BogoliubovParticleProductionContext
        State Mode Operator Mixing Occupation)
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.IncomingVacuumSetup

/--
The exact pre-output setup used for theory/model/world grounding. It fixes the
context-selected production model and requires its selected incoming state to
be an actual vacuum for the selected incoming mode. No mode-mixing,
occupation, positivity, or particle-production output is assumed.
-/
def SelectedBogoliubovProductionSetupAt
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  context.SelectedBogoliubovParticleProductionSemanticsAt model ∧
    context.IncomingVacuumSetupAt model

def ModeMixingCalculationAt
    (_context :
      BogoliubovParticleProductionContext
        State Mode Operator Mixing Occupation)
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.ModeMixingCalculation

def NonzeroMixingCalculationAt
    (_context :
      BogoliubovParticleProductionContext
        State Mode Operator Mixing Occupation)
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.NonzeroMixingCalculation

def NumberExpectationRepresentationAt
    (_context :
      BogoliubovParticleProductionContext
        State Mode Operator Mixing Occupation)
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.NumberExpectationRepresentation

def OccupationNormCalculationAt
    (_context :
      BogoliubovParticleProductionContext
        State Mode Operator Mixing Occupation)
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.OccupationNormCalculation

def PositiveOccupationCalculationAt
    (_context :
      BogoliubovParticleProductionContext
        State Mode Operator Mixing Occupation)
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.PositiveOccupationCalculation

def ParticleProductionInterpretationAt
    (_context :
      BogoliubovParticleProductionContext
        State Mode Operator Mixing Occupation)
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  model.ParticleProductionInterpretation

def BogoliubovParticleProductionRouteApplicableAt
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  context.SelectedBogoliubovParticleProductionSemanticsAt model ∧
    model.TechnicalRouteApplicable

def EstablishedBogoliubovParticleProductionAt
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  context.SelectedBogoliubovParticleProductionSemanticsAt model ∧
    model.NonvacuousBogoliubovParticleProductionAt

/-!
This is a structural explanation of the common mode-mixing inference, not a
shared spacetime mechanism. Parker's expansion dynamics and Hawking's
collapse and ray tracing remain paper-local. Satisfaction requires the exact
selected model and its complete vacuum, mixing, occupation, positivity, and
interpretation route.
-/
def toStructuralExplanationContext
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) :
    StructuralExplanationContext
      (BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation)
      (VacuumModeMixingConstraint
        State Mode Operator Mixing Occupation)
      (VacuumToOutgoingParticleProductionPhenomenon
        State Mode Operator Occupation)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedVacuumModeMixingConstraint ∧
        regime = () ∧
          context.BogoliubovParticleProductionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedVacuumToOutgoingParticleProductionPhenomenon ∧
        regime = () ∧
          candidate.SelectedVacuumToOutgoingParticleProductionPhenomenonAt

/-!
The source-sensitive projection retains the same selected physical route and
phenomenon, but additionally requires one realized typed paper derivation.
Parker's canonical expanding-universe calculation and Hawking's asymptotic
collapse calculation can therefore share the technical inference without
being identified as the same derivation.
-/
def toSourceStructuralExplanationContext
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation)
      (VacuumModeMixingSourceConstraint
        State Mode Operator Mixing Occupation Derivation)
      (VacuumToOutgoingParticleProductionPhenomenon
        State Mode Operator Occupation)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedVacuumModeMixingSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedVacuumModeMixingConstraint regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
The complete selected mode-mixing route structurally explains its exact
vacuum-to-outgoing-particle production phenomenon.
-/
def DirectStructuralBogoliubovParticleProductionExplanationAt
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedVacuumToOutgoingParticleProductionPhenomenon ()

/-- Source-sensitive explanation by one typed paper-local derivation. -/
def DirectSourceStructuralBogoliubovParticleProductionExplanationAt
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedVacuumToOutgoingParticleProductionPhenomenon ()

theorem established_production_iff_selected_nonvacuous_semantics
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation} :
    context.EstablishedBogoliubovParticleProductionAt model ↔
      context.SelectedBogoliubovParticleProductionSemanticsAt model ∧
        model.NonvacuousBogoliubovParticleProductionAt :=
  Iff.rfl

def claimHoldsAt
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) :
    BogoliubovParticleProductionClaim → Prop
  | .selectedBogoliubovParticleProductionSemantics =>
      context.SelectedBogoliubovParticleProductionSemanticsAt model
  | .incomingVacuumSetup =>
      context.IncomingVacuumSetupAt model
  | .modeMixingCalculation =>
      context.ModeMixingCalculationAt model
  | .nonzeroNegativeFrequencyMixing =>
      context.NonzeroMixingCalculationAt model
  | .numberExpectationRepresentation =>
      context.NumberExpectationRepresentationAt model
  | .occupationNormCalculation =>
      context.OccupationNormCalculationAt model
  | .positiveOccupationCalculation =>
      context.PositiveOccupationCalculationAt model
  | .positiveOutgoingOccupation =>
      model.outgoingOccupationPositive model.outgoingOccupation
  | .particleInterpretation =>
      context.ParticleProductionInterpretationAt model
  | .particleProduction =>
      model.particlesProducedInOutgoingMode
        model.incomingState model.outgoingMode model.outgoingOccupation
  | .routeApplicable =>
      context.BogoliubovParticleProductionRouteApplicableAt model
  | .establishedParticleProduction =>
      context.EstablishedBogoliubovParticleProductionAt model

def productionTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) :
    BogoliubovParticleProductionTheory
      Theory State Mode Operator Mixing Occupation :=
  ⟨theory, model⟩

def productionWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) :
    BogoliubovParticleProductionWorld
      World State Mode Operator Mixing Occupation :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      BogoliubovParticleProductionInterpretation
        Theory World State Mode Operator Mixing Occupation) :
    TheoryModelContext
      (BogoliubovParticleProductionWorld
        World State Mode Operator Mixing Occupation)
      (BogoliubovParticleProductionTheory
        Theory State Mode Operator Mixing Occupation)
      (BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation)
      BogoliubovParticleProductionClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedBogoliubovProductionSetupAt model ∧
        interpretation.theoryUsesProductionModel theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedBogoliubovProductionSetupAt model ∧
        interpretation.productionModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.claimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesProductionModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.productionModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      BogoliubovParticleProductionInterpretation
        Theory World State Mode Operator Mixing Occupation)
    (theory : Theory) (world : World)
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (productionTheoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (productionWorldAt world model) ())

def TheoryModelGroundedBogoliubovParticleProductionAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      BogoliubovParticleProductionInterpretation
        Theory World State Mode Operator Mixing Occupation)
    (theory : Theory) (world : World)
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation) : Prop :=
  context.EstablishedBogoliubovParticleProductionAt model ∧
    context.TheoryModelGroundingAt interpretation theory world
      model

theorem inputs_make_bogoliubov_production_route_applicable
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (selected :
      context.SelectedBogoliubovParticleProductionSemanticsAt model)
    (vacuum : context.IncomingVacuumSetupAt model)
    (mixing : context.ModeMixingCalculationAt model)
    (nonzero : context.NonzeroMixingCalculationAt model)
    (number : context.NumberExpectationRepresentationAt model)
    (norm : context.OccupationNormCalculationAt model)
    (positivity : context.PositiveOccupationCalculationAt model)
    (interpretation : context.ParticleProductionInterpretationAt model) :
    context.BogoliubovParticleProductionRouteApplicableAt model :=
  ⟨selected, vacuum, mixing, nonzero, number, norm, positivity,
    interpretation⟩

theorem applicable_route_establishes_particle_production
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (applicable :
      context.BogoliubovParticleProductionRouteApplicableAt model) :
    context.EstablishedBogoliubovParticleProductionAt model := by
  rcases applicable with
    ⟨selected, vacuum, mixing, nonzero, number, norm, positivity,
      interpretation⟩
  have positive := positivity nonzero norm
  have production := interpretation number positive
  exact
    ⟨selected, vacuum, mixing, nonzero, number, norm, positive, production⟩

/--
The complete incoming-vacuum and nonzero-mixing route is a satisfied
constraint that necessitates the selected represented outgoing-particle
phenomenon.
-/
theorem
    applicable_route_realizes_structural_bogoliubov_particle_production_explanation
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (applicable :
      context.BogoliubovParticleProductionRouteApplicableAt model) :
    context.DirectStructuralBogoliubovParticleProductionExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedVacuumModeMixingConstraint
        model.selectedVacuumToOutgoingParticleProductionPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_particle_production
        candidateRoute
    exact
      ⟨rfl, rfl, rfl, established.2.1,
        established.2.2.2.2.1, established.2.2.2.2.2.2.1,
        established.2.2.2.2.2.2.2⟩

/--
A realized paper derivation and the raw applicable route explain the selected
particle-production phenomenon without consuming an established or
nonvacuous endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_bogoliubov_particle_production_explanation
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.BogoliubovParticleProductionRouteApplicableAt model) :
    context.DirectSourceStructuralBogoliubovParticleProductionExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedVacuumModeMixingSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedVacuumToOutgoingParticleProductionPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨candidateEq, _constraintEq, _regimeEq, _sourceRealized,
        ordinarySatisfaction⟩
    subst candidate
    rcases ordinarySatisfaction.2.2.2 with
      ⟨_selected, vacuum, _mixing, nonzero, number, norm, positivity,
        interpretation⟩
    have positive := positivity nonzero norm
    have production := interpretation number positive
    exact
      ⟨rfl, rfl, rfl, vacuum, number, positive, production⟩

/-- Structural explanation exposes the complete situated phenomenon. -/
theorem structural_bogoliubov_explanation_exposes_particle_phenomenon
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (explanation :
      context.DirectStructuralBogoliubovParticleProductionExplanationAt
        model) :
    model.SelectedVacuumToOutgoingParticleProductionPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedVacuumToOutgoingParticleProductionPhenomenon ()
          explanation
  exact obtains.2.2.2

/-- A source-sensitive explanation exposes the same situated phenomenon. -/
theorem source_structural_bogoliubov_explanation_exposes_particle_phenomenon
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralBogoliubovParticleProductionExplanationAt
        model sourceDerivation derivationObtains) :
    model.SelectedVacuumToOutgoingParticleProductionPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedVacuumToOutgoingParticleProductionPhenomenon ()
        explanation
  exact obtains.2.2.2

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_bogoliubov_explanation_exposes_derivation
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralBogoliubovParticleProductionExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary
vacuum-mode-mixing explanation. The selected route and particle-production
phenomenon remain fixed; only the independently realized source derivation is
discarded.
-/
theorem
    source_structural_bogoliubov_explanation_entails_ordinary_explanation
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralBogoliubovParticleProductionExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralBogoliubovParticleProductionExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies :
      (context.toStructuralExplanationContext model).satisfies
        model model.selectedVacuumModeMixingConstraint () :=
    satisfied.2.2.2.2
  exact
    context
      |>.applicable_route_realizes_structural_bogoliubov_particle_production_explanation
        ordinarySatisfies.2.2.2

theorem established_production_exhibits_nonvacuous_bogoliubov_particle_production
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (established :
      context.EstablishedBogoliubovParticleProductionAt model) :
    model.NonvacuousBogoliubovParticleProductionAt :=
  established.2

theorem established_production_with_particle_content_semantics_realizes_description_relative_particle_content
    {Description : Type uDescription} {System : Type uSystem}
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (particleContent :
      PhysicsLogic.Paradigm.ParticleContent.ParticleContentContext
        Description System State Occupation)
    (incomingDescription outgoingDescription : Description)
    (system : System)
    (established :
      context.EstablishedBogoliubovParticleProductionAt model)
    (distinct : incomingDescription ≠ outgoingDescription)
    (stateOfSystem :
      particleContent.stateOfSystem model.incomingState system)
    (incomingApplies :
      particleContent.descriptionAppliesTo incomingDescription system)
    (outgoingApplies :
      particleContent.descriptionAppliesTo outgoingDescription system)
    (incomingVacuumBridge :
      model.IncomingVacuumSetup →
        particleContent.vacuumAccordingTo
          incomingDescription model.incomingState)
    (occupationBridge :
      model.NumberExpectationRepresentation →
        particleContent.occupationAccordingTo
          outgoingDescription model.incomingState model.outgoingOccupation)
    (positivityBridge :
      model.outgoingOccupationPositive model.outgoingOccupation →
        particleContent.positiveOccupation model.outgoingOccupation)
    (outgoingNonvacuumBridge :
      model.particlesProducedInOutgoingMode
          model.incomingState model.outgoingMode model.outgoingOccupation →
        ¬particleContent.vacuumAccordingTo
          outgoingDescription model.incomingState) :
    particleContent.DescriptionRelativeParticleContent :=
  model
    |>.nonvacuous_bogoliubov_production_with_particle_content_semantics_realizes_description_relative_particle_content
      particleContent incomingDescription outgoingDescription system
      established.2 distinct stateOfSystem incomingApplies outgoingApplies
      incomingVacuumBridge occupationBridge positivityBridge
      outgoingNonvacuumBridge

theorem established_production_and_grounding_establish_grounded_production
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      BogoliubovParticleProductionInterpretation
        Theory World State Mode Operator Mixing Occupation)
    {theory : Theory} {world : World}
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (established :
      context.EstablishedBogoliubovParticleProductionAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world
        model) :
    context.TheoryModelGroundedBogoliubovParticleProductionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem established_production_exposes_selected_semantics
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (established :
      context.EstablishedBogoliubovParticleProductionAt model) :
    context.SelectedBogoliubovParticleProductionSemanticsAt model :=
  established.1

theorem established_production_exposes_route_applicability
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (established :
      context.EstablishedBogoliubovParticleProductionAt model) :
    context.BogoliubovParticleProductionRouteApplicableAt model := by
  exact
    ⟨established.1,
      established.2.1,
      established.2.2.1,
      established.2.2.2.1,
      established.2.2.2.2.1,
      established.2.2.2.2.2.1,
      (fun _nonzero _norm => established.2.2.2.2.2.2.1),
      (fun _number _positive => established.2.2.2.2.2.2.2)⟩

/--
The output-led established endpoint reconstructs the complete mode-mixing
route and hence the same route-bounded structural explanation.
-/
theorem established_production_realizes_structural_bogoliubov_explanation
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (established :
      context.EstablishedBogoliubovParticleProductionAt model) :
    context.DirectStructuralBogoliubovParticleProductionExplanationAt
      model :=
  context
    |>.applicable_route_realizes_structural_bogoliubov_particle_production_explanation
      (context.established_production_exposes_route_applicability established)

theorem established_production_exposes_selected_setup
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (established :
      context.EstablishedBogoliubovParticleProductionAt model) :
    context.SelectedBogoliubovProductionSetupAt model :=
  ⟨established.1, established.2.1⟩

theorem established_production_exposes_coefficient_and_occupation
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (established :
      context.EstablishedBogoliubovParticleProductionAt model) :
    context.ModeMixingCalculationAt model ∧
      context.NonzeroMixingCalculationAt model ∧
        context.NumberExpectationRepresentationAt model ∧
          context.OccupationNormCalculationAt model ∧
            model.outgoingOccupationPositive model.outgoingOccupation := by
  exact
    ⟨established.2.2.1,
      established.2.2.2.1,
      established.2.2.2.2.1,
      established.2.2.2.2.2.1,
      established.2.2.2.2.2.2.1⟩

theorem established_production_exposes_particle_production
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (established :
      context.EstablishedBogoliubovParticleProductionAt model) :
    model.particlesProducedInOutgoingMode
      model.incomingState model.outgoingMode model.outgoingOccupation :=
  established.2.2.2.2.2.2.2

theorem established_production_realizes_every_shared_claim
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (established :
      context.EstablishedBogoliubovParticleProductionAt model) :
    ∀ claim, context.claimHoldsAt model claim := by
  intro claim
  have route :=
    context.established_production_exposes_route_applicability established
  cases claim with
  | selectedBogoliubovParticleProductionSemantics => exact established.1
  | incomingVacuumSetup => exact established.2.1
  | modeMixingCalculation => exact established.2.2.1
  | nonzeroNegativeFrequencyMixing => exact established.2.2.2.1
  | numberExpectationRepresentation => exact established.2.2.2.2.1
  | occupationNormCalculation => exact established.2.2.2.2.2.1
  | positiveOccupationCalculation => exact route.2.2.2.2.2.2.1
  | positiveOutgoingOccupation => exact established.2.2.2.2.2.2.1
  | particleInterpretation => exact route.2.2.2.2.2.2.2
  | particleProduction => exact established.2.2.2.2.2.2.2
  | routeApplicable => exact route
  | establishedParticleProduction => exact established

/--
An exactly selected particle-production model with an inhabited incoming
vacuum can be connected to its paper-local theory and represented spacetime
before any mode-mixing, occupation, positivity, or particle-production output
is supplied.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      BogoliubovParticleProductionInterpretation
        Theory World State Mode Operator Mixing Occupation)
    (theory : Theory) (world : World)
    (model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation)
    (selectedSetup :
      context.SelectedBogoliubovProductionSetupAt model)
    (theoryUses :
      interpretation.theoryUsesProductionModel theory model)
    (represents :
      interpretation.productionModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (productionTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (productionWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      BogoliubovParticleProductionInterpretation
        Theory World State Mode Operator Mixing Occupation}
    {theory : Theory} {world : World}
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedBogoliubovProductionSetupAt model :=
  grounding.1.1.2.1

theorem grounded_production_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      BogoliubovParticleProductionInterpretation
        Theory World State Mode Operator Mixing Occupation)
    {theory : Theory} {world : World}
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (grounded :
      context.TheoryModelGroundedBogoliubovParticleProductionAt
        interpretation theory world model) :
    context.BogoliubovParticleProductionRouteApplicableAt model :=
  context.established_production_exposes_route_applicability grounded.1

theorem grounded_production_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      BogoliubovParticleProductionInterpretation
        Theory World State Mode Operator Mixing Occupation)
    {theory : Theory} {world : World}
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (grounded :
      context.TheoryModelGroundedBogoliubovParticleProductionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world
      model :=
  grounded.2

theorem grounded_production_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      BogoliubovParticleProductionInterpretation
        Theory World State Mode Operator Mixing Occupation)
    {theory : Theory} {world : World}
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (grounded :
      context.TheoryModelGroundedBogoliubovParticleProductionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (productionTheoryAt theory model)
          claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (productionWorldAt world model)
          claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    context.established_production_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

theorem mode_expansion_without_nonzero_mixing_does_not_establish_production
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (vacuum : context.IncomingVacuumSetupAt model)
    (expansion : context.ModeMixingCalculationAt model)
    (zeroMixing : ¬context.NonzeroMixingCalculationAt model) :
    context.IncomingVacuumSetupAt model ∧
      context.ModeMixingCalculationAt model ∧
        ¬context.EstablishedBogoliubovParticleProductionAt model := by
  refine ⟨vacuum, expansion, ?_⟩
  intro established
  exact zeroMixing established.2.2.2.1

theorem mixing_norm_without_expectation_representation_does_not_establish_route
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (nonzero : context.NonzeroMixingCalculationAt model)
    (norm : context.OccupationNormCalculationAt model)
    (notRepresented :
      ¬context.NumberExpectationRepresentationAt model) :
    context.NonzeroMixingCalculationAt model ∧
      context.OccupationNormCalculationAt model ∧
        ¬context.BogoliubovParticleProductionRouteApplicableAt model := by
  refine ⟨nonzero, norm, ?_⟩
  intro route
  exact notRepresented route.2.2.2.2.1

theorem nonzero_mixing_and_norm_relation_do_not_supply_positive_occupation
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (nonzero : context.NonzeroMixingCalculationAt model)
    (norm : context.OccupationNormCalculationAt model)
    (notPositive :
      ¬model.outgoingOccupationPositive model.outgoingOccupation) :
    ¬context.PositiveOccupationCalculationAt model := by
  intro calculation
  exact notPositive (calculation nonzero norm)

theorem nonzero_mixing_without_particle_interpretation_does_not_fix_meaning
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (nonzero : context.NonzeroMixingCalculationAt model)
    (number : context.NumberExpectationRepresentationAt model)
    (positive :
      model.outgoingOccupationPositive model.outgoingOccupation)
    (notProduced :
      ¬model.particlesProducedInOutgoingMode
        model.incomingState model.outgoingMode model.outgoingOccupation) :
    context.NonzeroMixingCalculationAt model ∧
      ¬context.ParticleProductionInterpretationAt model := by
  refine ⟨nonzero, ?_⟩
  intro interpretation
  exact notProduced (interpretation number positive)

theorem completed_production_does_not_supply_theory_model_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      BogoliubovParticleProductionInterpretation
        Theory World State Mode Operator Mixing Occupation)
    {theory : Theory} {world : World}
    {model :
      BogoliubovParticleProductionModel
        State Mode Operator Mixing Occupation}
    (production :
      context.EstablishedBogoliubovParticleProductionAt model)
    (noGrounding :
      ¬context.TheoryModelGroundingAt
        interpretation theory world model) :
    ¬(context.EstablishedBogoliubovParticleProductionAt
          model →
        context.TheoryModelGroundingAt
          interpretation theory world model) := by
  intro implication
  exact noGrounding (implication production)

def claimsDeclaredWithoutProduction :
    BogoliubovParticleProductionContext Unit Unit Unit Unit Unit where
  selectedIncomingState := ()
  selectedIncomingMode := ()
  selectedOutgoingMode := ()
  selectedOutgoingNumberOperator := ()
  selectedNegativeFrequencyMixing := ()
  selectedOutgoingOccupation := ()
  incomingVacuumFor := fun _ _ => False
  outgoingModeHasBogoliubovExpansionFrom := fun _ _ _ => True
  negativeFrequencyMixingNonzero := fun _ => True
  outgoingNumberExpectationRepresentedBy := fun _ _ _ _ => True
  outgoingOccupationEqualsMixingNorm := fun _ _ => True
  outgoingOccupationPositive := fun _ => True
  particlesProducedInOutgoingMode := fun _ _ _ => True

def allProductionClaimsDeclaredTrue :
    BogoliubovParticleProductionInterpretation
      Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesProductionModel := fun _ _ => True
  productionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def claimsDeclaredWithoutProductionModel :
    BogoliubovParticleProductionModel Unit Unit Unit Unit Unit :=
  claimsDeclaredWithoutProduction.selectedModel

def claimsDeclaredWithVacuumWithoutMixing :
    BogoliubovParticleProductionContext Unit Unit Unit Unit Unit :=
  { claimsDeclaredWithoutProduction with
      incomingVacuumFor := fun _ _ => True
      outgoingModeHasBogoliubovExpansionFrom := fun _ _ _ => False }

def claimsDeclaredWithVacuumWithoutMixingModel :
    BogoliubovParticleProductionModel Unit Unit Unit Unit Unit :=
  claimsDeclaredWithVacuumWithoutMixing.selectedModel

def selectedSetupWithoutModeMixing :
    claimsDeclaredWithVacuumWithoutMixing.SelectedBogoliubovProductionSetupAt
      claimsDeclaredWithVacuumWithoutMixingModel :=
  ⟨rfl, trivial⟩

def declaredClaimsGroundingWithoutTechnicalRoute :
    claimsDeclaredWithVacuumWithoutMixing.TheoryModelGroundingAt
      allProductionClaimsDeclaredTrue () ()
        claimsDeclaredWithVacuumWithoutMixingModel := by
  apply
    claimsDeclaredWithVacuumWithoutMixing
      |>.theory_model_inputs_establish_grounding
      allProductionClaimsDeclaredTrue () ()
        claimsDeclaredWithVacuumWithoutMixingModel
  · exact selectedSetupWithoutModeMixing
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_technical_route :
    claimsDeclaredWithVacuumWithoutMixing.TheoryModelGroundingAt
        allProductionClaimsDeclaredTrue () ()
          claimsDeclaredWithVacuumWithoutMixingModel ∧
      ¬(claimsDeclaredWithVacuumWithoutMixing
        |>.BogoliubovParticleProductionRouteApplicableAt
          claimsDeclaredWithVacuumWithoutMixingModel) := by
  refine ⟨declaredClaimsGroundingWithoutTechnicalRoute, ?_⟩
  intro applicable
  exact applicable.2.2.1

theorem
    exact_selection_without_incoming_vacuum_cannot_ground_model :
    claimsDeclaredWithoutProduction.SelectedBogoliubovParticleProductionSemanticsAt
        claimsDeclaredWithoutProductionModel ∧
      ¬claimsDeclaredWithoutProduction.TheoryModelGroundingAt
        allProductionClaimsDeclaredTrue () ()
          claimsDeclaredWithoutProductionModel := by
  constructor
  · rfl
  · intro grounding
    exact
      (claimsDeclaredWithoutProduction
        |>.theory_model_grounding_exposes_selected_setup grounding).2

theorem
    inhabited_incoming_vacuum_setup_can_be_grounded_without_particle_production_outputs :
    claimsDeclaredWithVacuumWithoutMixing.SelectedBogoliubovProductionSetupAt
        claimsDeclaredWithVacuumWithoutMixingModel ∧
      claimsDeclaredWithVacuumWithoutMixing.TheoryModelGroundingAt
          allProductionClaimsDeclaredTrue () ()
            claimsDeclaredWithVacuumWithoutMixingModel ∧
        ¬(claimsDeclaredWithVacuumWithoutMixing
          |>.BogoliubovParticleProductionRouteApplicableAt
            claimsDeclaredWithVacuumWithoutMixingModel) ∧
          ¬(claimsDeclaredWithVacuumWithoutMixingModel
            |>.NonvacuousBogoliubovParticleProductionAt) := by
  refine
    ⟨selectedSetupWithoutModeMixing,
      declaredClaimsGroundingWithoutTechnicalRoute,
      theory_model_grounding_does_not_supply_technical_route.2, ?_⟩
  intro direct
  exact direct.2.1

/--
An incoming vacuum, represented positive outgoing occupation, and declared
outgoing particles can all obtain while the selected outgoing mode has no
Bogoliubov expansion from the incoming mode. The terminal phenomenon does not
therefore reconstruct its mode-mixing explanation.
-/
theorem
    particle_production_phenomenon_without_mode_mixing_has_no_structural_explanation :
    (claimsDeclaredWithVacuumWithoutMixing
      |>.toStructuralExplanationContext
        claimsDeclaredWithVacuumWithoutMixingModel
      |>.phenomenonObtains
        claimsDeclaredWithVacuumWithoutMixingModel
        (claimsDeclaredWithVacuumWithoutMixingModel
          |>.selectedVacuumToOutgoingParticleProductionPhenomenon)
        ()) ∧
      ¬(claimsDeclaredWithVacuumWithoutMixing
        |>.BogoliubovParticleProductionRouteApplicableAt
          claimsDeclaredWithVacuumWithoutMixingModel) ∧
        ¬(claimsDeclaredWithVacuumWithoutMixing
          |>.DirectStructuralBogoliubovParticleProductionExplanationAt
            claimsDeclaredWithVacuumWithoutMixingModel) := by
  have phenomenon :
      (claimsDeclaredWithVacuumWithoutMixing
        |>.toStructuralExplanationContext
          claimsDeclaredWithVacuumWithoutMixingModel
        |>.phenomenonObtains
          claimsDeclaredWithVacuumWithoutMixingModel
          (claimsDeclaredWithVacuumWithoutMixingModel
            |>.selectedVacuumToOutgoingParticleProductionPhenomenon)
          ()) := by
    exact ⟨rfl, rfl, rfl, trivial, trivial, trivial, trivial⟩
  have noRoute :
      ¬(claimsDeclaredWithVacuumWithoutMixing
        |>.BogoliubovParticleProductionRouteApplicableAt
          claimsDeclaredWithVacuumWithoutMixingModel) :=
    theory_model_grounding_does_not_supply_technical_route.2
  have noExplanation :
      ¬(claimsDeclaredWithVacuumWithoutMixing
        |>.DirectStructuralBogoliubovParticleProductionExplanationAt
          claimsDeclaredWithVacuumWithoutMixingModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    exact noRoute satisfies.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

theorem theory_and_world_claims_do_not_reconstruct_the_technical_route :
    let context := claimsDeclaredWithVacuumWithoutMixing
    let interpretation := allProductionClaimsDeclaredTrue
    let model := context.selectedModel
    let theory := productionTheoryAt () model
    let world := productionWorldAt () model
    (∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          theory claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          world claim ()) ∧
      ¬context.BogoliubovParticleProductionRouteApplicableAt
        model := by
  dsimp [
    claimsDeclaredWithoutProduction,
    allProductionClaimsDeclaredTrue]
  constructor
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro route
    exact route.2.2.1

/--
A finite witness of the Parker-Hawking shared route: the selected state is an
incoming vacuum, the selected mixing datum is nonzero, its represented
occupation is positive, and that occupation has the paper-local production
meaning.
-/
def selectedSemanticsContext :
    BogoliubovParticleProductionContext Bool Bool Bool Bool Bool where
  selectedIncomingState := false
  selectedIncomingMode := false
  selectedOutgoingMode := false
  selectedOutgoingNumberOperator := false
  selectedNegativeFrequencyMixing := true
  selectedOutgoingOccupation := true
  incomingVacuumFor := fun state mode => state = false ∧ mode = false
  outgoingModeHasBogoliubovExpansionFrom := fun outgoing incoming mixing =>
    outgoing = false ∧ incoming = false ∧ mixing = true
  negativeFrequencyMixingNonzero := fun mixing => mixing = true
  outgoingNumberExpectationRepresentedBy :=
    fun state numberOperator outgoing occupation =>
      state = false ∧ numberOperator = false ∧ outgoing = false ∧
        occupation = true
  outgoingOccupationEqualsMixingNorm := fun occupation mixing =>
    occupation = true ∧ mixing = true
  outgoingOccupationPositive := fun occupation => occupation = true
  particlesProducedInOutgoingMode := fun state outgoing occupation =>
    state = false ∧ outgoing = false ∧ occupation = true

def selectedSemanticsModel :
    BogoliubovParticleProductionModel Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

/--
An independently supplied particle-content context can retain two applicable
descriptions and positive occupation while assigning vacuum status under both
descriptions. The completed technical route therefore cannot manufacture
description-relative particle content without the explicit semantic bridges.
-/
def invariantVacuumParticleContent :
    PhysicsLogic.Paradigm.ParticleContent.ParticleContentContext
      Bool Unit Bool Bool where
  stateOfSystem := fun state _system => state = false
  descriptionAppliesTo := fun _description _system => True
  vacuumAccordingTo := fun _description _state => True
  occupationAccordingTo := fun description state occupation =>
    description = true ∧ state = false ∧ occupation = true
  positiveOccupation := fun occupation => occupation = true

theorem completed_technical_production_and_positive_content_do_not_supply_description_relative_particle_content :
    selectedSemanticsContext.EstablishedBogoliubovParticleProductionAt
        selectedSemanticsModel ∧
      false ≠ true ∧
        invariantVacuumParticleContent.stateOfSystem false () ∧
          invariantVacuumParticleContent.descriptionAppliesTo false () ∧
            invariantVacuumParticleContent.descriptionAppliesTo true () ∧
                invariantVacuumParticleContent.occupationAccordingTo
                  true false true ∧
                invariantVacuumParticleContent.positiveOccupation true ∧
                  ¬(invariantVacuumParticleContent
                    |>.DescriptionRelativeParticleContent) := by
  have established :
      selectedSemanticsContext.EstablishedBogoliubovParticleProductionAt
        selectedSemanticsModel := by
    simp [
      BogoliubovParticleProductionContext.EstablishedBogoliubovParticleProductionAt,
      BogoliubovParticleProductionContext.SelectedBogoliubovParticleProductionSemanticsAt,
      BogoliubovParticleProductionModel.NonvacuousBogoliubovParticleProductionAt,
      BogoliubovParticleProductionModel.IncomingVacuumSetup,
      BogoliubovParticleProductionModel.ModeMixingCalculation,
      BogoliubovParticleProductionModel.NonzeroMixingCalculation,
      BogoliubovParticleProductionModel.NumberExpectationRepresentation,
      BogoliubovParticleProductionModel.OccupationNormCalculation,
      selectedSemanticsModel, selectedModel, selectedSemanticsContext, modelAt]
  refine
    ⟨established,
      by decide, rfl, trivial, trivial, ⟨rfl, rfl, rfl⟩, rfl, ?_⟩
  rintro
    ⟨_first, _second, _system, _state, _occupation, _distinct,
      _stateOf, _firstApplies, _secondApplies, _firstVacuum,
      _occupationAssigned, _positive, secondNonvacuum⟩
  exact secondNonvacuum trivial

def changedIncomingStateModel :
    BogoliubovParticleProductionModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with incomingState := true }

def changedIncomingModeModel :
    BogoliubovParticleProductionModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with incomingMode := true }

def changedOutgoingModeModel :
    BogoliubovParticleProductionModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with outgoingMode := true }

def changedOutgoingNumberOperatorModel :
    BogoliubovParticleProductionModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with outgoingNumberOperator := true }

def changedNegativeFrequencyMixingModel :
    BogoliubovParticleProductionModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with negativeFrequencyMixing := false }

def changedOutgoingOccupationModel :
    BogoliubovParticleProductionModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with outgoingOccupation := false }

def changedIncomingVacuumModel :
    BogoliubovParticleProductionModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with incomingVacuumFor := fun _ _ => False }

def changedModeExpansionModel :
    BogoliubovParticleProductionModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    outgoingModeHasBogoliubovExpansionFrom := fun _ _ _ => False
  }

def changedNonzeroMixingModel :
    BogoliubovParticleProductionModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    negativeFrequencyMixingNonzero := fun _ => False
  }

def changedNumberExpectationModel :
    BogoliubovParticleProductionModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    outgoingNumberExpectationRepresentedBy := fun _ _ _ _ => False
  }

def changedOccupationNormModel :
    BogoliubovParticleProductionModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    outgoingOccupationEqualsMixingNorm := fun _ _ => False
  }

def changedPositiveOccupationModel :
    BogoliubovParticleProductionModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    outgoingOccupationPositive := fun _ => False
  }

def changedParticleProductionModel :
    BogoliubovParticleProductionModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    particlesProducedInOutgoingMode := fun _ _ _ => False
  }

theorem selected_semantics_model_has_nonvacuous_bogoliubov_production_route :
    selectedSemanticsContext.EstablishedBogoliubovParticleProductionAt
        selectedSemanticsModel ∧
      selectedSemanticsModel.negativeFrequencyMixing = true ∧
      selectedSemanticsModel.outgoingOccupation = true := by
  simp [
    BogoliubovParticleProductionContext.EstablishedBogoliubovParticleProductionAt,
    BogoliubovParticleProductionContext.SelectedBogoliubovParticleProductionSemanticsAt,
    BogoliubovParticleProductionModel.NonvacuousBogoliubovParticleProductionAt,
    BogoliubovParticleProductionModel.IncomingVacuumSetup,
    BogoliubovParticleProductionModel.ModeMixingCalculation,
    BogoliubovParticleProductionModel.NonzeroMixingCalculation,
    BogoliubovParticleProductionModel.NumberExpectationRepresentation,
    BogoliubovParticleProductionModel.OccupationNormCalculation,
    selectedSemanticsModel, selectedModel, selectedSemanticsContext, modelAt]

theorem
    selected_semantics_model_exhibits_nonvacuous_bogoliubov_particle_production :
    selectedSemanticsModel.NonvacuousBogoliubovParticleProductionAt :=
  selectedSemanticsContext
    |>.established_production_exhibits_nonvacuous_bogoliubov_particle_production
      selected_semantics_model_has_nonvacuous_bogoliubov_production_route.1

/--
A completed selected mode-mixing route, its ordinary structural explanation,
and the entire particle-production phenomenon do not manufacture a
paper-local derivation.
-/
theorem
    complete_bogoliubov_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    selectedSemanticsContext.EstablishedBogoliubovParticleProductionAt
        selectedSemanticsModel ∧
      selectedSemanticsContext.BogoliubovParticleProductionRouteApplicableAt
          selectedSemanticsModel ∧
        (selectedSemanticsContext
          |>.DirectStructuralBogoliubovParticleProductionExplanationAt
            selectedSemanticsModel) ∧
          ((selectedSemanticsContext.toSourceStructuralExplanationContext
              selectedSemanticsModel () (fun _ : Unit => False))
            |>.phenomenonObtains selectedSemanticsModel
              (selectedSemanticsModel
                |>.selectedVacuumToOutgoingParticleProductionPhenomenon)
              ()) ∧
            ¬(selectedSemanticsContext
              |>.DirectSourceStructuralBogoliubovParticleProductionExplanationAt
                selectedSemanticsModel () (fun _ : Unit => False)) := by
  have established :=
    selected_semantics_model_has_nonvacuous_bogoliubov_production_route.1
  have route :=
    selectedSemanticsContext
      |>.established_production_exposes_route_applicability established
  have ordinary :=
    selectedSemanticsContext
      |>.applicable_route_realizes_structural_bogoliubov_particle_production_explanation
        route
  have phenomenon :
      (selectedSemanticsContext.toSourceStructuralExplanationContext
          selectedSemanticsModel () (fun _ : Unit => False))
        |>.phenomenonObtains selectedSemanticsModel
          (selectedSemanticsModel
            |>.selectedVacuumToOutgoingParticleProductionPhenomenon)
          () :=
    ⟨rfl, rfl, rfl, established.2.1,
      established.2.2.2.2.1, established.2.2.2.2.2.2.1,
      established.2.2.2.2.2.2.2⟩
  refine ⟨established, route, ordinary, phenomenon, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

theorem all_six_selected_bogoliubov_indices_are_semantically_active :
    (selectedSemanticsContext.IncomingVacuumSetupAt selectedSemanticsModel ∧
      (¬selectedSemanticsContext.IncomingVacuumSetupAt
        changedIncomingStateModel) ∧
      ¬selectedSemanticsContext.IncomingVacuumSetupAt
        changedIncomingModeModel) ∧
    (selectedSemanticsContext.ModeMixingCalculationAt selectedSemanticsModel ∧
      ¬selectedSemanticsContext.ModeMixingCalculationAt
        changedOutgoingModeModel) ∧
    (selectedSemanticsContext.NumberExpectationRepresentationAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.NumberExpectationRepresentationAt
        changedOutgoingNumberOperatorModel) ∧
    (selectedSemanticsContext.NonzeroMixingCalculationAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.NonzeroMixingCalculationAt
        changedNegativeFrequencyMixingModel) ∧
    (selectedSemanticsModel.outgoingOccupationPositive
        selectedSemanticsModel.outgoingOccupation ∧
      ¬changedOutgoingOccupationModel.outgoingOccupationPositive
        changedOutgoingOccupationModel.outgoingOccupation) := by
  simp [
    BogoliubovParticleProductionContext.IncomingVacuumSetupAt,
    BogoliubovParticleProductionContext.ModeMixingCalculationAt,
    BogoliubovParticleProductionContext.NumberExpectationRepresentationAt,
    BogoliubovParticleProductionContext.NonzeroMixingCalculationAt,
    BogoliubovParticleProductionModel.IncomingVacuumSetup,
    BogoliubovParticleProductionModel.ModeMixingCalculation,
    BogoliubovParticleProductionModel.NumberExpectationRepresentation,
    BogoliubovParticleProductionModel.NonzeroMixingCalculation,
    changedIncomingStateModel, changedIncomingModeModel,
    changedOutgoingModeModel, changedOutgoingNumberOperatorModel,
    changedNegativeFrequencyMixingModel, changedOutgoingOccupationModel,
    selectedSemanticsModel, selectedModel, selectedSemanticsContext, modelAt]

theorem
    all_six_selected_bogoliubov_indices_directly_change_nonvacuous_particle_production :
    selectedSemanticsModel.NonvacuousBogoliubovParticleProductionAt ∧
      (¬changedIncomingStateModel.NonvacuousBogoliubovParticleProductionAt) ∧
      (¬changedIncomingModeModel.NonvacuousBogoliubovParticleProductionAt) ∧
      (¬changedOutgoingModeModel.NonvacuousBogoliubovParticleProductionAt) ∧
      (¬changedOutgoingNumberOperatorModel.NonvacuousBogoliubovParticleProductionAt) ∧
      (¬changedNegativeFrequencyMixingModel.NonvacuousBogoliubovParticleProductionAt) ∧
      ¬changedOutgoingOccupationModel.NonvacuousBogoliubovParticleProductionAt := by
  simp [
    BogoliubovParticleProductionModel.NonvacuousBogoliubovParticleProductionAt,
    BogoliubovParticleProductionModel.IncomingVacuumSetup,
    BogoliubovParticleProductionModel.ModeMixingCalculation,
    BogoliubovParticleProductionModel.NonzeroMixingCalculation,
    BogoliubovParticleProductionModel.NumberExpectationRepresentation,
    BogoliubovParticleProductionModel.OccupationNormCalculation,
    changedIncomingStateModel, changedIncomingModeModel,
    changedOutgoingModeModel, changedOutgoingNumberOperatorModel,
    changedNegativeFrequencyMixingModel, changedOutgoingOccupationModel,
    selectedSemanticsModel, selectedModel, selectedSemanticsContext, modelAt]

theorem all_seven_bogoliubov_relations_change_route_used_semantics :
    (selectedSemanticsContext.IncomingVacuumSetupAt selectedSemanticsModel ∧
      ¬selectedSemanticsContext.IncomingVacuumSetupAt
        changedIncomingVacuumModel) ∧
    (selectedSemanticsContext.ModeMixingCalculationAt selectedSemanticsModel ∧
      ¬selectedSemanticsContext.ModeMixingCalculationAt
        changedModeExpansionModel) ∧
    (selectedSemanticsContext.NonzeroMixingCalculationAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.NonzeroMixingCalculationAt
        changedNonzeroMixingModel) ∧
    (selectedSemanticsContext.NumberExpectationRepresentationAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.NumberExpectationRepresentationAt
        changedNumberExpectationModel) ∧
    (selectedSemanticsContext.OccupationNormCalculationAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.OccupationNormCalculationAt
        changedOccupationNormModel) ∧
    (selectedSemanticsModel.outgoingOccupationPositive
        selectedSemanticsModel.outgoingOccupation ∧
      ¬changedPositiveOccupationModel.outgoingOccupationPositive
        changedPositiveOccupationModel.outgoingOccupation) ∧
    (selectedSemanticsModel.particlesProducedInOutgoingMode
        selectedSemanticsModel.incomingState
        selectedSemanticsModel.outgoingMode
        selectedSemanticsModel.outgoingOccupation ∧
      ¬changedParticleProductionModel.particlesProducedInOutgoingMode
        changedParticleProductionModel.incomingState
        changedParticleProductionModel.outgoingMode
        changedParticleProductionModel.outgoingOccupation) := by
  simp [
    BogoliubovParticleProductionContext.IncomingVacuumSetupAt,
    BogoliubovParticleProductionContext.ModeMixingCalculationAt,
    BogoliubovParticleProductionContext.NonzeroMixingCalculationAt,
    BogoliubovParticleProductionContext.NumberExpectationRepresentationAt,
    BogoliubovParticleProductionContext.OccupationNormCalculationAt,
    BogoliubovParticleProductionModel.IncomingVacuumSetup,
    BogoliubovParticleProductionModel.ModeMixingCalculation,
    BogoliubovParticleProductionModel.NonzeroMixingCalculation,
    BogoliubovParticleProductionModel.NumberExpectationRepresentation,
    BogoliubovParticleProductionModel.OccupationNormCalculation,
    changedIncomingVacuumModel, changedModeExpansionModel,
    changedNonzeroMixingModel, changedNumberExpectationModel,
    changedOccupationNormModel, changedPositiveOccupationModel,
    changedParticleProductionModel, selectedSemanticsModel, selectedModel,
    selectedSemanticsContext, modelAt]

theorem
    all_seven_bogoliubov_relation_families_directly_change_nonvacuous_particle_production :
    selectedSemanticsModel.NonvacuousBogoliubovParticleProductionAt ∧
      (¬changedIncomingVacuumModel.NonvacuousBogoliubovParticleProductionAt) ∧
      (¬changedModeExpansionModel.NonvacuousBogoliubovParticleProductionAt) ∧
      (¬changedNonzeroMixingModel.NonvacuousBogoliubovParticleProductionAt) ∧
      (¬changedNumberExpectationModel.NonvacuousBogoliubovParticleProductionAt) ∧
      (¬changedOccupationNormModel.NonvacuousBogoliubovParticleProductionAt) ∧
      (¬changedPositiveOccupationModel.NonvacuousBogoliubovParticleProductionAt) ∧
      ¬changedParticleProductionModel.NonvacuousBogoliubovParticleProductionAt := by
  simp [
    BogoliubovParticleProductionModel.NonvacuousBogoliubovParticleProductionAt,
    BogoliubovParticleProductionModel.IncomingVacuumSetup,
    BogoliubovParticleProductionModel.ModeMixingCalculation,
    BogoliubovParticleProductionModel.NonzeroMixingCalculation,
    BogoliubovParticleProductionModel.NumberExpectationRepresentation,
    BogoliubovParticleProductionModel.OccupationNormCalculation,
    changedIncomingVacuumModel, changedModeExpansionModel,
    changedNonzeroMixingModel, changedNumberExpectationModel,
    changedOccupationNormModel, changedPositiveOccupationModel,
    changedParticleProductionModel, selectedSemanticsModel, selectedModel,
    selectedSemanticsContext, modelAt]

theorem all_six_selected_bogoliubov_indices_are_observable :
    selectedSemanticsContext.SelectedBogoliubovParticleProductionSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedBogoliubovParticleProductionSemanticsAt
        changedIncomingStateModel) ∧
      (¬selectedSemanticsContext.SelectedBogoliubovParticleProductionSemanticsAt
        changedIncomingModeModel) ∧
      (¬selectedSemanticsContext.SelectedBogoliubovParticleProductionSemanticsAt
        changedOutgoingModeModel) ∧
      (¬selectedSemanticsContext.SelectedBogoliubovParticleProductionSemanticsAt
        changedOutgoingNumberOperatorModel) ∧
      (¬selectedSemanticsContext.SelectedBogoliubovParticleProductionSemanticsAt
        changedNegativeFrequencyMixingModel) ∧
      ¬selectedSemanticsContext.SelectedBogoliubovParticleProductionSemanticsAt
        changedOutgoingOccupationModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.incomingState) selected
    simp [changedIncomingStateModel, selectedSemanticsModel, selectedModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.incomingMode) selected
    simp [changedIncomingModeModel, selectedSemanticsModel, selectedModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.outgoingMode) selected
    simp [changedOutgoingModeModel, selectedSemanticsModel, selectedModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.outgoingNumberOperator) selected
    simp [changedOutgoingNumberOperatorModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.negativeFrequencyMixing) selected
    simp [changedNegativeFrequencyMixingModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.outgoingOccupation) selected
    simp [changedOutgoingOccupationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed

theorem all_seven_bogoliubov_relation_families_are_observable :
    (¬(selectedSemanticsContext
        |>.SelectedBogoliubovParticleProductionSemanticsAt
          changedIncomingVacuumModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBogoliubovParticleProductionSemanticsAt
          changedModeExpansionModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBogoliubovParticleProductionSemanticsAt
          changedNonzeroMixingModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBogoliubovParticleProductionSemanticsAt
          changedNumberExpectationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBogoliubovParticleProductionSemanticsAt
          changedOccupationNormModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBogoliubovParticleProductionSemanticsAt
          changedPositiveOccupationModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBogoliubovParticleProductionSemanticsAt
          changedParticleProductionModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg (fun model => model.incomingVacuumFor false false) selected
    simp [changedIncomingVacuumModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.outgoingModeHasBogoliubovExpansionFrom false false true)
        selected
    simp [changedModeExpansionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.negativeFrequencyMixingNonzero true)
        selected
    simp [changedNonzeroMixingModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.outgoingNumberExpectationRepresentedBy
            false false false true)
        selected
    simp [changedNumberExpectationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.outgoingOccupationEqualsMixingNorm true true)
        selected
    simp [changedOccupationNormModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.outgoingOccupationPositive true)
        selected
    simp [changedPositiveOccupationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.particlesProducedInOutgoingMode false false true)
        selected
    simp [changedParticleProductionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse

theorem
    selected_bogoliubov_production_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedBogoliubovParticleProductionSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedBogoliubovParticleProductionSemanticsAt
        changedIncomingStateModel) ∧
      (¬selectedSemanticsContext.SelectedBogoliubovParticleProductionSemanticsAt
        changedIncomingModeModel) ∧
      (¬selectedSemanticsContext.SelectedBogoliubovParticleProductionSemanticsAt
        changedOutgoingModeModel) ∧
      (¬selectedSemanticsContext.SelectedBogoliubovParticleProductionSemanticsAt
        changedOutgoingNumberOperatorModel) ∧
      (¬selectedSemanticsContext.SelectedBogoliubovParticleProductionSemanticsAt
        changedNegativeFrequencyMixingModel) ∧
      ¬selectedSemanticsContext.SelectedBogoliubovParticleProductionSemanticsAt
        changedOutgoingOccupationModel) ∧
    ((¬(selectedSemanticsContext
        |>.SelectedBogoliubovParticleProductionSemanticsAt
          changedIncomingVacuumModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBogoliubovParticleProductionSemanticsAt
          changedModeExpansionModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBogoliubovParticleProductionSemanticsAt
          changedNonzeroMixingModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBogoliubovParticleProductionSemanticsAt
          changedNumberExpectationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBogoliubovParticleProductionSemanticsAt
          changedOccupationNormModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBogoliubovParticleProductionSemanticsAt
          changedPositiveOccupationModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBogoliubovParticleProductionSemanticsAt
          changedParticleProductionModel)) :=
  ⟨all_six_selected_bogoliubov_indices_are_observable,
    all_seven_bogoliubov_relation_families_are_observable⟩

inductive PhysicalProductionState where
  | cosmologicalVacuum
  | collapsingVacuum
deriving DecidableEq, Repr

inductive PhysicalProductionMode where
  | expandingIncoming
  | expandingOutgoing
  | collapseIncoming
  | asymptoticOutgoing
deriving DecidableEq, Repr

inductive PhysicalProductionOperator where
  | expandingNumber
  | asymptoticNumber
deriving DecidableEq, Repr

inductive PhysicalProductionMixing where
  | cosmologicalBeta
  | hawkingBeta
  | vanishingBeta
deriving DecidableEq, Repr

inductive PhysicalProductionOccupation where
  | cosmologicalParticles
  | hawkingParticles
  | zeroParticles
deriving DecidableEq, Repr

def physicalCosmologicalProductionContext :
    BogoliubovParticleProductionContext
      PhysicalProductionState PhysicalProductionMode PhysicalProductionOperator
        PhysicalProductionMixing PhysicalProductionOccupation where
  selectedIncomingState := .cosmologicalVacuum
  selectedIncomingMode := .expandingIncoming
  selectedOutgoingMode := .expandingOutgoing
  selectedOutgoingNumberOperator := .expandingNumber
  selectedNegativeFrequencyMixing := .cosmologicalBeta
  selectedOutgoingOccupation := .cosmologicalParticles
  incomingVacuumFor
    | .cosmologicalVacuum, .expandingIncoming => True
    | .collapsingVacuum, .collapseIncoming => True
    | _, _ => False
  outgoingModeHasBogoliubovExpansionFrom
    | .expandingOutgoing, .expandingIncoming, .cosmologicalBeta => True
    | .expandingOutgoing, .expandingIncoming, .vanishingBeta => True
    | .asymptoticOutgoing, .collapseIncoming, .hawkingBeta => True
    | _, _, _ => False
  negativeFrequencyMixingNonzero
    | .cosmologicalBeta => True
    | .hawkingBeta => True
    | .vanishingBeta => False
  outgoingNumberExpectationRepresentedBy
    | .cosmologicalVacuum, .expandingNumber, .expandingOutgoing,
        .cosmologicalParticles => True
    | .cosmologicalVacuum, .expandingNumber, .expandingOutgoing,
        .zeroParticles => True
    | .collapsingVacuum, .asymptoticNumber, .asymptoticOutgoing,
        .hawkingParticles => True
    | _, _, _, _ => False
  outgoingOccupationEqualsMixingNorm
    | .cosmologicalParticles, .cosmologicalBeta => True
    | .zeroParticles, .vanishingBeta => True
    | .hawkingParticles, .hawkingBeta => True
    | _, _ => False
  outgoingOccupationPositive
    | .cosmologicalParticles => True
    | .hawkingParticles => True
    | .zeroParticles => False
  particlesProducedInOutgoingMode
    | .cosmologicalVacuum, .expandingOutgoing,
        .cosmologicalParticles => True
    | .collapsingVacuum, .asymptoticOutgoing,
        .hawkingParticles => True
    | _, _, _ => False

def physicalCosmologicalProductionModel :=
  physicalCosmologicalProductionContext.selectedModel

def physicalZeroMixingProductionContext :
    BogoliubovParticleProductionContext
      PhysicalProductionState PhysicalProductionMode PhysicalProductionOperator
        PhysicalProductionMixing PhysicalProductionOccupation :=
  { physicalCosmologicalProductionContext with
      selectedNegativeFrequencyMixing := .vanishingBeta
      selectedOutgoingOccupation := .zeroParticles }

def physicalZeroMixingProductionModel :=
  physicalZeroMixingProductionContext.selectedModel

def positiveOccupationWithoutProductionContext :
    BogoliubovParticleProductionContext
      PhysicalProductionState PhysicalProductionMode PhysicalProductionOperator
        PhysicalProductionMixing PhysicalProductionOccupation :=
  { physicalCosmologicalProductionContext with
      particlesProducedInOutgoingMode
        | .collapsingVacuum, .asymptoticOutgoing,
            .hawkingParticles => True
        | _, _, _ => False }

def positiveOccupationWithoutProductionModel :=
  positiveOccupationWithoutProductionContext.selectedModel

def hawkingProductionControlContext :
    BogoliubovParticleProductionContext
      PhysicalProductionState PhysicalProductionMode PhysicalProductionOperator
        PhysicalProductionMixing PhysicalProductionOccupation :=
  { physicalCosmologicalProductionContext with
      selectedIncomingState := .collapsingVacuum
      selectedIncomingMode := .collapseIncoming
      selectedOutgoingMode := .asymptoticOutgoing
      selectedOutgoingNumberOperator := .asymptoticNumber
      selectedNegativeFrequencyMixing := .hawkingBeta
      selectedOutgoingOccupation := .hawkingParticles }

def hawkingProductionControlModel := hawkingProductionControlContext.selectedModel

theorem
    particle_production_distinguishes_vacua_modes_mixing_occupation_and_controls :
    physicalCosmologicalProductionModel.incomingMode ≠
        physicalCosmologicalProductionModel.outgoingMode ∧
      physicalCosmologicalProductionModel.incomingState ≠
          hawkingProductionControlModel.incomingState ∧
        physicalCosmologicalProductionModel.negativeFrequencyMixing ≠
            hawkingProductionControlModel.negativeFrequencyMixing ∧
          physicalZeroMixingProductionModel.incomingVacuumFor
              .cosmologicalVacuum .expandingIncoming ∧
            physicalZeroMixingProductionModel.outgoingModeHasBogoliubovExpansionFrom
                .expandingOutgoing .expandingIncoming .vanishingBeta ∧
              ¬physicalZeroMixingProductionModel.negativeFrequencyMixingNonzero
                  .vanishingBeta ∧
                ¬physicalZeroMixingProductionModel.outgoingOccupationPositive
                    .zeroParticles ∧
                  positiveOccupationWithoutProductionModel.outgoingOccupationPositive
                      .cosmologicalParticles ∧
                    ¬positiveOccupationWithoutProductionModel.particlesProducedInOutgoingMode
                        .cosmologicalVacuum .expandingOutgoing
                          .cosmologicalParticles ∧
                      physicalCosmologicalProductionContext.EstablishedBogoliubovParticleProductionAt
                          physicalCosmologicalProductionModel ∧
                        hawkingProductionControlContext.EstablishedBogoliubovParticleProductionAt
                            hawkingProductionControlModel := by
  simp [physicalCosmologicalProductionContext,
    physicalCosmologicalProductionModel, physicalZeroMixingProductionContext,
    physicalZeroMixingProductionModel,
    positiveOccupationWithoutProductionContext,
    positiveOccupationWithoutProductionModel, hawkingProductionControlContext,
    hawkingProductionControlModel, EstablishedBogoliubovParticleProductionAt,
    SelectedBogoliubovParticleProductionSemanticsAt,
    BogoliubovParticleProductionModel.NonvacuousBogoliubovParticleProductionAt,
    BogoliubovParticleProductionModel.IncomingVacuumSetup,
    BogoliubovParticleProductionModel.ModeMixingCalculation,
    BogoliubovParticleProductionModel.NonzeroMixingCalculation,
    BogoliubovParticleProductionModel.NumberExpectationRepresentation,
    BogoliubovParticleProductionModel.OccupationNormCalculation,
    selectedModel, modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalCurvedParticleSource where
  | parker1969ExpandingEuclideanUniverse
  | hawking1975BlackHoleFormation
deriving DecidableEq, Repr

inductive PhysicalCurvedParticleBackground where
  | expandingFlatRobertsonWalker
  | collapsingToSchwarzschild
  | rotatingChargedBlackHole
  | exactlyStaticNoCreationControl
deriving DecidableEq, Repr

inductive PhysicalCurvedParticleMechanism where
  | finiteTimeCanonicalCosmologicalMixing
  | collapseGeneratedHorizonRayTrace
  | conformalNoMixingControl
deriving DecidableEq, Repr

inductive PhysicalCurvedParticleSpecies where
  | minimallyCoupledMasslessScalar
  | massiveScalar
  | conformalPhoton
  | linearizedGraviton
  | fermionicNeutrino
deriving DecidableEq, Repr

inductive PhysicalCurvedParticleStatistics where
  | bosonicCommutator
  | fermionicAnticommutator
deriving DecidableEq, Repr

inductive PhysicalCurvedParticleEvidence where
  | canonicalTimeDependentModeTransformation
  | oppositeMomentumPairAndIntegratedDensity
  | adiabaticFiniteTimeComparison
  | lateOutgoingPacketAndHorizonTrace
  | greybodyWeightedThermalFlux
  | rotatingChargedFirstLaw
  | heuristicPairInterpretation
deriving DecidableEq, Repr

inductive PhysicalCurvedParticleScopeClaim where
  | parkerCanonicalBosonicNormalization
  | parkerOppositeMomentumPairCreation
  | parkerFiniteTimeMinimizationPostulate
  | parkerAdiabaticButNonconstantOccupation
  | parkerConformalNonzeroSpinNoCreation
  | parkerRadiationAndInfiniteMassDustNoCreation
  | parkerFeedbackHypothesisWithoutEinsteinDerivation
  | hawkingCollapseDependentLateWavePacket
  | hawkingGreybodyWeightedBosonicSpectrum
  | hawkingFermionicThermalSign
  | hawkingRotatingChargedFrequencyShift
  | hawkingNegativeHorizonEnergyBalance
  | hawkingHeuristicPairPicture
  | allBogoliubovTransformationsProduceParticles
  | canonicalQuantizationDerivesUniqueFiniteTimeParticles
  | adiabaticInvarianceMeansExactConservation
  | conformalPhotonResultCoversMinimalScalar
  | heuristicFeedbackDerivesEinsteinEquations
  | staticBlackHoleWithoutFormationProducesHawkingFlux
  | greybodyAbsorptionIsAlwaysUnity
  | bosonsAndFermionsShareThermalDenominator
  | massiveEmissionUnsuppressedBelowRestMass
  | fermionsExhibitClassicalSuperradiance
  | virtualPairPictureDerivesThermalSpectrum
  | outgoingFluxFixesLocalStressTensor
  | semiclassicalCalculationDeterminesPlanckEndpoint
deriving DecidableEq, Repr

structure PhysicalSourceCurvedParticleReadout where
  source : PhysicalCurvedParticleSource
  background : PhysicalCurvedParticleBackground
  comparisonBackground : PhysicalCurvedParticleBackground
  mechanism : PhysicalCurvedParticleMechanism
  selectedSpecies : PhysicalCurvedParticleSpecies
  comparisonSpecies : PhysicalCurvedParticleSpecies
  statistics : PhysicalCurvedParticleStatistics
  comparisonStatistics : PhysicalCurvedParticleStatistics
  selectedEvidence : PhysicalCurvedParticleEvidence
  comparisonEvidence : PhysicalCurvedParticleEvidence
  model :
    BogoliubovParticleProductionModel
      PhysicalProductionState PhysicalProductionMode
        PhysicalProductionOperator PhysicalProductionMixing
          PhysicalProductionOccupation
  spatialDimensionValue : Nat
  selectedMomentumValue : Real
  oppositeMomentumValue : Real
  initialVacuumOccupationValue : Real
  annihilationNormSquareValue : Real
  creationNormSquareValue : Real
  selectedOccupationValue : Real
  initialStimulatedOccupationValue : Real
  stimulatedFinalOccupationValue : Real
  initialScaleFactorValue : Real
  observationScaleFactorValue : Real
  radialMomentumIntegralValue : Real
  particleDensityValue : Real
  finiteVolumeVacuumOverlapValue : Real
  infiniteVolumeVacuumOverlapValue : Real
  initialAdiabaticOccupationValue : Real
  finalAdiabaticOccupationValue : Real
  adiabaticVariationBoundValue : Real
  selectedParticleCandidateValue : Real
  alternativeParticleCandidateValue : Real
  selectedConformalSpinValue : Nat
  conformalSpeciesCreationValue : Real
  minimallyCoupledScalarCreationValue : Real
  radiationScaleExponentValue : Real
  dustScaleExponentValue : Real
  feedbackInitialCreationRateValue : Real
  feedbackAdjustedCreationRateValue : Real
  hawkingBlackHoleMassValue : Real
  planckMassValue : Real
  dynamicalTimescaleValue : Real
  evaporationTimescaleValue : Real
  selectedFrequencyValue : Real
  incomingPacketFrequencyValue : Real
  outgoingPacketWidthValue : Real
  lateRetardedTimeValue : Real
  surfaceGravityValue : Real
  hawkingTemperatureValue : Real
  affineScaleValue : Real
  affineParameterValue : Real
  lastEscapingAdvancedTimeValue : Real
  selectedAdvancedTimeValue : Real
  logarithmicPhaseValue : Real
  thermalExponentArgumentValue : Real
  thermalExponentialValue : Real
  greybodyAbsorptionFractionValue : Real
  bosonicOccupationValue : Real
  fermionicOccupationValue : Real
  massiveSpeciesRestMassValue : Real
  azimuthalQuantumNumberValue : Real
  horizonAngularVelocityValue : Real
  particleChargeValue : Real
  horizonElectrostaticPotentialValue : Real
  chemicalPotentialValue : Real
  shiftedHorizonFrequencyValue : Real
  outgoingEnergyFluxValue : Real
  ingoingHorizonEnergyFluxValue : Real
  endpointCurvatureValue : Real
  planckCurvatureValue : Real
  expandingMetricExternallyClassical : Bool
  spatiallyFlatExpansionRetained : Bool
  canonicalBosonicQuantizationRetained : Bool
  finiteTimeParticleDescriptionsDistinct : Bool
  negativeFrequencyMixingNonzeroRetained : Bool
  oppositeMomentumPairCreationRetained : Bool
  stimulatedBosonicCreationRetained : Bool
  integratedDensityFormulaRetained : Bool
  finiteVolumeUnitaryEquivalenceRetained : Bool
  infiniteVolumeVacuaOrthogonalRetained : Bool
  adiabaticInvariantRetained : Bool
  strictParticleNumberConservationClaimed : Bool
  finiteTimeParticleMinimizationAssumed : Bool
  minimizationDerivedFromCanonicalQuantization : Bool
  staticallyBoundedExpansionRequired : Bool
  arbitraryExpansionConformalExtensionEstablished : Bool
  conformalNonzeroSpinNoCreationRetained : Bool
  minimallyCoupledScalarConformalNoCreationClaimed : Bool
  radiationFriedmannNoCreationRetained : Bool
  dustInfiniteMassLimitNoCreationRetained : Bool
  finiteMassDustNoCreationClaimed : Bool
  feedbackExpansionSelectionAssumed : Bool
  feedbackDerivesEinsteinEquation : Bool
  initialCollapseFormationRequired : Bool
  quasiStationaryFinalGeometryRetained : Bool
  highFrequencyBackwardPropagationRequired : Bool
  finiteLateWavePacketRequired : Bool
  continuumIntegratedTotalDiverges : Bool
  finitePacketOccupationRetained : Bool
  horizonSupportCutoffRetained : Bool
  greybodyAbsorptionRetained : Bool
  perfectBlackbodyWithoutGreybodyClaimed : Bool
  fermionicThermalSignRetained : Bool
  massiveEmissionSuppressedBelowRestMass : Bool
  rotatingChargedChemicalShiftRetained : Bool
  bosonicSuperradianceRetained : Bool
  fermionicClassicalSuperradianceClaimed : Bool
  negativeHorizonEnergyBalanceRetained : Bool
  outgoingFluxFixesLocalStressTensor : Bool
  heuristicPairPictureOffered : Bool
  heuristicPairPictureDerivesThermality : Bool
  semiclassicalLargeMassApproximationRetained : Bool
  semiclassicalControlAtPlanckEndpoint : Bool
  exactQuantumGravityEndpointDetermined : Bool

noncomputable section

def physicalParker1969CosmologicalParticleReadout :
    PhysicalSourceCurvedParticleReadout where
  source := .parker1969ExpandingEuclideanUniverse
  background := .expandingFlatRobertsonWalker
  comparisonBackground := .exactlyStaticNoCreationControl
  mechanism := .finiteTimeCanonicalCosmologicalMixing
  selectedSpecies := .minimallyCoupledMasslessScalar
  comparisonSpecies := .conformalPhoton
  statistics := .bosonicCommutator
  comparisonStatistics := .fermionicAnticommutator
  selectedEvidence := .canonicalTimeDependentModeTransformation
  comparisonEvidence := .oppositeMomentumPairAndIntegratedDensity
  model := physicalCosmologicalProductionModel
  spatialDimensionValue := 3
  selectedMomentumValue := 3
  oppositeMomentumValue := -3
  initialVacuumOccupationValue := 0
  annihilationNormSquareValue := 2
  creationNormSquareValue := 1
  selectedOccupationValue := 1
  initialStimulatedOccupationValue := 2
  stimulatedFinalOccupationValue := 7
  initialScaleFactorValue := 1
  observationScaleFactorValue := 2
  radialMomentumIntegralValue := 16 * Real.pi ^ 2
  particleDensityValue := 1
  finiteVolumeVacuumOverlapValue := 1 / 2
  infiniteVolumeVacuumOverlapValue := 0
  initialAdiabaticOccupationValue := 0
  finalAdiabaticOccupationValue := 1
  adiabaticVariationBoundValue := 1
  selectedParticleCandidateValue := 1
  alternativeParticleCandidateValue := 2
  selectedConformalSpinValue := 1
  conformalSpeciesCreationValue := 0
  minimallyCoupledScalarCreationValue := 1
  radiationScaleExponentValue := 1 / 2
  dustScaleExponentValue := 2 / 3
  feedbackInitialCreationRateValue := 2
  feedbackAdjustedCreationRateValue := 1
  hawkingBlackHoleMassValue := 10
  planckMassValue := 1
  dynamicalTimescaleValue := 1
  evaporationTimescaleValue := 100
  selectedFrequencyValue := 1
  incomingPacketFrequencyValue := 100
  outgoingPacketWidthValue := 1 / 10
  lateRetardedTimeValue := 20
  surfaceGravityValue := 2 * Real.pi
  hawkingTemperatureValue := 1
  affineScaleValue := 1
  affineParameterValue := -Real.exp (-40 * Real.pi)
  lastEscapingAdvancedTimeValue := 0
  selectedAdvancedTimeValue := -1
  logarithmicPhaseValue := 0
  thermalExponentArgumentValue := 1
  thermalExponentialValue := Real.exp 1
  greybodyAbsorptionFractionValue := 1 / 2
  bosonicOccupationValue := (1 / 2) / (Real.exp 1 - 1)
  fermionicOccupationValue := (1 / 2) / (Real.exp 1 + 1)
  massiveSpeciesRestMassValue := 2
  azimuthalQuantumNumberValue := 1
  horizonAngularVelocityValue := 3 / 4
  particleChargeValue := 1
  horizonElectrostaticPotentialValue := 1 / 2
  chemicalPotentialValue := 5 / 4
  shiftedHorizonFrequencyValue := -1 / 4
  outgoingEnergyFluxValue := 1
  ingoingHorizonEnergyFluxValue := -1
  endpointCurvatureValue := 2
  planckCurvatureValue := 1
  expandingMetricExternallyClassical := true
  spatiallyFlatExpansionRetained := true
  canonicalBosonicQuantizationRetained := true
  finiteTimeParticleDescriptionsDistinct := true
  negativeFrequencyMixingNonzeroRetained := true
  oppositeMomentumPairCreationRetained := true
  stimulatedBosonicCreationRetained := true
  integratedDensityFormulaRetained := true
  finiteVolumeUnitaryEquivalenceRetained := true
  infiniteVolumeVacuaOrthogonalRetained := true
  adiabaticInvariantRetained := true
  strictParticleNumberConservationClaimed := false
  finiteTimeParticleMinimizationAssumed := true
  minimizationDerivedFromCanonicalQuantization := false
  staticallyBoundedExpansionRequired := true
  arbitraryExpansionConformalExtensionEstablished := false
  conformalNonzeroSpinNoCreationRetained := true
  minimallyCoupledScalarConformalNoCreationClaimed := false
  radiationFriedmannNoCreationRetained := true
  dustInfiniteMassLimitNoCreationRetained := true
  finiteMassDustNoCreationClaimed := false
  feedbackExpansionSelectionAssumed := true
  feedbackDerivesEinsteinEquation := false
  initialCollapseFormationRequired := true
  quasiStationaryFinalGeometryRetained := true
  highFrequencyBackwardPropagationRequired := true
  finiteLateWavePacketRequired := true
  continuumIntegratedTotalDiverges := true
  finitePacketOccupationRetained := true
  horizonSupportCutoffRetained := true
  greybodyAbsorptionRetained := true
  perfectBlackbodyWithoutGreybodyClaimed := false
  fermionicThermalSignRetained := true
  massiveEmissionSuppressedBelowRestMass := true
  rotatingChargedChemicalShiftRetained := true
  bosonicSuperradianceRetained := true
  fermionicClassicalSuperradianceClaimed := false
  negativeHorizonEnergyBalanceRetained := true
  outgoingFluxFixesLocalStressTensor := false
  heuristicPairPictureOffered := true
  heuristicPairPictureDerivesThermality := false
  semiclassicalLargeMassApproximationRetained := true
  semiclassicalControlAtPlanckEndpoint := false
  exactQuantumGravityEndpointDetermined := false

def physicalHawking1975BlackHoleParticleReadout :
    PhysicalSourceCurvedParticleReadout :=
  { physicalParker1969CosmologicalParticleReadout with
      source := .hawking1975BlackHoleFormation
      background := .collapsingToSchwarzschild
      comparisonBackground := .rotatingChargedBlackHole
      mechanism := .collapseGeneratedHorizonRayTrace
      selectedSpecies := .conformalPhoton
      comparisonSpecies := .fermionicNeutrino
      selectedEvidence := .lateOutgoingPacketAndHorizonTrace
      comparisonEvidence := .greybodyWeightedThermalFlux
      model := hawkingProductionControlModel
      annihilationNormSquareValue :=
        (1 / 2) * Real.exp 1 / (Real.exp 1 - 1)
      creationNormSquareValue :=
        (1 / 2) / (Real.exp 1 - 1)
      selectedOccupationValue :=
        (1 / 2) / (Real.exp 1 - 1) }

def PhysicalCurvedVacuumAndPositiveMixingAt
    (readout : PhysicalSourceCurvedParticleReadout) : Prop :=
  readout.model.NonvacuousBogoliubovParticleProductionAt ∧
    readout.spatialDimensionValue = 3 ∧
      readout.initialVacuumOccupationValue = 0 ∧
        0 < readout.creationNormSquareValue ∧
          readout.selectedOccupationValue =
              readout.creationNormSquareValue ∧
            0 < readout.selectedOccupationValue ∧
              readout.negativeFrequencyMixingNonzeroRetained = true

def PhysicalParkerCanonicalPairAndDensityAt
    (readout : PhysicalSourceCurvedParticleReadout) : Prop :=
  PhysicalCurvedVacuumAndPositiveMixingAt readout ∧
    readout.source = .parker1969ExpandingEuclideanUniverse ∧
      readout.background = .expandingFlatRobertsonWalker ∧
        readout.mechanism = .finiteTimeCanonicalCosmologicalMixing ∧
          readout.model = physicalCosmologicalProductionModel ∧
            readout.selectedSpecies = .minimallyCoupledMasslessScalar ∧
              readout.statistics = .bosonicCommutator ∧
                readout.expandingMetricExternallyClassical = true ∧
                  readout.spatiallyFlatExpansionRetained = true ∧
                    readout.canonicalBosonicQuantizationRetained = true ∧
                      readout.annihilationNormSquareValue -
                          readout.creationNormSquareValue = 1 ∧
                        readout.selectedMomentumValue +
                            readout.oppositeMomentumValue = 0 ∧
                          readout.oppositeMomentumPairCreationRetained = true ∧
                            readout.stimulatedFinalOccupationValue =
                                readout.initialStimulatedOccupationValue +
                                  readout.creationNormSquareValue *
                                    (1 + 2 * readout.initialStimulatedOccupationValue) ∧
                              readout.stimulatedBosonicCreationRetained = true ∧
                                0 < readout.initialScaleFactorValue ∧
                                  readout.initialScaleFactorValue <
                                      readout.observationScaleFactorValue ∧
                                    readout.particleDensityValue =
                                        readout.radialMomentumIntegralValue /
                                          (2 * Real.pi ^ 2 *
                                            readout.observationScaleFactorValue ^ 3) ∧
                                      readout.integratedDensityFormulaRetained = true ∧
                                        0 < readout.finiteVolumeVacuumOverlapValue ∧
                                          readout.infiniteVolumeVacuumOverlapValue = 0 ∧
                                            readout.finiteVolumeUnitaryEquivalenceRetained = true ∧
                                              readout.infiniteVolumeVacuaOrthogonalRetained = true

def PhysicalParkerAdiabaticSelectionAndConformalScopeAt
    (readout : PhysicalSourceCurvedParticleReadout) : Prop :=
  PhysicalParkerCanonicalPairAndDensityAt readout ∧
    readout.finiteTimeParticleDescriptionsDistinct = true ∧
      readout.adiabaticInvariantRetained = true ∧
        |readout.finalAdiabaticOccupationValue -
            readout.initialAdiabaticOccupationValue| ≤
              readout.adiabaticVariationBoundValue ∧
          readout.initialAdiabaticOccupationValue ≠
              readout.finalAdiabaticOccupationValue ∧
            readout.strictParticleNumberConservationClaimed = false ∧
              readout.finiteTimeParticleMinimizationAssumed = true ∧
                readout.selectedParticleCandidateValue <
                    readout.alternativeParticleCandidateValue ∧
                  readout.minimizationDerivedFromCanonicalQuantization = false ∧
                    0 < readout.selectedConformalSpinValue ∧
                      readout.conformalSpeciesCreationValue = 0 ∧
                        0 < readout.minimallyCoupledScalarCreationValue ∧
                          readout.conformalNonzeroSpinNoCreationRetained = true ∧
                            readout.minimallyCoupledScalarConformalNoCreationClaimed = false ∧
                              readout.staticallyBoundedExpansionRequired = true ∧
                                readout.arbitraryExpansionConformalExtensionEstablished = false ∧
                                  readout.radiationScaleExponentValue = 1 / 2 ∧
                                    readout.dustScaleExponentValue = 2 / 3 ∧
                                      readout.radiationFriedmannNoCreationRetained = true ∧
                                        readout.dustInfiniteMassLimitNoCreationRetained = true ∧
                                          readout.finiteMassDustNoCreationClaimed = false ∧
                                            readout.feedbackAdjustedCreationRateValue <
                                                readout.feedbackInitialCreationRateValue ∧
                                              readout.feedbackExpansionSelectionAssumed = true ∧
                                                readout.feedbackDerivesEinsteinEquation = false

def PhysicalHawkingCollapsePacketAndRayTraceAt
    (readout : PhysicalSourceCurvedParticleReadout) : Prop :=
  PhysicalCurvedVacuumAndPositiveMixingAt readout ∧
    readout.source = .hawking1975BlackHoleFormation ∧
      readout.background = .collapsingToSchwarzschild ∧
        readout.comparisonBackground = .rotatingChargedBlackHole ∧
          readout.mechanism = .collapseGeneratedHorizonRayTrace ∧
            readout.model = hawkingProductionControlModel ∧
              readout.selectedEvidence = .lateOutgoingPacketAndHorizonTrace ∧
                readout.comparisonEvidence = .greybodyWeightedThermalFlux ∧
                  readout.initialCollapseFormationRequired = true ∧
                    readout.quasiStationaryFinalGeometryRetained = true ∧
                      0 < readout.selectedFrequencyValue ∧
                        readout.selectedFrequencyValue <
                            readout.incomingPacketFrequencyValue ∧
                          0 < readout.outgoingPacketWidthValue ∧
                            readout.dynamicalTimescaleValue <
                                readout.lateRetardedTimeValue ∧
                              readout.highFrequencyBackwardPropagationRequired = true ∧
                                readout.finiteLateWavePacketRequired = true ∧
                                  readout.continuumIntegratedTotalDiverges = true ∧
                                    readout.finitePacketOccupationRetained = true ∧
                                      0 < readout.surfaceGravityValue ∧
                                        0 < readout.affineScaleValue ∧
                                          readout.affineParameterValue =
                                              -readout.affineScaleValue *
                                                Real.exp
                                                  (-readout.surfaceGravityValue *
                                                    readout.lateRetardedTimeValue) ∧
                                            readout.selectedAdvancedTimeValue <
                                                readout.lastEscapingAdvancedTimeValue ∧
                                              readout.logarithmicPhaseValue =
                                                  -(readout.selectedFrequencyValue /
                                                    readout.surfaceGravityValue) *
                                                    Real.log
                                                      (readout.lastEscapingAdvancedTimeValue -
                                                        readout.selectedAdvancedTimeValue) ∧
                                                readout.horizonSupportCutoffRetained = true

def PhysicalHawkingGreybodyBosonAndFermionSpectrumAt
    (readout : PhysicalSourceCurvedParticleReadout) : Prop :=
  PhysicalHawkingCollapsePacketAndRayTraceAt readout ∧
    readout.selectedSpecies = .conformalPhoton ∧
      readout.comparisonSpecies = .fermionicNeutrino ∧
        readout.statistics = .bosonicCommutator ∧
          readout.comparisonStatistics = .fermionicAnticommutator ∧
            readout.hawkingTemperatureValue =
                readout.surfaceGravityValue / (2 * Real.pi) ∧
              0 < readout.hawkingTemperatureValue ∧
                readout.thermalExponentArgumentValue =
                    2 * Real.pi * readout.selectedFrequencyValue /
                      readout.surfaceGravityValue ∧
                  readout.thermalExponentialValue =
                      Real.exp readout.thermalExponentArgumentValue ∧
                    1 < readout.thermalExponentialValue ∧
                      0 < readout.greybodyAbsorptionFractionValue ∧
                        readout.greybodyAbsorptionFractionValue < 1 ∧
                          readout.annihilationNormSquareValue =
                              readout.thermalExponentialValue *
                                readout.creationNormSquareValue ∧
                            readout.annihilationNormSquareValue -
                                readout.creationNormSquareValue =
                                  readout.greybodyAbsorptionFractionValue ∧
                              readout.bosonicOccupationValue =
                                  readout.greybodyAbsorptionFractionValue /
                                    (readout.thermalExponentialValue - 1) ∧
                                readout.fermionicOccupationValue =
                                    readout.greybodyAbsorptionFractionValue /
                                      (readout.thermalExponentialValue + 1) ∧
                                  readout.fermionicOccupationValue <
                                      readout.bosonicOccupationValue ∧
                                    readout.greybodyAbsorptionRetained = true ∧
                                      readout.perfectBlackbodyWithoutGreybodyClaimed = false ∧
                                        readout.fermionicThermalSignRetained = true ∧
                                          readout.hawkingTemperatureValue <
                                              readout.massiveSpeciesRestMassValue ∧
                                            readout.massiveEmissionSuppressedBelowRestMass = true

def PhysicalHawkingRotationFluxAndSemiclassicalScopeAt
    (readout : PhysicalSourceCurvedParticleReadout) : Prop :=
  PhysicalHawkingGreybodyBosonAndFermionSpectrumAt readout ∧
    readout.chemicalPotentialValue =
        readout.azimuthalQuantumNumberValue *
            readout.horizonAngularVelocityValue +
          readout.particleChargeValue *
            readout.horizonElectrostaticPotentialValue ∧
      readout.shiftedHorizonFrequencyValue =
          readout.selectedFrequencyValue - readout.chemicalPotentialValue ∧
        readout.shiftedHorizonFrequencyValue < 0 ∧
          readout.rotatingChargedChemicalShiftRetained = true ∧
            readout.bosonicSuperradianceRetained = true ∧
              readout.fermionicClassicalSuperradianceClaimed = false ∧
                0 < readout.outgoingEnergyFluxValue ∧
                  readout.ingoingHorizonEnergyFluxValue < 0 ∧
                    readout.outgoingEnergyFluxValue +
                        readout.ingoingHorizonEnergyFluxValue = 0 ∧
                      readout.negativeHorizonEnergyBalanceRetained = true ∧
                        readout.outgoingFluxFixesLocalStressTensor = false ∧
                          readout.heuristicPairPictureOffered = true ∧
                            readout.heuristicPairPictureDerivesThermality = false ∧
                              0 < readout.planckMassValue ∧
                                readout.planckMassValue <
                                    readout.hawkingBlackHoleMassValue ∧
                                  0 < readout.dynamicalTimescaleValue ∧
                                    readout.dynamicalTimescaleValue <
                                        readout.evaporationTimescaleValue ∧
                                      readout.semiclassicalLargeMassApproximationRetained = true ∧
                                        readout.planckCurvatureValue ≤
                                            readout.endpointCurvatureValue ∧
                                          readout.semiclassicalControlAtPlanckEndpoint = false ∧
                                            readout.exactQuantumGravityEndpointDetermined = false

def physicalParkerZeroMixingClaimedProductionControl :=
  { physicalParker1969CosmologicalParticleReadout with
      model := physicalZeroMixingProductionModel
      creationNormSquareValue := 0
      selectedOccupationValue := 0 }

def physicalParkerPositiveOccupationWithoutInterpretationControl :=
  { physicalParker1969CosmologicalParticleReadout with
      model := positiveOccupationWithoutProductionModel }

def physicalParkerCanonicalNormalizationCollapsedControl :=
  { physicalParker1969CosmologicalParticleReadout with
      annihilationNormSquareValue := 1 }

def physicalParkerOppositeMomentumPairErasedControl :=
  { physicalParker1969CosmologicalParticleReadout with
      oppositeMomentumValue := 3 }

def physicalParkerBosonicStimulationErasedControl :=
  { physicalParker1969CosmologicalParticleReadout with
      stimulatedFinalOccupationValue := 3 }

def physicalParkerExpansionCollapsedToStaticControl :=
  { physicalParker1969CosmologicalParticleReadout with
      observationScaleFactorValue := 1 }

def physicalParkerDensityNormalizationCollapsedControl :=
  { physicalParker1969CosmologicalParticleReadout with
      particleDensityValue := 2 }

def physicalParkerFiniteInfiniteVacuumOverlapIdentifiedControl :=
  { physicalParker1969CosmologicalParticleReadout with
      infiniteVolumeVacuumOverlapValue := 1 / 2 }

def physicalParkerAdiabaticInvarianceClaimedExactControl :=
  { physicalParker1969CosmologicalParticleReadout with
      strictParticleNumberConservationClaimed := true }

def physicalParkerMinimizationClaimedCanonicalTheoremControl :=
  { physicalParker1969CosmologicalParticleReadout with
      minimizationDerivedFromCanonicalQuantization := true }

def physicalParkerNonminimalParticleCandidateSelectedControl :=
  { physicalParker1969CosmologicalParticleReadout with
      selectedParticleCandidateValue := 3 }

def physicalParkerConformalPhotonIdentifiedWithScalarControl :=
  { physicalParker1969CosmologicalParticleReadout with
      minimallyCoupledScalarCreationValue := 0
      minimallyCoupledScalarConformalNoCreationClaimed := true }

def physicalParkerArbitraryConformalExpansionClaimedProvedControl :=
  { physicalParker1969CosmologicalParticleReadout with
      arbitraryExpansionConformalExtensionEstablished := true }

def physicalParkerRadiationDustExpansionExponentsIdentifiedControl :=
  { physicalParker1969CosmologicalParticleReadout with
      radiationScaleExponentValue := 2 / 3 }

def physicalParkerFiniteMassDustNoCreationClaimedControl :=
  { physicalParker1969CosmologicalParticleReadout with
      finiteMassDustNoCreationClaimed := true }

def physicalParkerFeedbackClaimedToDeriveEinsteinControl :=
  { physicalParker1969CosmologicalParticleReadout with
      feedbackDerivesEinsteinEquation := true }

def physicalHawkingCollapseFormationErasedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      initialCollapseFormationRequired := false }

def physicalHawkingStaticBackgroundClaimedSufficientControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      background := .exactlyStaticNoCreationControl }

def physicalHawkingLatePacketErasedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      outgoingPacketWidthValue := 0 }

def physicalHawkingHighFrequencyTraceErasedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      incomingPacketFrequencyValue := 1 }

def physicalHawkingContinuumDivergenceErasedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      continuumIntegratedTotalDiverges := false }

def physicalHawkingAffineHorizonSignReversedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      affineParameterValue := Real.exp (-40 * Real.pi) }

def physicalHawkingLastEscapeSupportErasedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      selectedAdvancedTimeValue := 1 }

def physicalHawkingTemperatureNormalizationCollapsedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      hawkingTemperatureValue := 2 }

def physicalHawkingGreybodyErasedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      greybodyAbsorptionFractionValue := 1 }

def physicalHawkingPerfectBlackbodyClaimedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      perfectBlackbodyWithoutGreybodyClaimed := true }

def physicalHawkingCoefficientFluxNormalizationCollapsedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      annihilationNormSquareValue :=
        1 + (1 / 2) / (Real.exp 1 - 1) }

def physicalHawkingBoseFermiDenominatorIdentifiedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      fermionicOccupationValue := (1 / 2) / (Real.exp 1 - 1) }

def physicalHawkingMassiveEmissionUnsuppressedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      massiveEmissionSuppressedBelowRestMass := false }

def physicalHawkingChargeChemicalPotentialErasedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      chemicalPotentialValue := 3 / 4 }

def physicalHawkingSuperradiantFrequencySignErasedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      shiftedHorizonFrequencyValue := 1 / 4 }

def physicalHawkingFermionicSuperradianceClaimedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      fermionicClassicalSuperradianceClaimed := true }

def physicalHawkingNegativeHorizonFluxErasedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      ingoingHorizonEnergyFluxValue := 1 }

def physicalHawkingOutgoingFluxClaimedToFixLocalStressControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      outgoingFluxFixesLocalStressTensor := true }

def physicalHawkingPairPictureClaimedThermalDerivationControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      heuristicPairPictureDerivesThermality := true }

def physicalHawkingQuasiStationaryTimescalesCollapsedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      evaporationTimescaleValue := 1 }

def physicalHawkingPlanckEndpointClaimedSemiclassicalControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      semiclassicalControlAtPlanckEndpoint := true }

def physicalHawkingExactQuantumEndpointClaimedControl :=
  { physicalHawking1975BlackHoleParticleReadout with
      exactQuantumGravityEndpointDetermined := true }

def physicalCurvedParticlePossibility :
    PossibilityStatusContext
      PhysicalCurvedParticleScopeClaim PhysicalCurvedParticleSource where
  consideredPossibleAt claim source :=
    match claim, source with
    | .canonicalQuantizationDerivesUniqueFiniteTimeParticles,
        .parker1969ExpandingEuclideanUniverse => True
    | .adiabaticInvarianceMeansExactConservation,
        .parker1969ExpandingEuclideanUniverse => True
    | .conformalPhotonResultCoversMinimalScalar,
        .parker1969ExpandingEuclideanUniverse => True
    | .heuristicFeedbackDerivesEinsteinEquations,
        .parker1969ExpandingEuclideanUniverse => True
    | .staticBlackHoleWithoutFormationProducesHawkingFlux,
        .hawking1975BlackHoleFormation => True
    | .greybodyAbsorptionIsAlwaysUnity,
        .hawking1975BlackHoleFormation => True
    | .bosonsAndFermionsShareThermalDenominator,
        .hawking1975BlackHoleFormation => True
    | .fermionsExhibitClassicalSuperradiance,
        .hawking1975BlackHoleFormation => True
    | .virtualPairPictureDerivesThermalSpectrum,
        .hawking1975BlackHoleFormation => True
    | .outgoingFluxFixesLocalStressTensor,
        .hawking1975BlackHoleFormation => True
    | .semiclassicalCalculationDeterminesPlanckEndpoint,
        .hawking1975BlackHoleFormation => True
    | _, _ => False

def physicalCurvedParticleEstablishment :
    EstablishmentStatusContext
      PhysicalCurvedParticleScopeClaim PhysicalCurvedParticleSource where
  establishedAt claim source :=
    match claim, source with
    | .parkerCanonicalBosonicNormalization,
        .parker1969ExpandingEuclideanUniverse => True
    | .parkerOppositeMomentumPairCreation,
        .parker1969ExpandingEuclideanUniverse => True
    | .parkerFiniteTimeMinimizationPostulate,
        .parker1969ExpandingEuclideanUniverse => True
    | .parkerAdiabaticButNonconstantOccupation,
        .parker1969ExpandingEuclideanUniverse => True
    | .parkerConformalNonzeroSpinNoCreation,
        .parker1969ExpandingEuclideanUniverse => True
    | .parkerRadiationAndInfiniteMassDustNoCreation,
        .parker1969ExpandingEuclideanUniverse => True
    | .parkerFeedbackHypothesisWithoutEinsteinDerivation,
        .parker1969ExpandingEuclideanUniverse => True
    | .hawkingCollapseDependentLateWavePacket,
        .hawking1975BlackHoleFormation => True
    | .hawkingGreybodyWeightedBosonicSpectrum,
        .hawking1975BlackHoleFormation => True
    | .hawkingFermionicThermalSign,
        .hawking1975BlackHoleFormation => True
    | .hawkingRotatingChargedFrequencyShift,
        .hawking1975BlackHoleFormation => True
    | .hawkingNegativeHorizonEnergyBalance,
        .hawking1975BlackHoleFormation => True
    | .hawkingHeuristicPairPicture,
        .hawking1975BlackHoleFormation => True
    | _, _ => False

def physicalCurvedParticleEvidence :
    EvidentialStatusContext PhysicalCurvedParticleEvidence
      PhysicalCurvedParticleScopeClaim PhysicalCurvedParticleSource where
  supportsAt evidence claim source :=
    match evidence, claim, source with
    | .canonicalTimeDependentModeTransformation,
        .parkerCanonicalBosonicNormalization,
        .parker1969ExpandingEuclideanUniverse => True
    | .oppositeMomentumPairAndIntegratedDensity,
        .parkerOppositeMomentumPairCreation,
        .parker1969ExpandingEuclideanUniverse => True
    | .adiabaticFiniteTimeComparison,
        .parkerAdiabaticButNonconstantOccupation,
        .parker1969ExpandingEuclideanUniverse => True
    | .lateOutgoingPacketAndHorizonTrace,
        .hawkingCollapseDependentLateWavePacket,
        .hawking1975BlackHoleFormation => True
    | .greybodyWeightedThermalFlux,
        .hawkingGreybodyWeightedBosonicSpectrum,
        .hawking1975BlackHoleFormation => True
    | .rotatingChargedFirstLaw,
        .hawkingRotatingChargedFrequencyShift,
        .hawking1975BlackHoleFormation => True
    | .heuristicPairInterpretation,
        .hawkingHeuristicPairPicture,
        .hawking1975BlackHoleFormation => True
    | _, _, _ => False

theorem physical_hawking_positive_frequency_exponential_exceeds_one :
    1 < Real.exp (1 : Real) :=
  (Real.one_lt_exp_iff).2 (by norm_num)

theorem physical_hawking_fermionic_occupation_is_below_bosonic_occupation :
    (1 / 2 : Real) / (Real.exp 1 + 1) <
      (1 / 2 : Real) / (Real.exp 1 - 1) := by
  have denominatorPositive : 0 < Real.exp (1 : Real) - 1 := by
    linarith [physical_hawking_positive_frequency_exponential_exceeds_one]
  have fermionicDenominatorPositive : 0 < Real.exp (1 : Real) + 1 := by
    positivity
  apply (div_lt_div_iff₀ fermionicDenominatorPositive
    denominatorPositive).2
  nlinarith

theorem physical_parker_positive_cosmological_mode_mixing_is_nonvacuous :
    PhysicalCurvedVacuumAndPositiveMixingAt
        physicalParker1969CosmologicalParticleReadout ∧
      physicalParker1969CosmologicalParticleReadout.creationNormSquareValue =
        (1 : Real) := by
  obtain ⟨_mode, _state, _mixing, _vacuum, _expansion, _zeroMixing,
      _zeroOccupation, _positiveWithoutProduction, _noProduction,
      parkerEstablished, _hawkingEstablished⟩ :=
    particle_production_distinguishes_vacua_modes_mixing_occupation_and_controls
  have nonvacuous :=
    physicalCosmologicalProductionContext
      |>.established_production_exhibits_nonvacuous_bogoliubov_particle_production
        parkerEstablished
  refine ⟨⟨nonvacuous, ?_⟩, ?_⟩
  · norm_num [physicalParker1969CosmologicalParticleReadout]
  · norm_num [physicalParker1969CosmologicalParticleReadout]

theorem physical_parker_canonical_pair_and_density_are_nonvacuous :
    PhysicalParkerCanonicalPairAndDensityAt
        physicalParker1969CosmologicalParticleReadout ∧
      physicalParker1969CosmologicalParticleReadout.particleDensityValue =
        (1 : Real) := by
  refine
    ⟨⟨physical_parker_positive_cosmological_mode_mixing_is_nonvacuous.1,
      ?_⟩, ?_⟩
  · norm_num [physicalParker1969CosmologicalParticleReadout,
      Real.pi_ne_zero]
    constructor
    · rfl
    · field_simp [Real.pi_ne_zero]
      norm_num
  · norm_num [physicalParker1969CosmologicalParticleReadout]

theorem physical_parker_adiabatic_selection_and_conformal_scope_are_nonvacuous :
    PhysicalParkerAdiabaticSelectionAndConformalScopeAt
        physicalParker1969CosmologicalParticleReadout ∧
      physicalParker1969CosmologicalParticleReadout.radiationScaleExponentValue =
        (1 / 2 : Real) := by
  refine
    ⟨⟨physical_parker_canonical_pair_and_density_are_nonvacuous.1,
      ?_⟩, ?_⟩
  · norm_num [physicalParker1969CosmologicalParticleReadout]
  · norm_num [physicalParker1969CosmologicalParticleReadout]

theorem physical_hawking_positive_collapse_mode_mixing_is_nonvacuous :
    PhysicalCurvedVacuumAndPositiveMixingAt
        physicalHawking1975BlackHoleParticleReadout ∧
      physicalHawking1975BlackHoleParticleReadout.creationNormSquareValue =
        (1 / 2 : Real) / (Real.exp 1 - 1) := by
  obtain ⟨_mode, _state, _mixing, _vacuum, _expansion, _zeroMixing,
      _zeroOccupation, _positiveWithoutProduction, _noProduction,
      _parkerEstablished, hawkingEstablished⟩ :=
    particle_production_distinguishes_vacua_modes_mixing_occupation_and_controls
  have nonvacuous :=
    hawkingProductionControlContext
      |>.established_production_exhibits_nonvacuous_bogoliubov_particle_production
        hawkingEstablished
  have denominatorPositive : 0 < Real.exp (1 : Real) - 1 := by
    linarith [physical_hawking_positive_frequency_exponential_exceeds_one]
  refine ⟨⟨nonvacuous, ?_⟩, ?_⟩
  · norm_num [physicalHawking1975BlackHoleParticleReadout,
      physicalParker1969CosmologicalParticleReadout]
    positivity
  · rfl

theorem physical_hawking_collapse_packet_and_horizon_ray_trace_are_nonvacuous :
    PhysicalHawkingCollapsePacketAndRayTraceAt
        physicalHawking1975BlackHoleParticleReadout ∧
      physicalHawking1975BlackHoleParticleReadout.selectedAdvancedTimeValue =
        (-1 : Real) := by
  refine
    ⟨⟨physical_hawking_positive_collapse_mode_mixing_is_nonvacuous.1,
      ?_⟩, ?_⟩
  · norm_num [physicalHawking1975BlackHoleParticleReadout,
      physicalParker1969CosmologicalParticleReadout,
      Real.pi_pos, Real.pi_ne_zero]
    ring
  · norm_num [physicalHawking1975BlackHoleParticleReadout,
      physicalParker1969CosmologicalParticleReadout]

theorem physical_hawking_greybody_boson_and_fermion_spectra_are_nonvacuous :
    PhysicalHawkingGreybodyBosonAndFermionSpectrumAt
        physicalHawking1975BlackHoleParticleReadout ∧
      physicalHawking1975BlackHoleParticleReadout.greybodyAbsorptionFractionValue =
        (1 / 2 : Real) := by
  have exponentialAboveOne :=
    physical_hawking_positive_frequency_exponential_exceeds_one
  have denominatorNonzero : Real.exp (1 : Real) - 1 ≠ 0 := by
    linarith
  have fermionicBelowBosonic :=
    physical_hawking_fermionic_occupation_is_below_bosonic_occupation
  refine
    ⟨⟨physical_hawking_collapse_packet_and_horizon_ray_trace_are_nonvacuous.1,
      ?_⟩, ?_⟩
  · norm_num [physicalHawking1975BlackHoleParticleReadout,
      physicalParker1969CosmologicalParticleReadout,
      Real.pi_ne_zero, exponentialAboveOne]
    constructor
    · field_simp [denominatorNonzero]
    · constructor
      · field_simp [denominatorNonzero]
      · exact fermionicBelowBosonic
  · norm_num [physicalHawking1975BlackHoleParticleReadout,
      physicalParker1969CosmologicalParticleReadout]

theorem physical_hawking_rotation_flux_and_semiclassical_scope_are_nonvacuous :
    PhysicalHawkingRotationFluxAndSemiclassicalScopeAt
        physicalHawking1975BlackHoleParticleReadout ∧
      physicalHawking1975BlackHoleParticleReadout.shiftedHorizonFrequencyValue =
        (-1 / 4 : Real) := by
  refine
    ⟨⟨physical_hawking_greybody_boson_and_fermion_spectra_are_nonvacuous.1,
      ?_⟩, ?_⟩
  · norm_num [physicalHawking1975BlackHoleParticleReadout,
      physicalParker1969CosmologicalParticleReadout]
  · norm_num [physicalHawking1975BlackHoleParticleReadout,
      physicalParker1969CosmologicalParticleReadout]

theorem zero_bogoliubov_mixing_does_not_create_particles :
    ¬PhysicalCurvedVacuumAndPositiveMixingAt
      physicalParkerZeroMixingClaimedProductionControl := by
  norm_num [PhysicalCurvedVacuumAndPositiveMixingAt,
    physicalParkerZeroMixingClaimedProductionControl,
    physicalParker1969CosmologicalParticleReadout]

theorem positive_occupation_without_particle_interpretation_is_not_production :
    ¬PhysicalCurvedVacuumAndPositiveMixingAt
      physicalParkerPositiveOccupationWithoutInterpretationControl := by
  simp [PhysicalCurvedVacuumAndPositiveMixingAt,
    physicalParkerPositiveOccupationWithoutInterpretationControl,
    physicalParker1969CosmologicalParticleReadout,
    positiveOccupationWithoutProductionModel,
    positiveOccupationWithoutProductionContext,
    physicalCosmologicalProductionContext,
    BogoliubovParticleProductionModel.NonvacuousBogoliubovParticleProductionAt,
    selectedModel, modelAt]

theorem parker_canonical_commutator_requires_bosonic_norm_difference :
    ¬PhysicalParkerCanonicalPairAndDensityAt
      physicalParkerCanonicalNormalizationCollapsedControl := by
  norm_num [PhysicalParkerCanonicalPairAndDensityAt,
    physicalParkerCanonicalNormalizationCollapsedControl,
    physicalParker1969CosmologicalParticleReadout]

theorem parker_pair_creation_requires_opposite_momenta :
    ¬PhysicalParkerCanonicalPairAndDensityAt
      physicalParkerOppositeMomentumPairErasedControl := by
  norm_num [PhysicalParkerCanonicalPairAndDensityAt,
    physicalParkerOppositeMomentumPairErasedControl,
    physicalParker1969CosmologicalParticleReadout]

theorem parker_existing_bosons_stimulate_opposite_momentum_creation :
    physicalParker1969CosmologicalParticleReadout.stimulatedFinalOccupationValue =
          (7 : Real) ∧
      ¬PhysicalParkerCanonicalPairAndDensityAt
        physicalParkerBosonicStimulationErasedControl := by
  norm_num [PhysicalParkerCanonicalPairAndDensityAt,
    physicalParkerBosonicStimulationErasedControl,
    physicalParker1969CosmologicalParticleReadout]

theorem parker_creation_requires_distinct_finite_time_scale_factors :
    ¬PhysicalParkerCanonicalPairAndDensityAt
      physicalParkerExpansionCollapsedToStaticControl := by
  norm_num [PhysicalParkerCanonicalPairAndDensityAt,
    physicalParkerExpansionCollapsedToStaticControl,
    physicalParker1969CosmologicalParticleReadout]

theorem parker_particle_density_requires_radial_momentum_and_volume_normalization :
    ¬PhysicalParkerCanonicalPairAndDensityAt
      physicalParkerDensityNormalizationCollapsedControl := by
  norm_num [PhysicalParkerCanonicalPairAndDensityAt,
    physicalParkerDensityNormalizationCollapsedControl,
    physicalParker1969CosmologicalParticleReadout,
    Real.pi_ne_zero]
  field_simp [Real.pi_ne_zero]
  norm_num

theorem parker_finite_and_infinite_volume_vacua_do_not_share_overlap :
    ¬PhysicalParkerCanonicalPairAndDensityAt
      physicalParkerFiniteInfiniteVacuumOverlapIdentifiedControl := by
  norm_num [PhysicalParkerCanonicalPairAndDensityAt,
    physicalParkerFiniteInfiniteVacuumOverlapIdentifiedControl,
    physicalParker1969CosmologicalParticleReadout]

theorem parker_adiabatic_invariance_does_not_imply_exact_number_conservation :
    ¬PhysicalParkerAdiabaticSelectionAndConformalScopeAt
      physicalParkerAdiabaticInvarianceClaimedExactControl := by
  norm_num [PhysicalParkerAdiabaticSelectionAndConformalScopeAt,
    physicalParkerAdiabaticInvarianceClaimedExactControl,
    physicalParker1969CosmologicalParticleReadout]

theorem parker_particle_selection_requires_an_independent_minimization_postulate :
    ¬PhysicalParkerAdiabaticSelectionAndConformalScopeAt
          physicalParkerMinimizationClaimedCanonicalTheoremControl ∧
      ¬PhysicalParkerAdiabaticSelectionAndConformalScopeAt
        physicalParkerNonminimalParticleCandidateSelectedControl := by
  norm_num [PhysicalParkerAdiabaticSelectionAndConformalScopeAt,
    physicalParkerMinimizationClaimedCanonicalTheoremControl,
    physicalParkerNonminimalParticleCandidateSelectedControl,
    physicalParker1969CosmologicalParticleReadout]

theorem parker_conformal_nonzero_spin_result_does_not_cover_minimal_scalar :
    ¬PhysicalParkerAdiabaticSelectionAndConformalScopeAt
      physicalParkerConformalPhotonIdentifiedWithScalarControl := by
  norm_num [PhysicalParkerAdiabaticSelectionAndConformalScopeAt,
    physicalParkerConformalPhotonIdentifiedWithScalarControl,
    physicalParker1969CosmologicalParticleReadout]

theorem parker_statically_bounded_conformal_result_has_no_arbitrary_extension :
    ¬PhysicalParkerAdiabaticSelectionAndConformalScopeAt
      physicalParkerArbitraryConformalExpansionClaimedProvedControl := by
  norm_num [PhysicalParkerAdiabaticSelectionAndConformalScopeAt,
    physicalParkerArbitraryConformalExpansionClaimedProvedControl,
    physicalParker1969CosmologicalParticleReadout]

theorem parker_radiation_and_dust_friedmann_powers_are_distinct :
    physicalParker1969CosmologicalParticleReadout.radiationScaleExponentValue =
          (1 / 2 : Real) ∧
      physicalParker1969CosmologicalParticleReadout.dustScaleExponentValue =
          (2 / 3 : Real) ∧
        ¬PhysicalParkerAdiabaticSelectionAndConformalScopeAt
          physicalParkerRadiationDustExpansionExponentsIdentifiedControl := by
  norm_num [PhysicalParkerAdiabaticSelectionAndConformalScopeAt,
    physicalParkerRadiationDustExpansionExponentsIdentifiedControl,
    physicalParker1969CosmologicalParticleReadout]

theorem parker_infinite_mass_dust_limit_does_not_cover_finite_mass_species :
    ¬PhysicalParkerAdiabaticSelectionAndConformalScopeAt
      physicalParkerFiniteMassDustNoCreationClaimedControl := by
  norm_num [PhysicalParkerAdiabaticSelectionAndConformalScopeAt,
    physicalParkerFiniteMassDustNoCreationClaimedControl,
    physicalParker1969CosmologicalParticleReadout]

theorem parker_heuristic_creation_feedback_does_not_derive_einstein_equations :
    ¬PhysicalParkerAdiabaticSelectionAndConformalScopeAt
      physicalParkerFeedbackClaimedToDeriveEinsteinControl := by
  norm_num [PhysicalParkerAdiabaticSelectionAndConformalScopeAt,
    physicalParkerFeedbackClaimedToDeriveEinsteinControl,
    physicalParker1969CosmologicalParticleReadout]

theorem hawking_particle_creation_requires_time_dependent_collapse :
    ¬PhysicalHawkingCollapsePacketAndRayTraceAt
          physicalHawkingCollapseFormationErasedControl ∧
      ¬PhysicalHawkingCollapsePacketAndRayTraceAt
        physicalHawkingStaticBackgroundClaimedSufficientControl := by
  simp [PhysicalHawkingCollapsePacketAndRayTraceAt,
    physicalHawkingCollapseFormationErasedControl,
    physicalHawkingStaticBackgroundClaimedSufficientControl,
    physicalHawking1975BlackHoleParticleReadout,
    physicalParker1969CosmologicalParticleReadout]

theorem hawking_thermal_emission_requires_late_finite_high_frequency_packets :
    ¬PhysicalHawkingCollapsePacketAndRayTraceAt
          physicalHawkingLatePacketErasedControl ∧
      ¬PhysicalHawkingCollapsePacketAndRayTraceAt
          physicalHawkingHighFrequencyTraceErasedControl ∧
        ¬PhysicalHawkingCollapsePacketAndRayTraceAt
          physicalHawkingContinuumDivergenceErasedControl := by
  norm_num [PhysicalHawkingCollapsePacketAndRayTraceAt,
    physicalHawkingLatePacketErasedControl,
    physicalHawkingHighFrequencyTraceErasedControl,
    physicalHawkingContinuumDivergenceErasedControl,
    physicalHawking1975BlackHoleParticleReadout,
    physicalParker1969CosmologicalParticleReadout]

theorem hawking_horizon_ray_trace_requires_negative_affine_support :
    ¬PhysicalHawkingCollapsePacketAndRayTraceAt
          physicalHawkingAffineHorizonSignReversedControl ∧
      ¬PhysicalHawkingCollapsePacketAndRayTraceAt
        physicalHawkingLastEscapeSupportErasedControl := by
  constructor
  · intro packet
    rcases packet with
      ⟨_vacuum, _source, _background, _comparison, _mechanism, _model,
        _selectedEvidence, _comparisonEvidence, _collapse, _stationary,
        _positiveFrequency, _highFrequency, _width, _lateTime,
        _backwardPropagation, _finitePacket, _continuum, _occupation,
        _surfaceGravity, _affineScale, affine, _advancedTime, _phase,
        _cutoff⟩
    change Real.exp (-40 * Real.pi) =
      -(1 : Real) * Real.exp (-(2 * Real.pi) * 20) at affine
    have argument : (-(2 * Real.pi) * 20 : Real) = -40 * Real.pi := by
      ring
    rw [argument] at affine
    nlinarith [Real.exp_pos (-40 * Real.pi)]
  · norm_num [PhysicalHawkingCollapsePacketAndRayTraceAt,
      physicalHawkingLastEscapeSupportErasedControl,
      physicalHawking1975BlackHoleParticleReadout,
      physicalParker1969CosmologicalParticleReadout]

theorem hawking_temperature_requires_surface_gravity_over_two_pi :
    ¬PhysicalHawkingGreybodyBosonAndFermionSpectrumAt
      physicalHawkingTemperatureNormalizationCollapsedControl := by
  norm_num [PhysicalHawkingGreybodyBosonAndFermionSpectrumAt,
    physicalHawkingTemperatureNormalizationCollapsedControl,
    physicalHawking1975BlackHoleParticleReadout,
    physicalParker1969CosmologicalParticleReadout,
    Real.pi_ne_zero]

theorem hawking_late_spectrum_requires_nontrivial_greybody_absorption :
    ¬PhysicalHawkingGreybodyBosonAndFermionSpectrumAt
          physicalHawkingGreybodyErasedControl ∧
      ¬PhysicalHawkingGreybodyBosonAndFermionSpectrumAt
        physicalHawkingPerfectBlackbodyClaimedControl := by
  norm_num [PhysicalHawkingGreybodyBosonAndFermionSpectrumAt,
    physicalHawkingGreybodyErasedControl,
    physicalHawkingPerfectBlackbodyClaimedControl,
    physicalHawking1975BlackHoleParticleReadout,
    physicalParker1969CosmologicalParticleReadout]

theorem hawking_coefficient_norm_difference_equals_absorbed_fraction :
    ¬PhysicalHawkingGreybodyBosonAndFermionSpectrumAt
      physicalHawkingCoefficientFluxNormalizationCollapsedControl := by
  norm_num [PhysicalHawkingGreybodyBosonAndFermionSpectrumAt,
    physicalHawkingCoefficientFluxNormalizationCollapsedControl,
    physicalHawking1975BlackHoleParticleReadout,
    physicalParker1969CosmologicalParticleReadout]

theorem hawking_fermionic_flux_reverses_the_bosonic_thermal_sign :
    ¬PhysicalHawkingGreybodyBosonAndFermionSpectrumAt
      physicalHawkingBoseFermiDenominatorIdentifiedControl := by
  intro spectrum
  rcases spectrum with
    ⟨_packet, _species, _comparison, _statistics, _comparisonStatistics,
      _temperature, _positiveTemperature, _argument, _exponential,
      _exponentialAboveOne, _positiveGreybody, _greybodyBelowOne,
      _coefficientRatio, _coefficientDifference, _bosonicOccupation,
      _fermionicOccupation, ordering, _greybody, _perfect,
      _fermionicSign, _massThreshold, _suppression⟩
  norm_num [physicalHawkingBoseFermiDenominatorIdentifiedControl,
    physicalHawking1975BlackHoleParticleReadout,
    physicalParker1969CosmologicalParticleReadout] at ordering

theorem hawking_massive_emission_is_suppressed_below_rest_mass :
    physicalHawking1975BlackHoleParticleReadout.hawkingTemperatureValue <
          physicalHawking1975BlackHoleParticleReadout.massiveSpeciesRestMassValue ∧
      ¬PhysicalHawkingGreybodyBosonAndFermionSpectrumAt
        physicalHawkingMassiveEmissionUnsuppressedControl := by
  norm_num [PhysicalHawkingGreybodyBosonAndFermionSpectrumAt,
    physicalHawkingMassiveEmissionUnsuppressedControl,
    physicalHawking1975BlackHoleParticleReadout,
    physicalParker1969CosmologicalParticleReadout]

theorem hawking_rotating_charged_frequency_keeps_both_chemical_shifts :
    physicalHawking1975BlackHoleParticleReadout.chemicalPotentialValue =
          (5 / 4 : Real) ∧
      ¬PhysicalHawkingRotationFluxAndSemiclassicalScopeAt
          physicalHawkingChargeChemicalPotentialErasedControl ∧
        ¬PhysicalHawkingRotationFluxAndSemiclassicalScopeAt
          physicalHawkingSuperradiantFrequencySignErasedControl := by
  norm_num [PhysicalHawkingRotationFluxAndSemiclassicalScopeAt,
    physicalHawkingChargeChemicalPotentialErasedControl,
    physicalHawkingSuperradiantFrequencySignErasedControl,
    physicalHawking1975BlackHoleParticleReadout,
    physicalParker1969CosmologicalParticleReadout]

theorem hawking_bosonic_superradiance_does_not_extend_to_fermions :
    ¬PhysicalHawkingRotationFluxAndSemiclassicalScopeAt
      physicalHawkingFermionicSuperradianceClaimedControl := by
  norm_num [PhysicalHawkingRotationFluxAndSemiclassicalScopeAt,
    physicalHawkingFermionicSuperradianceClaimedControl,
    physicalHawking1975BlackHoleParticleReadout,
    physicalParker1969CosmologicalParticleReadout]

theorem hawking_outgoing_energy_requires_negative_horizon_flux :
    ¬PhysicalHawkingRotationFluxAndSemiclassicalScopeAt
      physicalHawkingNegativeHorizonFluxErasedControl := by
  norm_num [PhysicalHawkingRotationFluxAndSemiclassicalScopeAt,
    physicalHawkingNegativeHorizonFluxErasedControl,
    physicalHawking1975BlackHoleParticleReadout,
    physicalParker1969CosmologicalParticleReadout]

theorem hawking_integrated_flux_does_not_fix_local_renormalized_stress :
    ¬PhysicalHawkingRotationFluxAndSemiclassicalScopeAt
      physicalHawkingOutgoingFluxClaimedToFixLocalStressControl := by
  norm_num [PhysicalHawkingRotationFluxAndSemiclassicalScopeAt,
    physicalHawkingOutgoingFluxClaimedToFixLocalStressControl,
    physicalHawking1975BlackHoleParticleReadout,
    physicalParker1969CosmologicalParticleReadout]

theorem hawking_virtual_pair_picture_is_not_the_thermal_derivation :
    ¬PhysicalHawkingRotationFluxAndSemiclassicalScopeAt
      physicalHawkingPairPictureClaimedThermalDerivationControl := by
  norm_num [PhysicalHawkingRotationFluxAndSemiclassicalScopeAt,
    physicalHawkingPairPictureClaimedThermalDerivationControl,
    physicalHawking1975BlackHoleParticleReadout,
    physicalParker1969CosmologicalParticleReadout]

theorem hawking_quasi_stationary_approximation_requires_separated_timescales :
    ¬PhysicalHawkingRotationFluxAndSemiclassicalScopeAt
      physicalHawkingQuasiStationaryTimescalesCollapsedControl := by
  norm_num [PhysicalHawkingRotationFluxAndSemiclassicalScopeAt,
    physicalHawkingQuasiStationaryTimescalesCollapsedControl,
    physicalHawking1975BlackHoleParticleReadout,
    physicalParker1969CosmologicalParticleReadout]

theorem hawking_semiclassical_calculation_does_not_determine_planck_endpoint :
    ¬PhysicalHawkingRotationFluxAndSemiclassicalScopeAt
          physicalHawkingPlanckEndpointClaimedSemiclassicalControl ∧
      ¬PhysicalHawkingRotationFluxAndSemiclassicalScopeAt
        physicalHawkingExactQuantumEndpointClaimedControl := by
  norm_num [PhysicalHawkingRotationFluxAndSemiclassicalScopeAt,
    physicalHawkingPlanckEndpointClaimedSemiclassicalControl,
    physicalHawkingExactQuantumEndpointClaimedControl,
    physicalHawking1975BlackHoleParticleReadout,
    physicalParker1969CosmologicalParticleReadout]

theorem curved_particle_source_overclaims_remain_epistemically_open :
    physicalCurvedParticlePossibility.TentativeAt
        physicalCurvedParticleEstablishment
          .canonicalQuantizationDerivesUniqueFiniteTimeParticles
            .parker1969ExpandingEuclideanUniverse ∧
      physicalCurvedParticlePossibility.TentativeAt
          physicalCurvedParticleEstablishment
            .adiabaticInvarianceMeansExactConservation
              .parker1969ExpandingEuclideanUniverse ∧
        physicalCurvedParticlePossibility.TentativeAt
            physicalCurvedParticleEstablishment
              .conformalPhotonResultCoversMinimalScalar
                .parker1969ExpandingEuclideanUniverse ∧
          physicalCurvedParticlePossibility.TentativeAt
              physicalCurvedParticleEstablishment
                .heuristicFeedbackDerivesEinsteinEquations
                  .parker1969ExpandingEuclideanUniverse ∧
            physicalCurvedParticlePossibility.TentativeAt
                physicalCurvedParticleEstablishment
                  .staticBlackHoleWithoutFormationProducesHawkingFlux
                    .hawking1975BlackHoleFormation ∧
              physicalCurvedParticlePossibility.TentativeAt
                  physicalCurvedParticleEstablishment
                    .greybodyAbsorptionIsAlwaysUnity
                      .hawking1975BlackHoleFormation ∧
                physicalCurvedParticlePossibility.TentativeAt
                    physicalCurvedParticleEstablishment
                      .bosonsAndFermionsShareThermalDenominator
                        .hawking1975BlackHoleFormation ∧
                  physicalCurvedParticlePossibility.TentativeAt
                      physicalCurvedParticleEstablishment
                        .fermionsExhibitClassicalSuperradiance
                          .hawking1975BlackHoleFormation ∧
                    physicalCurvedParticlePossibility.TentativeAt
                        physicalCurvedParticleEstablishment
                          .virtualPairPictureDerivesThermalSpectrum
                            .hawking1975BlackHoleFormation ∧
                      physicalCurvedParticlePossibility.TentativeAt
                          physicalCurvedParticleEstablishment
                            .outgoingFluxFixesLocalStressTensor
                              .hawking1975BlackHoleFormation ∧
                        physicalCurvedParticlePossibility.TentativeAt
                            physicalCurvedParticleEstablishment
                              .semiclassicalCalculationDeterminesPlanckEndpoint
                                .hawking1975BlackHoleFormation := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalCurvedParticlePossibility, physicalCurvedParticleEstablishment]

theorem curved_particle_evidence_does_not_establish_distinct_source_overclaims :
    physicalCurvedParticleEvidence.supportsAt
        .canonicalTimeDependentModeTransformation
          .parkerCanonicalBosonicNormalization
            .parker1969ExpandingEuclideanUniverse ∧
      ¬physicalCurvedParticleEvidence.supportsAt
          .canonicalTimeDependentModeTransformation
            .canonicalQuantizationDerivesUniqueFiniteTimeParticles
              .parker1969ExpandingEuclideanUniverse ∧
        physicalCurvedParticleEvidence.supportsAt
            .greybodyWeightedThermalFlux
              .hawkingGreybodyWeightedBosonicSpectrum
                .hawking1975BlackHoleFormation ∧
          ¬physicalCurvedParticleEvidence.supportsAt
              .heuristicPairInterpretation
                .virtualPairPictureDerivesThermalSpectrum
                  .hawking1975BlackHoleFormation := by
  simp [physicalCurvedParticleEvidence]

theorem
    curved_particle_sources_distinguish_cosmological_pairs_horizon_packets_greybody_statistics_and_scope :
    PhysicalParkerAdiabaticSelectionAndConformalScopeAt
        physicalParker1969CosmologicalParticleReadout ∧
      PhysicalHawkingRotationFluxAndSemiclassicalScopeAt
          physicalHawking1975BlackHoleParticleReadout ∧
        physicalParker1969CosmologicalParticleReadout.source ≠
            physicalHawking1975BlackHoleParticleReadout.source ∧
          physicalParker1969CosmologicalParticleReadout.background ≠
              physicalHawking1975BlackHoleParticleReadout.background ∧
            physicalParker1969CosmologicalParticleReadout.mechanism ≠
                physicalHawking1975BlackHoleParticleReadout.mechanism ∧
              physicalParker1969CosmologicalParticleReadout.selectedMomentumValue +
                  physicalParker1969CosmologicalParticleReadout.oppositeMomentumValue =
                    0 ∧
                physicalHawking1975BlackHoleParticleReadout.greybodyAbsorptionFractionValue =
                    (1 / 2 : Real) ∧
                  physicalHawking1975BlackHoleParticleReadout.fermionicOccupationValue <
                      physicalHawking1975BlackHoleParticleReadout.bosonicOccupationValue ∧
                    physicalHawking1975BlackHoleParticleReadout.shiftedHorizonFrequencyValue <
                        0 ∧
                      ¬physicalCurvedParticleEstablishment.establishedAt
                          .semiclassicalCalculationDeterminesPlanckEndpoint
                            .hawking1975BlackHoleFormation := by
  refine
    ⟨physical_parker_adiabatic_selection_and_conformal_scope_are_nonvacuous.1,
      physical_hawking_rotation_flux_and_semiclassical_scope_are_nonvacuous.1,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [physicalParker1969CosmologicalParticleReadout,
      physicalHawking1975BlackHoleParticleReadout]
  · simp [physicalParker1969CosmologicalParticleReadout,
      physicalHawking1975BlackHoleParticleReadout]
  · simp [physicalParker1969CosmologicalParticleReadout,
      physicalHawking1975BlackHoleParticleReadout]
  · norm_num [physicalParker1969CosmologicalParticleReadout]
  · norm_num [physicalHawking1975BlackHoleParticleReadout,
      physicalParker1969CosmologicalParticleReadout]
  · exact physical_hawking_fermionic_occupation_is_below_bosonic_occupation
  · norm_num [physicalHawking1975BlackHoleParticleReadout,
      physicalParker1969CosmologicalParticleReadout]
  · simp [physicalCurvedParticleEstablishment]

end

end Countermodels

end BogoliubovParticleProductionContext

end PhysicsLogic.Framework
