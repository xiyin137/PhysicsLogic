import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.EffectiveTheory
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ReductionAndEmergence

/-!
# Finite-Order Effective Interactions and Full Dynamics

Ordonez-Ray-van Kolck 1995 and both parts of
Epelbaum-Gloeckle-Meissner 1998/1999 independently use the same narrow
technical organization. A low-energy power counting constructs an effective
interaction perturbatively through a declared order, while the full dynamics
is not perturbative and is generated only after iterating that interaction.
The shared context owns the selected dynamics, low-energy regime, and
truncation order; the selected interaction is induced by the context's
order-to-interaction map.

The generic interface does not replace paper-local definitions of nucleons,
pions, diagrams, potentials, Lippmann-Schwinger equations, projectors, or
observables. Source-distinct physical witnesses below nevertheless retain the
actual chiral orders, reducible/irreducible distinction, unitary projection,
regulator choices, fit windows, and dynamical iteration used by the three
papers. The mathematical iteration calculation remains paper-local.
The interface also distinguishes the
finite-order interaction model from the theory using it and the physical
dynamics it represents. That interpretation transfers only the two shared
full-dynamics claims; it does not promote perturbative construction through a
finite order into a property of nature.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ReductionAndEmergence

universe
  uTerm uOrder uRegime uInteraction uDynamics uTheory uWorld uDerivation

/-- The selected finite-order interaction before dynamical iteration. -/
structure FiniteEffectiveInteractionSourceDescription
    (Interaction : Type uInteraction)
    (Order : Type uOrder)
    (Regime : Type uRegime) where
  interaction : Interaction
  order : Order
  regime : Regime

/-- The selected full dynamics generated from the finite interaction. -/
structure IteratedFullDynamicsDescription
    (Dynamics : Type uDynamics)
    (Regime : Type uRegime) where
  dynamics : Dynamics
  regime : Regime

/-- The interaction/dynamics behavior related by the iteration route. -/
structure IteratedFullDynamicsBehavior
    (Interaction : Type uInteraction)
    (Dynamics : Type uDynamics)
    (Regime : Type uRegime) where
  interaction : Interaction
  dynamics : Dynamics
  regime : Regime

/--
The finite-order interaction is a mathematical model selected together with
one dynamics object, order, and regime. Besides those four indices, it retains
exactly the seven semantic families used by the shared route. It stores no proof that the
interaction is complete, physically representative, or dynamically adequate.
-/
structure EffectiveInteractionModel
    (Interaction : Type uInteraction)
    (Dynamics : Type uDynamics)
    (Order : Type uOrder)
    (Regime : Type uRegime) where
  interaction : Interaction
  dynamics : Dynamics
  order : Order
  regime : Regime
  powerCountingNonvacuouslySoundAt : Regime → Prop
  powerCountingCompleteThrough : Regime → Order → Prop
  interactionAt : Order → Interaction
  interactionConstructedPerturbativelyThrough :
    Interaction → Regime → Order → Prop
  fullDynamicsPerturbativeAt : Dynamics → Regime → Prop
  interactionIterationRequiredForAt :
    Interaction → Dynamics → Regime → Prop
  fullDynamicsGeneratedByIterationOf :
    Interaction → Dynamics → Regime → Prop

/--
Proof-free constraint selecting one exact finite-interaction/iteration model.
It stores no power-counting proof, iteration result, route applicability,
mixed organization, or established endpoint.
-/
structure FiniteInteractionIterationConstraint
    (Interaction : Type uInteraction)
    (Dynamics : Type uDynamics)
    (Order : Type uOrder)
    (Regime : Type uRegime) where
  model : EffectiveInteractionModel Interaction Dynamics Order Regime

/--
The selected mixed-dynamics constraint together with one typed paper-local
derivation relation. The relation stores no proof and keeps distinct nuclear
EFT constructions from collapsing into one anonymous iteration route.
-/
structure EffectiveInteractionDynamicsDerivationConstraint
    (Interaction : Type uInteraction)
    (Dynamics : Type uDynamics)
    (Order : Type uOrder)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  interactionConstraint :
    FiniteInteractionIterationConstraint Interaction Dynamics Order Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The situated finite interaction and generated full dynamics explained by the
mixed route. Its fields are selected physical data, not route proofs.
-/
structure MixedEffectiveInteractionDynamicsPhenomenon
    (Interaction : Type uInteraction)
    (Dynamics : Type uDynamics)
    (Order : Type uOrder)
    (Regime : Type uRegime) where
  interaction : Interaction
  dynamics : Dynamics
  order : Order
  regime : Regime

/--
Proof-free provenance for one paper-local effective-interaction derivation.
It retains the exact model and a typed source token, but stores no proof that
the token obtains and no finite-interaction or iterated-dynamics result.
-/
structure EffectiveInteractionDerivationSourceDescription
    (Interaction : Type uInteraction)
    (Dynamics : Type uDynamics)
    (Order : Type uOrder)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model : EffectiveInteractionModel Interaction Dynamics Order Regime
  sourceDerivation : Derivation

/--
The theory role keeps the paper-local theory distinct from its selected
finite-order interaction model.
-/
structure EffectiveInteractionTheory
    (Theory : Type uTheory)
    (Interaction : Type uInteraction)
    (Dynamics : Type uDynamics)
    (Order : Type uOrder)
    (Regime : Type uRegime) where
  theory : Theory
  model : EffectiveInteractionModel Interaction Dynamics Order Regime

/--
The represented physical dynamics remain distinct from both the interaction
model and the theory that uses it.
-/
structure EffectiveInteractionWorld
    (World : Type uWorld)
    (Interaction : Type uInteraction)
    (Dynamics : Type uDynamics)
    (Order : Type uOrder)
    (Regime : Type uRegime) where
  world : World
  model : EffectiveInteractionModel Interaction Dynamics Order Regime

/--
Only the two repeated full-dynamics claims transfer through the shared
interpretation. Finite-order perturbative construction belongs to the model
and its representational setup, not to the represented world.
-/
inductive EffectiveInteractionDynamicsClaim where
  | fullDynamicsRequireNonperturbativeTreatment
  | fullDynamicsGeneratedByIteration
deriving DecidableEq, Repr

/--
The complete technical route remains model-local. In particular,
finite-order perturbative construction is recorded here rather than promoted
to a property of the represented physical world.
-/
inductive EffectiveInteractionTechnicalClaim where
  | selectedEffectiveInteractionSemantics
  | powerCountingNonvacuouslySound
  | powerCountingCompleteThrough
  | interactionConstructedPerturbativelyThrough
  | finiteOrderInteraction
  | fullDynamicsRequireNonperturbativeTreatment
  | iterationRequired
  | fullDynamicsGeneratedByIteration
  | iterativeDynamicsCompletion
  | routeApplicable
  | mixedOrganization
  | establishedOrganization
deriving DecidableEq, Repr

/--
Paper-local interpretation of a finite-order interaction model.

The relations do not prove that the selected interaction belongs to the
theory or represents the physical dynamics. They are explicit bridge
predicates that paper adapters must realize.
-/
structure EffectiveInteractionDynamicsInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Interaction : Type uInteraction)
    (Dynamics : Type uDynamics)
    (Order : Type uOrder)
    (Regime : Type uRegime) where
  theoryUsesEffectiveInteractionModel :
    Theory → EffectiveInteractionModel Interaction Dynamics Order Regime → Prop
  effectiveInteractionModelRepresentsWorld :
    EffectiveInteractionModel Interaction Dynamics Order Regime → World → Prop
  theoryFullDynamicsPerturbativeAt :
    Theory → Dynamics → Regime → Prop
  theoryFullDynamicsGeneratedByIterationOf :
    Theory → Interaction → Dynamics → Regime → Prop
  physicalFullDynamicsPerturbativeAt :
    World → Dynamics → Regime → Prop
  physicalFullDynamicsGeneratedByIterationOf :
    Interaction → Dynamics → World → Regime → Prop

def effectiveInteractionTheoryAt
    {Theory : Type uTheory}
    {Interaction : Type uInteraction}
    {Dynamics : Type uDynamics}
    {Order : Type uOrder}
    {Regime : Type uRegime}
    (theory : Theory)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) :
    EffectiveInteractionTheory Theory Interaction Dynamics Order Regime :=
  ⟨theory, model⟩

def effectiveInteractionWorldAt
    {World : Type uWorld}
    {Interaction : Type uInteraction}
    {Dynamics : Type uDynamics}
    {Order : Type uOrder}
    {Regime : Type uRegime}
    (world : World)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) :
    EffectiveInteractionWorld World Interaction Dynamics Order Regime :=
  ⟨world, model⟩

structure EffectiveInteractionDynamicsContext
    (Term : Type uTerm)
    (Order : Type uOrder)
    (Regime : Type uRegime)
    (Interaction : Type uInteraction)
    (Dynamics : Type uDynamics) where
  selectedRegime : Regime
  selectedOrder : Order
  selectedDynamics : Dynamics
  powerCounting : EffectiveTheory.PowerCountingContext Term Order Regime
  interactionAt : Order → Interaction
  interactionConstructedPerturbativelyThrough :
    Interaction → Regime → Order → Prop
  fullDynamicsPerturbativeAt : Dynamics → Regime → Prop
  interactionIterationRequiredForAt :
    Interaction → Dynamics → Regime → Prop
  fullDynamicsGeneratedByIterationOf :
    Interaction → Dynamics → Regime → Prop

namespace EffectiveInteractionModel

variable
  {Order : Type uOrder}
  {Regime : Type uRegime}
  {Interaction : Type uInteraction}
  {Dynamics : Type uDynamics}

def PowerCountingNonvacuouslySound
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.powerCountingNonvacuouslySoundAt model.regime

def PowerCountingCompleteThrough
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.powerCountingCompleteThrough model.regime model.order

def InteractionConstructedPerturbativelyThrough
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.interactionConstructedPerturbativelyThrough
    model.interaction model.regime model.order

def FiniteOrderInteraction
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.PowerCountingNonvacuouslySound ∧
    model.PowerCountingCompleteThrough ∧
      model.InteractionConstructedPerturbativelyThrough

def FullDynamicsRequireNonperturbativeTreatment
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  ¬model.fullDynamicsPerturbativeAt model.dynamics model.regime

def IterationRequired
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.interactionIterationRequiredForAt
    model.interaction model.dynamics model.regime

def FullDynamicsGeneratedByIteration
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.fullDynamicsGeneratedByIterationOf
    model.interaction model.dynamics model.regime

def IterativeDynamicsCompletion
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.IterationRequired ∧ model.FullDynamicsGeneratedByIteration

def TechnicalRouteApplicable
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.FiniteOrderInteraction ∧
    model.FullDynamicsRequireNonperturbativeTreatment ∧
      model.IterativeDynamicsCompletion

def MixedInteractionDynamicsOrganization
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.InteractionConstructedPerturbativelyThrough ∧
    model.FullDynamicsRequireNonperturbativeTreatment ∧
      model.FullDynamicsGeneratedByIteration

/--
The complete route as a direct proposition on one interaction/dynamics model.

Unlike record equality, this proposition makes the selected interaction,
dynamics, order, and regime participate in the physics claims. The first conjunct also
requires the selected interaction to be the interaction induced by the
selected order. The remaining conjuncts use every retained semantic family:
nonvacuous and complete power counting, perturbative construction of the
finite-order interaction, nonperturbative full dynamics, and completion by
iteration.
-/
def NonvacuousEffectiveInteractionDynamicsAt
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.interactionAt model.order = model.interaction ∧
    model.PowerCountingNonvacuouslySound ∧
      model.PowerCountingCompleteThrough ∧
        model.InteractionConstructedPerturbativelyThrough ∧
          model.FullDynamicsRequireNonperturbativeTreatment ∧
            model.IterationRequired ∧
              model.FullDynamicsGeneratedByIteration

/-- The exact finite-order source description selected by this model. -/
def selectedFiniteEffectiveInteractionSourceDescription
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) :
    FiniteEffectiveInteractionSourceDescription Interaction Order Regime where
  interaction := model.interaction
  order := model.order
  regime := model.regime

/-- The exact full-dynamics description selected by this model. -/
def selectedIteratedFullDynamicsDescription
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) :
    IteratedFullDynamicsDescription Dynamics Regime where
  dynamics := model.dynamics
  regime := model.regime

/-- The exact iteration-generated behavior selected by this model. -/
def selectedIteratedFullDynamicsBehavior
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) :
    IteratedFullDynamicsBehavior Interaction Dynamics Regime where
  interaction := model.interaction
  dynamics := model.dynamics
  regime := model.regime

/-- The proof-free mixed-dynamics constraint selected by one model. -/
def selectedFiniteInteractionIterationConstraint
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) :
    FiniteInteractionIterationConstraint Interaction Dynamics Order Regime where
  model := model

/-- The selected constraint together with one typed source relation. -/
def selectedEffectiveInteractionDynamicsDerivationConstraint
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    EffectiveInteractionDynamicsDerivationConstraint
      Interaction Dynamics Order Regime Derivation where
  interactionConstraint := model.selectedFiniteInteractionIterationConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free situated mixed-dynamics phenomenon selected by one model. -/
def selectedMixedEffectiveInteractionDynamicsPhenomenon
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) :
    MixedEffectiveInteractionDynamicsPhenomenon
      Interaction Dynamics Order Regime where
  interaction := model.interaction
  dynamics := model.dynamics
  order := model.order
  regime := model.regime

/-- The exact model paired with one paper-local derivation token. -/
def selectedEffectiveInteractionDerivationSourceDescription
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation) :
    EffectiveInteractionDerivationSourceDescription
      Interaction Dynamics Order Regime Derivation where
  model := model
  sourceDerivation := sourceDerivation

/-!
The ordinary derivational projection treats the finite-order interaction as
the source and the selected full dynamics as the reduced description.
Realization requires an actual finite interaction, nonperturbative full
dynamics, and a declared need for iteration. Source support is the actual
iteration-generated result; the same result is exhibited by the reduced
description. No theory-wide reduction or unique microscopic recovery is
claimed.
-/
def toDerivationalReductionContext
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) :
    RealizationContext
      (FiniteEffectiveInteractionSourceDescription Interaction Order Regime)
      (IteratedFullDynamicsDescription Dynamics Regime)
      (IteratedFullDynamicsBehavior Interaction Dynamics Regime) where
  realizes := fun source reduced =>
    source = model.selectedFiniteEffectiveInteractionSourceDescription ∧
      reduced = model.selectedIteratedFullDynamicsDescription ∧
        model.FiniteOrderInteraction ∧
          model.FullDynamicsRequireNonperturbativeTreatment ∧
            model.IterationRequired
  microSupports := fun source behavior =>
    source = model.selectedFiniteEffectiveInteractionSourceDescription ∧
      behavior = model.selectedIteratedFullDynamicsBehavior ∧
        model.FullDynamicsGeneratedByIteration
  macroExhibits := fun reduced behavior =>
    reduced = model.selectedIteratedFullDynamicsDescription ∧
      behavior = model.selectedIteratedFullDynamicsBehavior ∧
        model.FullDynamicsGeneratedByIteration

/-- Ordinary derivational reduction from the finite interaction to dynamics. -/
def DirectEffectiveInteractionDerivationalReductionAt
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.toDerivationalReductionContext.DerivationBridge ∧
    model.toDerivationalReductionContext.realizes
        model.selectedFiniteEffectiveInteractionSourceDescription
        model.selectedIteratedFullDynamicsDescription ∧
      model.toDerivationalReductionContext.microSupports
          model.selectedFiniteEffectiveInteractionSourceDescription
          model.selectedIteratedFullDynamicsBehavior ∧
        model.toDerivationalReductionContext.macroExhibits
          model.selectedIteratedFullDynamicsDescription
          model.selectedIteratedFullDynamicsBehavior

/-!
The source-sensitive projection keeps the same reduced description and
behavior but replaces the physical source by the exact model plus one typed
paper-local derivation. Source support requires that derivation to obtain in
addition to the actual iteration-generated dynamics.
-/
def toSourceSensitiveDerivationalReductionContext
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    RealizationContext
      (EffectiveInteractionDerivationSourceDescription
        Interaction Dynamics Order Regime Derivation)
      (IteratedFullDynamicsDescription Dynamics Regime)
      (IteratedFullDynamicsBehavior Interaction Dynamics Regime) where
  realizes := fun source reduced =>
    source =
        model.selectedEffectiveInteractionDerivationSourceDescription
          sourceDerivation ∧
      reduced = model.selectedIteratedFullDynamicsDescription ∧
        model.FiniteOrderInteraction ∧
          model.FullDynamicsRequireNonperturbativeTreatment ∧
            model.IterationRequired
  microSupports := fun source behavior =>
    source =
        model.selectedEffectiveInteractionDerivationSourceDescription
          sourceDerivation ∧
      behavior = model.selectedIteratedFullDynamicsBehavior ∧
        derivationObtains sourceDerivation ∧
          model.FullDynamicsGeneratedByIteration
  macroExhibits := fun reduced behavior =>
    reduced = model.selectedIteratedFullDynamicsDescription ∧
      behavior = model.selectedIteratedFullDynamicsBehavior ∧
        model.FullDynamicsGeneratedByIteration

/-- Source-sensitive derivational reduction of the selected dynamics. -/
def DirectSourceEffectiveInteractionDerivationalReductionAt
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  let sourceContext :=
    model.toSourceSensitiveDerivationalReductionContext
      sourceDerivation derivationObtains
  sourceContext.DerivationBridge ∧
    sourceContext.realizes
        (model.selectedEffectiveInteractionDerivationSourceDescription
          sourceDerivation)
        model.selectedIteratedFullDynamicsDescription ∧
      sourceContext.microSupports
          (model.selectedEffectiveInteractionDerivationSourceDescription
            sourceDerivation)
          model.selectedIteratedFullDynamicsBehavior ∧
        sourceContext.macroExhibits
          model.selectedIteratedFullDynamicsDescription
          model.selectedIteratedFullDynamicsBehavior

end EffectiveInteractionModel

namespace EffectiveInteractionDynamicsContext

variable
  {Term : Type uTerm}
  {Order : Type uOrder}
  {Regime : Type uRegime}
  {Interaction : Type uInteraction}
  {Dynamics : Type uDynamics}

def modelAt
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (dynamics : Dynamics) (regime : Regime) (order : Order) :
    EffectiveInteractionModel Interaction Dynamics Order Regime :=
  {
    interaction := context.interactionAt order
    dynamics := dynamics
    order := order
    regime := regime
    powerCountingNonvacuouslySoundAt :=
      context.powerCounting.NonvacuousSoundAt
    powerCountingCompleteThrough := context.powerCounting.CompleteThrough
    interactionAt := context.interactionAt
    interactionConstructedPerturbativelyThrough :=
      context.interactionConstructedPerturbativelyThrough
    fullDynamicsPerturbativeAt := context.fullDynamicsPerturbativeAt
    interactionIterationRequiredForAt :=
      context.interactionIterationRequiredForAt
    fullDynamicsGeneratedByIterationOf :=
      context.fullDynamicsGeneratedByIterationOf
  }

/-- The unique dynamics, regime, order, and induced interaction selected by one route. -/
def selectedModel
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics) :
    EffectiveInteractionModel Interaction Dynamics Order Regime :=
  context.modelAt
    context.selectedDynamics context.selectedRegime context.selectedOrder

/--
The selected model retains exactly the context's seven route-defining
semantic families at the context-owned dynamics, regime, and order and at
the interaction induced by that order.
-/
def SelectedEffectiveInteractionSemanticsAt
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model = context.selectedModel

def PowerCountingNonvacuouslySoundAt
    (_context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.PowerCountingNonvacuouslySound

def PowerCountingCompleteThroughAt
    (_context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.PowerCountingCompleteThrough

def InteractionConstructedPerturbativelyThroughAt
    (_context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.InteractionConstructedPerturbativelyThrough

def FiniteOrderInteractionAt
    (_context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.FiniteOrderInteraction

/--
The source-local setup needed to interpret a finite-order interaction model:
the exact context-selected model together with an actually constructed,
nonvacuously counted interaction through the selected order.

This setup does not assume that the full dynamics is nonperturbative, that
iteration is required, or that iteration generates the full dynamics.
-/
def FiniteEffectiveInteractionSetupAt
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  context.SelectedEffectiveInteractionSemanticsAt model ∧
    context.FiniteOrderInteractionAt model

def FullDynamicsRequireNonperturbativeTreatmentAt
    (_context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.FullDynamicsRequireNonperturbativeTreatment

def IterationRequiredAt
    (_context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.IterationRequired

def FullDynamicsGeneratedByIterationAt
    (_context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.FullDynamicsGeneratedByIteration

def IterativeDynamicsCompletionAt
    (_context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.IterativeDynamicsCompletion

def MixedInteractionDynamicsRouteAt
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  context.SelectedEffectiveInteractionSemanticsAt model ∧
    model.TechnicalRouteApplicable

/--
The physical organization established by the route: the selected interaction
is constructed perturbatively through the declared order, while the full
dynamics is nonperturbative and is generated by iterating that interaction.
-/
def MixedInteractionDynamicsOrganizationAt
    (_context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  model.MixedInteractionDynamicsOrganization

/--
The established result is output-led: it retains the exact selected model and
the complete nonvacuous interaction/dynamics result. Route applicability and
the mixed organization can be reconstructed from this result, but neither is
used as a proxy for the result itself.
-/
def EstablishedMixedInteractionDynamicsAt
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  context.SelectedEffectiveInteractionSemanticsAt model ∧
    model.NonvacuousEffectiveInteractionDynamicsAt

/--
Ordinary structural semantics for one selected finite-interaction route.
The constraint is proof-free and satisfaction requires the complete raw
mixed route; the explained phenomenon retains the selected interaction,
dynamics, order, and regime together with their mixed organization.
-/
def toStructuralExplanationContext
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) :
    StructuralExplanationContext
      (EffectiveInteractionModel Interaction Dynamics Order Regime)
      (FiniteInteractionIterationConstraint Interaction Dynamics Order Regime)
      (MixedEffectiveInteractionDynamicsPhenomenon
        Interaction Dynamics Order Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedFiniteInteractionIterationConstraint ∧
        scope = () ∧
          context.MixedInteractionDynamicsRouteAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon =
          model.selectedMixedEffectiveInteractionDynamicsPhenomenon ∧
        scope = () ∧
          context.MixedInteractionDynamicsOrganizationAt candidate

/-- Ordinary structural explanation of one selected mixed-dynamics route. -/
def DirectStructuralEffectiveInteractionDynamicsExplanationAt
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedMixedEffectiveInteractionDynamicsPhenomenon ()

/--
Source-sensitive structural semantics adds one realized typed paper-local
derivation while retaining the same ordinary route constraint.
-/
def toSourceSensitiveStructuralExplanationContext
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (EffectiveInteractionModel Interaction Dynamics Order Regime)
      (EffectiveInteractionDynamicsDerivationConstraint
        Interaction Dynamics Order Regime Derivation)
      (MixedEffectiveInteractionDynamicsPhenomenon
        Interaction Dynamics Order Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedEffectiveInteractionDynamicsDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedFiniteInteractionIterationConstraint
                scope
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive structural explanation of one selected mixed route. -/
def DirectSourceStructuralEffectiveInteractionDynamicsExplanationAt
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedMixedEffectiveInteractionDynamicsPhenomenon ()

/-- Proposition-valued semantics of every model-local technical claim. -/
def TechnicalClaimHoldsAt
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) :
    EffectiveInteractionTechnicalClaim → Prop
  | .selectedEffectiveInteractionSemantics =>
      context.SelectedEffectiveInteractionSemanticsAt model
  | .powerCountingNonvacuouslySound =>
      context.PowerCountingNonvacuouslySoundAt model
  | .powerCountingCompleteThrough =>
      context.PowerCountingCompleteThroughAt model
  | .interactionConstructedPerturbativelyThrough =>
      context.InteractionConstructedPerturbativelyThroughAt model
  | .finiteOrderInteraction =>
      context.FiniteOrderInteractionAt model
  | .fullDynamicsRequireNonperturbativeTreatment =>
      context.FullDynamicsRequireNonperturbativeTreatmentAt model
  | .iterationRequired =>
      context.IterationRequiredAt model
  | .fullDynamicsGeneratedByIteration =>
      context.FullDynamicsGeneratedByIterationAt model
  | .iterativeDynamicsCompletion =>
      context.IterativeDynamicsCompletionAt model
  | .routeApplicable =>
      context.MixedInteractionDynamicsRouteAt model
  | .mixedOrganization =>
      context.MixedInteractionDynamicsOrganizationAt model
  | .establishedOrganization =>
      context.EstablishedMixedInteractionDynamicsAt model

/--
The two shared conclusions that may transfer from the finite-order model to
the paper-local theory and represented physical dynamics.
-/
def DynamicsClaimHoldsAt
    (_context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime)
    (dynamics : Dynamics) (regime : Regime) :
    EffectiveInteractionDynamicsClaim → Prop
  | .fullDynamicsRequireNonperturbativeTreatment =>
      model.dynamics = dynamics ∧ model.regime = regime ∧
        model.FullDynamicsRequireNonperturbativeTreatment
  | .fullDynamicsGeneratedByIteration =>
      model.dynamics = dynamics ∧ model.regime = regime ∧
        model.FullDynamicsGeneratedByIteration

/--
Interpret the selected finite-order interaction without identifying it with
the theory or the represented physical dynamics.

`modelOf` and `represents` require the finite-interaction setup and explicit
paper-local bridges. Model entailment likewise fixes the exact selected
semantics before exposing either transferable full-dynamics claim. Grounding
does not assume nonperturbative full dynamics, an iteration requirement, an
iteration result, route applicability, or the established output.
-/
def toTheoryModelContext
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveInteractionDynamicsInterpretation
        Theory World Interaction Dynamics Order Regime) :
    TheoryModelContext
      (EffectiveInteractionWorld World Interaction Dynamics Order Regime)
      (EffectiveInteractionTheory Theory Interaction Dynamics Order Regime)
      (EffectiveInteractionModel Interaction Dynamics Order Regime)
      EffectiveInteractionDynamicsClaim
      (Dynamics × Regime) where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.FiniteEffectiveInteractionSetupAt model ∧
        interpretation.theoryUsesEffectiveInteractionModel
          theoryUse.theory model
  represents model representedWorld situation :=
    representedWorld.model = model ∧
      model.dynamics = situation.1 ∧
        model.regime = situation.2 ∧
        context.FiniteEffectiveInteractionSetupAt model ∧
          interpretation.effectiveInteractionModelRepresentsWorld
            model representedWorld.world
  modelEntails model claim situation :=
    context.SelectedEffectiveInteractionSemanticsAt model ∧
      context.DynamicsClaimHoldsAt
        model situation.1 situation.2 claim
  theoryEntails theoryUse claim situation :=
    theoryUse.model.dynamics = situation.1 ∧
      theoryUse.model.regime = situation.2 ∧
        interpretation.theoryUsesEffectiveInteractionModel
          theoryUse.theory theoryUse.model ∧
        match claim with
        | .fullDynamicsRequireNonperturbativeTreatment =>
            ¬interpretation.theoryFullDynamicsPerturbativeAt
              theoryUse.theory theoryUse.model.dynamics
                theoryUse.model.regime
        | .fullDynamicsGeneratedByIteration =>
            interpretation.theoryFullDynamicsGeneratedByIterationOf
              theoryUse.theory theoryUse.model.interaction
                theoryUse.model.dynamics theoryUse.model.regime
  trueIn representedWorld claim situation :=
    representedWorld.model.dynamics = situation.1 ∧
      representedWorld.model.regime = situation.2 ∧
        interpretation.effectiveInteractionModelRepresentsWorld
          representedWorld.model representedWorld.world ∧
        match claim with
        | .fullDynamicsRequireNonperturbativeTreatment =>
            ¬interpretation.physicalFullDynamicsPerturbativeAt
              representedWorld.world representedWorld.model.dynamics
                representedWorld.model.regime
        | .fullDynamicsGeneratedByIteration =>
            interpretation.physicalFullDynamicsGeneratedByIterationOf
              representedWorld.model.interaction representedWorld.model.dynamics
                representedWorld.world representedWorld.model.regime

/--
The selected interaction model is grounded only when all of its shared
full-dynamics conclusions transfer to the selected theory and are sound for
the represented physical dynamics.
-/
def TheoryModelGroundingAt
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveInteractionDynamicsInterpretation
        Theory World Interaction Dynamics Order Regime)
    (theory : Theory)
    (world : World)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory
        model
        (effectiveInteractionTheoryAt theory model)
        (model.dynamics, model.regime)) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model
        (effectiveInteractionWorldAt world model)
        (model.dynamics, model.regime))

def TheoryModelGroundedMixedInteractionDynamicsAt
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveInteractionDynamicsInterpretation
        Theory World Interaction Dynamics Order Regime)
    (theory : Theory)
    (world : World)
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime) : Prop :=
  context.EstablishedMixedInteractionDynamicsAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

theorem finite_interaction_and_iteration_make_mixed_route_applicable
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (selected : context.SelectedEffectiveInteractionSemanticsAt model)
    (finite : context.FiniteOrderInteractionAt model)
    (nonperturbative :
      context.FullDynamicsRequireNonperturbativeTreatmentAt model)
    (iteration :
      context.IterativeDynamicsCompletionAt model) :
    context.MixedInteractionDynamicsRouteAt model :=
  ⟨selected, finite, nonperturbative, iteration⟩

/--
The complete raw mixed route structurally explains the selected finite-order
interaction/nonperturbative-dynamics organization without consuming an
established endpoint or derivational-reduction wrapper.
-/
theorem
    applicable_mixed_route_realizes_structural_effective_interaction_dynamics_explanation
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (applicable : context.MixedInteractionDynamicsRouteAt model) :
    context.DirectStructuralEffectiveInteractionDynamicsExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedFiniteInteractionIterationConstraint
      model.selectedMixedEffectiveInteractionDynamicsPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedScope, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        ⟨candidateRoute.2.1.2.2, candidateRoute.2.2.1,
          candidateRoute.2.2.2.2⟩⟩

/--
A realized typed paper derivation and complete raw mixed route explain the
selected organization without consuming an established endpoint, ordinary
explanation, or derivational-reduction wrapper.
-/
theorem
    source_derivation_and_applicable_mixed_route_realize_source_structural_effective_interaction_dynamics_explanation
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.MixedInteractionDynamicsRouteAt model) :
    context.DirectSourceStructuralEffectiveInteractionDynamicsExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedEffectiveInteractionDynamicsDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedMixedEffectiveInteractionDynamicsPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        ⟨candidateRoute.2.1.2.2, candidateRoute.2.2.1,
          candidateRoute.2.2.2.2⟩⟩

/-- Source-sensitive explanation exposes its typed paper derivation. -/
theorem
    source_structural_effective_interaction_dynamics_explanation_exposes_derivation
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralEffectiveInteractionDynamicsExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_effective_interaction_dynamics_explanation_entails_ordinary_explanation
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralEffectiveInteractionDynamicsExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralEffectiveInteractionDynamicsExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_mixed_route_realizes_structural_effective_interaction_dynamics_explanation
        satisfies.2.2.2.2.2.2.2

/-- Structural explanation exposes the selected mixed organization. -/
theorem
    structural_effective_interaction_dynamics_explanation_exposes_mixed_organization
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (explanation :
      context.DirectStructuralEffectiveInteractionDynamicsExplanationAt model) :
    context.MixedInteractionDynamicsOrganizationAt model := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedMixedEffectiveInteractionDynamicsPhenomenon ()
        explanation
  exact obtains.2.2.2

/-- Structural explanation retains enough route data to establish the output. -/
theorem
    structural_effective_interaction_dynamics_explanation_entails_established_organization
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (explanation :
      context.DirectStructuralEffectiveInteractionDynamicsExplanationAt model) :
    context.EstablishedMixedInteractionDynamicsAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies.2.2.2 with
    ⟨selected, finite, nonperturbative, iteration⟩
  rcases selected with rfl
  exact
    ⟨rfl, rfl, finite.1, finite.2.1, finite.2.2,
      nonperturbative, iteration.1, iteration.2⟩

/--
The raw mixed route realizes the ordinary finite-interaction derivational
reduction before an established result is packaged.
-/
theorem applicable_mixed_route_realizes_effective_interaction_derivational_reduction
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (applicable : context.MixedInteractionDynamicsRouteAt model) :
    model.DirectEffectiveInteractionDerivationalReductionAt := by
  have finite := applicable.2.1
  have nonperturbative := applicable.2.2.1
  have required := applicable.2.2.2.1
  have generated := applicable.2.2.2.2
  refine
    ⟨?_, ⟨rfl, rfl, finite, nonperturbative, required⟩,
      ⟨rfl, rfl, generated⟩, ⟨rfl, rfl, generated⟩⟩
  intro source reduced behavior realizes supports
  rcases realizes with
    ⟨rfl, rfl, _candidateFinite, _candidateNonperturbative,
      _candidateRequired⟩
  rcases supports with ⟨_selectedSource, rfl, candidateGenerated⟩
  exact ⟨rfl, rfl, candidateGenerated⟩

/--
A realized paper-local derivation plus the raw mixed route realizes the
source-sensitive reduction. No established or nonvacuous endpoint is an
input.
-/
theorem
    source_derivation_and_applicable_mixed_route_realize_source_effective_interaction_derivational_reduction
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.MixedInteractionDynamicsRouteAt model) :
    model.DirectSourceEffectiveInteractionDerivationalReductionAt
      sourceDerivation derivationObtains := by
  have finite := applicable.2.1
  have nonperturbative := applicable.2.2.1
  have required := applicable.2.2.2.1
  have generated := applicable.2.2.2.2
  refine
    ⟨?_, ⟨rfl, rfl, finite, nonperturbative, required⟩,
      ⟨rfl, rfl, sourceRealized, generated⟩,
      ⟨rfl, rfl, generated⟩⟩
  intro source reduced behavior realizes supports
  rcases realizes with
    ⟨rfl, rfl, _candidateFinite, _candidateNonperturbative,
      _candidateRequired⟩
  rcases supports with
    ⟨_selectedSource, rfl, _sourceRealized, candidateGenerated⟩
  exact ⟨rfl, rfl, candidateGenerated⟩

/-- A source-sensitive reduction exposes its paper-local derivation. -/
theorem source_effective_interaction_reduction_exposes_source_derivation
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (sourceReduction :
      model.DirectSourceEffectiveInteractionDerivationalReductionAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation :=
  sourceReduction.2.2.1.2.2.1

/-- Forgetting paper provenance recovers the ordinary reduction. -/
theorem source_effective_interaction_reduction_entails_ordinary_reduction
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (sourceReduction :
      model.DirectSourceEffectiveInteractionDerivationalReductionAt
        sourceDerivation derivationObtains) :
    model.DirectEffectiveInteractionDerivationalReductionAt := by
  rcases sourceReduction with
    ⟨_sourceBridge, sourceRealizes, sourceSupports, _sourceExhibits⟩
  rcases sourceRealizes with
    ⟨_selectedSource, _selectedReduced, finite, nonperturbative, required⟩
  rcases sourceSupports with
    ⟨_sourceAgain, _selectedBehavior, _sourceRealized, generated⟩
  refine
    ⟨?_, ⟨rfl, rfl, finite, nonperturbative, required⟩,
      ⟨rfl, rfl, generated⟩, ⟨rfl, rfl, generated⟩⟩
  intro source reduced behavior realizes supports
  rcases realizes with
    ⟨rfl, rfl, _candidateFinite, _candidateNonperturbative,
      _candidateRequired⟩
  rcases supports with ⟨_selectedSource, rfl, candidateGenerated⟩
  exact ⟨rfl, rfl, candidateGenerated⟩

/-- Source-sensitive reduction exposes the selected generated behavior. -/
theorem source_effective_interaction_reduction_exposes_generated_dynamics
    (model : EffectiveInteractionModel Interaction Dynamics Order Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (sourceReduction :
      model.DirectSourceEffectiveInteractionDerivationalReductionAt
        sourceDerivation derivationObtains) :
    (model.toSourceSensitiveDerivationalReductionContext
      sourceDerivation derivationObtains).macroExhibits
        model.selectedIteratedFullDynamicsDescription
        model.selectedIteratedFullDynamicsBehavior :=
  sourceReduction.2.2.2

theorem applicable_mixed_route_establishes_interaction_dynamics_organization
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (applicable :
      context.MixedInteractionDynamicsRouteAt model) :
    context.EstablishedMixedInteractionDynamicsAt model := by
  rcases applicable.1 with rfl
  exact
    ⟨rfl, rfl, applicable.2.1.1, applicable.2.1.2.1,
      applicable.2.1.2.2, applicable.2.2.1,
      applicable.2.2.2.1, applicable.2.2.2.2⟩

theorem established_mixed_interaction_dynamics_iff_selected_nonvacuous
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime} :
    context.EstablishedMixedInteractionDynamicsAt model ↔
      context.SelectedEffectiveInteractionSemanticsAt model ∧
        model.NonvacuousEffectiveInteractionDynamicsAt :=
  Iff.rfl

/--
An established mixed route realizes the direct nonvacuous model proposition,
including coherence between the selected order and selected interaction.
-/
theorem established_organization_exhibits_nonvacuous_effective_interaction_route
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (established :
      context.EstablishedMixedInteractionDynamicsAt model) :
    model.NonvacuousEffectiveInteractionDynamicsAt :=
  established.2

theorem established_organization_realizes_every_shared_technical_claim
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (established :
      context.EstablishedMixedInteractionDynamicsAt model) :
    ∀ claim, context.TechnicalClaimHoldsAt model claim := by
  have result := established.2
  have finite : context.FiniteOrderInteractionAt model :=
    ⟨result.2.1, result.2.2.1, result.2.2.2.1⟩
  have iteration : context.IterativeDynamicsCompletionAt model :=
    ⟨result.2.2.2.2.2.1, result.2.2.2.2.2.2⟩
  have route : context.MixedInteractionDynamicsRouteAt model :=
    ⟨established.1, finite, result.2.2.2.2.1, iteration⟩
  have organization : context.MixedInteractionDynamicsOrganizationAt model :=
    ⟨result.2.2.2.1, result.2.2.2.2.1,
      result.2.2.2.2.2.2⟩
  intro claim
  cases claim with
  | selectedEffectiveInteractionSemantics => exact established.1
  | powerCountingNonvacuouslySound => exact result.2.1
  | powerCountingCompleteThrough => exact result.2.2.1
  | interactionConstructedPerturbativelyThrough =>
      exact result.2.2.2.1
  | finiteOrderInteraction => exact finite
  | fullDynamicsRequireNonperturbativeTreatment =>
      exact result.2.2.2.2.1
  | iterationRequired => exact result.2.2.2.2.2.1
  | fullDynamicsGeneratedByIteration => exact result.2.2.2.2.2.2
  | iterativeDynamicsCompletion => exact iteration
  | routeApplicable => exact route
  | mixedOrganization => exact organization
  | establishedOrganization => exact established

theorem established_organization_realizes_every_shared_dynamics_claim
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (established :
      context.EstablishedMixedInteractionDynamicsAt model) :
    ∀ claim,
      context.DynamicsClaimHoldsAt
        model model.dynamics model.regime claim := by
  intro claim
  cases claim with
  | fullDynamicsRequireNonperturbativeTreatment =>
      exact ⟨rfl, rfl, established.2.2.2.2.2.1⟩
  | fullDynamicsGeneratedByIteration =>
      exact ⟨rfl, rfl, established.2.2.2.2.2.2.2⟩

/--
Ground a source-established finite-order interaction setup through explicit
paper-local theory and world bridges. The two claim transfers are conditional
on model entailment. No nonperturbative-dynamics, iteration,
route-applicability, or established-result premise is used.
-/
theorem theory_model_inputs_establish_grounding
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveInteractionDynamicsInterpretation
        Theory World Interaction Dynamics Order Regime)
    {theory : Theory}
    {world : World}
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (setup : context.FiniteEffectiveInteractionSetupAt model)
    (theoryUse :
      interpretation.theoryUsesEffectiveInteractionModel theory model)
    (worldRepresentation :
      interpretation.effectiveInteractionModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.DynamicsClaimHoldsAt
            model model.dynamics model.regime claim →
          match claim with
          | .fullDynamicsRequireNonperturbativeTreatment =>
              ¬interpretation.theoryFullDynamicsPerturbativeAt
                theory model.dynamics model.regime
          | .fullDynamicsGeneratedByIteration =>
              interpretation.theoryFullDynamicsGeneratedByIterationOf
                theory model.interaction model.dynamics model.regime)
    (physicalTransfer :
      ∀ claim,
        context.DynamicsClaimHoldsAt
            model model.dynamics model.regime claim →
          match claim with
          | .fullDynamicsRequireNonperturbativeTreatment =>
              ¬interpretation.physicalFullDynamicsPerturbativeAt
                world model.dynamics model.regime
          | .fullDynamicsGeneratedByIteration =>
              interpretation.physicalFullDynamicsGeneratedByIterationOf
                model.interaction model.dynamics world model.regime) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (effectiveInteractionTheoryAt theory model)
          (model.dynamics, model.regime) ∧
      semantics.ModelConclusionsAreWorldSound
        model (effectiveInteractionWorldAt world model)
          (model.dynamics, model.regime)
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim modelConclusion
      exact
        ⟨rfl, rfl, theoryUse,
          theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, rfl, rfl, setup, worldRepresentation⟩
    · intro claim modelConclusion
      exact
        ⟨rfl, rfl, worldRepresentation,
          physicalTransfer claim modelConclusion.2⟩

theorem established_organization_and_grounding_establish_theory_model_grounded_dynamics
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveInteractionDynamicsInterpretation
        Theory World Interaction Dynamics Order Regime)
    {theory : Theory}
    {world : World}
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (established :
      context.EstablishedMixedInteractionDynamicsAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedMixedInteractionDynamicsAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem established_organization_exposes_selected_semantics
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (established :
      context.EstablishedMixedInteractionDynamicsAt model) :
    context.SelectedEffectiveInteractionSemanticsAt model :=
  established.1

/-- An established route fixes the generated dynamics to the context selection. -/
theorem established_organization_exposes_selected_dynamics
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (established :
      context.EstablishedMixedInteractionDynamicsAt model) :
    model.dynamics = context.selectedDynamics := by
  rw [established.1]
  rfl

theorem established_organization_exposes_mixed_organization
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (established :
      context.EstablishedMixedInteractionDynamicsAt model) :
    context.MixedInteractionDynamicsOrganizationAt model :=
  ⟨established.2.2.2.2.1,
    established.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2⟩

theorem established_organization_exposes_finite_order_interaction
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (established :
      context.EstablishedMixedInteractionDynamicsAt model) :
    context.FiniteOrderInteractionAt model :=
  ⟨established.2.2.1,
    established.2.2.2.1,
    established.2.2.2.2.1⟩

theorem established_organization_exposes_nonvacuous_power_counting
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (established :
      context.EstablishedMixedInteractionDynamicsAt model) :
    context.PowerCountingNonvacuouslySoundAt model :=
  established.2.2.1

theorem established_organization_exposes_iterative_completion
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (established :
      context.EstablishedMixedInteractionDynamicsAt model) :
    context.IterativeDynamicsCompletionAt model :=
  ⟨established.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2⟩

theorem established_organization_excludes_uniform_full_dynamics_perturbation
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (established :
      context.EstablishedMixedInteractionDynamicsAt model) :
    context.FullDynamicsRequireNonperturbativeTreatmentAt model :=
  established.2.2.2.2.2.1

theorem established_organization_exposes_complete_route
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (established :
      context.EstablishedMixedInteractionDynamicsAt model) :
    context.MixedInteractionDynamicsRouteAt model :=
  ⟨established.1,
    ⟨established.2.2.1,
      established.2.2.2.1,
      established.2.2.2.2.1⟩,
    established.2.2.2.2.2.1,
    established.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2⟩

theorem grounded_dynamics_exposes_complete_technical_route
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EffectiveInteractionDynamicsInterpretation
        Theory World Interaction Dynamics Order Regime}
    {theory : Theory}
    {world : World}
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (grounded :
      context.TheoryModelGroundedMixedInteractionDynamicsAt
        interpretation theory world model) :
    context.MixedInteractionDynamicsRouteAt model :=
  context.established_organization_exposes_complete_route grounded.1

theorem grounded_dynamics_exposes_theory_and_world_bridges
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EffectiveInteractionDynamicsInterpretation
        Theory World Interaction Dynamics Order Regime}
    {theory : Theory}
    {world : World}
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (grounded :
      context.TheoryModelGroundedMixedInteractionDynamicsAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_dynamics_transfers_all_full_dynamics_claims_to_theory_and_world
    (context :
      EffectiveInteractionDynamicsContext
        Term Order Regime Interaction Dynamics)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EffectiveInteractionDynamicsInterpretation
        Theory World Interaction Dynamics Order Regime}
    {theory : Theory}
    {world : World}
    {model : EffectiveInteractionModel Interaction Dynamics Order Regime}
    (grounded :
      context.TheoryModelGroundedMixedInteractionDynamicsAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
          |>.theoryEntails
            (effectiveInteractionTheoryAt theory model)
            claim (model.dynamics, model.regime)) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (effectiveInteractionWorldAt world model)
            claim (model.dynamics, model.regime)) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails
          model claim (model.dynamics, model.regime) := by
    exact
      ⟨grounded.1.1,
        context.established_organization_realizes_every_shared_dynamics_claim
          grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model
        (effectiveInteractionTheoryAt theory model)
        claim (model.dynamics, model.regime) modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model
        (effectiveInteractionWorldAt world model)
        claim (model.dynamics, model.regime) modelConclusion grounded.2.2⟩

namespace Countermodels

def nonvacuousCountermodelPowerCounting :
    EffectiveTheory.PowerCountingContext Bool Bool Unit where
  contributesAt := fun term _ order => term = order
  noLaterThan := fun earlier later => earlier = false ∨ later = true
  suppressedRelativeTo := fun _ correction leading =>
    correction = true ∧ leading = false
  retainedThrough := fun term order => term = false ∨ order = true
  resummedAt := fun term _ => term = false
  perturbativeAt := fun term _ => term = true

theorem countermodel_power_counting_is_nonvacuously_sound :
    nonvacuousCountermodelPowerCounting.NonvacuousSoundAt () := by
  constructor
  · intro leading correction leadingOrder correctionOrder
    cases leading <;> cases correction <;>
      cases leadingOrder <;> cases correctionOrder <;>
        simp [nonvacuousCountermodelPowerCounting]
  · exact
      ⟨false, true, false, true, rfl, rfl, Or.inl rfl,
        by simp [nonvacuousCountermodelPowerCounting]⟩

theorem countermodel_power_counting_is_complete_through_leading_order :
    nonvacuousCountermodelPowerCounting.CompleteThrough () false := by
  intro term contributionOrder contributes ordered
  simp [nonvacuousCountermodelPowerCounting] at contributes ordered ⊢
  subst term
  cases contributionOrder <;> simp_all

def constructedWithoutCompletion :
    EffectiveInteractionDynamicsContext Bool Bool Unit Unit Unit where
  selectedRegime := ()
  selectedOrder := false
  selectedDynamics := ()
  powerCounting := nonvacuousCountermodelPowerCounting
  interactionAt := fun _ => ()
  interactionConstructedPerturbativelyThrough := fun _ _ _ => True
  fullDynamicsPerturbativeAt := fun _ _ => False
  interactionIterationRequiredForAt := fun _ _ _ => False
  fullDynamicsGeneratedByIterationOf := fun _ _ _ => False

theorem perturbatively_constructed_interaction_does_not_supply_full_dynamics :
    let model := constructedWithoutCompletion.selectedModel
    constructedWithoutCompletion.InteractionConstructedPerturbativelyThroughAt
        model ∧
      ¬constructedWithoutCompletion.IterativeDynamicsCompletionAt model :=
  ⟨trivial, fun completion => completion.1⟩

def requiredWithoutGeneration :
    EffectiveInteractionDynamicsContext Bool Bool Unit Unit Unit where
  selectedRegime := ()
  selectedOrder := false
  selectedDynamics := ()
  powerCounting := constructedWithoutCompletion.powerCounting
  interactionAt := fun _ => ()
  interactionConstructedPerturbativelyThrough := fun _ _ _ => True
  fullDynamicsPerturbativeAt := fun _ _ => False
  interactionIterationRequiredForAt := fun _ _ _ => True
  fullDynamicsGeneratedByIterationOf := fun _ _ _ => False

theorem iteration_requirement_does_not_perform_iteration_calculation :
    let model := requiredWithoutGeneration.selectedModel
    requiredWithoutGeneration.IterationRequiredAt model ∧
      ¬requiredWithoutGeneration.IterativeDynamicsCompletionAt model :=
  ⟨trivial, fun completion => completion.2⟩

def generatedWithoutFiniteCounting :
    EffectiveInteractionDynamicsContext Bool Bool Unit Unit Unit where
  selectedRegime := ()
  selectedOrder := false
  selectedDynamics := ()
  powerCounting := nonvacuousCountermodelPowerCounting
  interactionAt := fun _ => ()
  interactionConstructedPerturbativelyThrough := fun _ _ _ => False
  fullDynamicsPerturbativeAt := fun _ _ => False
  interactionIterationRequiredForAt := fun _ _ _ => True
  fullDynamicsGeneratedByIterationOf := fun _ _ _ => True

theorem generated_full_dynamics_does_not_supply_finite_order_interaction :
    let model := generatedWithoutFiniteCounting.selectedModel
    generatedWithoutFiniteCounting.IterativeDynamicsCompletionAt model ∧
      ¬generatedWithoutFiniteCounting.FiniteOrderInteractionAt model := by
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  intro finite
  exact finite.2.2

def perturbativeFullDynamics :
    EffectiveInteractionDynamicsContext Bool Bool Unit Unit Unit where
  selectedRegime := ()
  selectedOrder := false
  selectedDynamics := ()
  powerCounting := constructedWithoutCompletion.powerCounting
  interactionAt := fun _ => ()
  interactionConstructedPerturbativelyThrough := fun _ _ _ => True
  fullDynamicsPerturbativeAt := fun _ _ => True
  interactionIterationRequiredForAt := fun _ _ _ => True
  fullDynamicsGeneratedByIterationOf := fun _ _ _ => True

theorem finite_interaction_and_iteration_do_not_imply_nonperturbative_dynamics :
    let model := perturbativeFullDynamics.selectedModel
    perturbativeFullDynamics.FiniteOrderInteractionAt model ∧
      perturbativeFullDynamics.IterativeDynamicsCompletionAt model ∧
      ¬perturbativeFullDynamics.MixedInteractionDynamicsRouteAt model := by
  refine ⟨?_, ⟨trivial, trivial⟩, ?_⟩
  · exact
      ⟨countermodel_power_counting_is_nonvacuously_sound,
        countermodel_power_counting_is_complete_through_leading_order,
        trivial⟩
  · intro route
    exact route.2.2.1 trivial

theorem finite_interaction_and_iteration_do_not_establish_mixed_organization :
    let model := perturbativeFullDynamics.selectedModel
    perturbativeFullDynamics.FiniteOrderInteractionAt model ∧
      perturbativeFullDynamics.IterativeDynamicsCompletionAt model ∧
      ¬perturbativeFullDynamics.MixedInteractionDynamicsOrganizationAt
        model := by
  refine ⟨?_, ⟨trivial, trivial⟩, ?_⟩
  · exact
      ⟨countermodel_power_counting_is_nonvacuously_sound,
        countermodel_power_counting_is_complete_through_leading_order,
        trivial⟩
  · intro organization
    exact organization.2.1 trivial

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def completeTechnicalRoute :
    EffectiveInteractionDynamicsContext Bool Bool Unit Unit Unit where
  selectedRegime := ()
  selectedOrder := false
  selectedDynamics := ()
  powerCounting := constructedWithoutCompletion.powerCounting
  interactionAt := fun _ => ()
  interactionConstructedPerturbativelyThrough := fun _ _ _ => True
  fullDynamicsPerturbativeAt := fun _ _ => False
  interactionIterationRequiredForAt := fun _ _ _ => True
  fullDynamicsGeneratedByIterationOf := fun _ _ _ => True

def theoryRejectsNonperturbativeConclusion :
    EffectiveInteractionDynamicsInterpretation
      TestTheory TestWorld Unit Unit Bool Unit where
  theoryUsesEffectiveInteractionModel := fun _ _ => True
  effectiveInteractionModelRepresentsWorld := fun _ _ => True
  theoryFullDynamicsPerturbativeAt := fun _ _ _ => True
  theoryFullDynamicsGeneratedByIterationOf := fun _ _ _ _ => True
  physicalFullDynamicsPerturbativeAt := fun _ _ _ => False
  physicalFullDynamicsGeneratedByIterationOf := fun _ _ _ _ => True

theorem established_technical_route_does_not_supply_theory_model_grounding :
    let model := completeTechnicalRoute.selectedModel
    completeTechnicalRoute.EstablishedMixedInteractionDynamicsAt model ∧
      ¬completeTechnicalRoute.TheoryModelGroundingAt
        theoryRejectsNonperturbativeConclusion
        .selected .selected model := by
  let model := completeTechnicalRoute.selectedModel
  have finite :
      completeTechnicalRoute.FiniteOrderInteractionAt model := by
    exact
      ⟨countermodel_power_counting_is_nonvacuously_sound,
        countermodel_power_counting_is_complete_through_leading_order,
        trivial⟩
  have route :
      completeTechnicalRoute.MixedInteractionDynamicsRouteAt model :=
    ⟨rfl, finite, id, trivial, trivial⟩
  have established :=
    completeTechnicalRoute
      |>.applicable_mixed_route_establishes_interaction_dynamics_organization
        route
  refine ⟨established, ?_⟩
  intro grounding
  have modelConclusion :=
    completeTechnicalRoute
      |>.established_organization_realizes_every_shared_dynamics_claim
        established
        .fullDynamicsRequireNonperturbativeTreatment
  have theoryConclusion :=
    grounding.1.2
      .fullDynamicsRequireNonperturbativeTreatment
      ⟨established.1, modelConclusion⟩
  exact theoryConclusion.2.2.2 trivial

def physicalClaimsWithoutTechnicalRoute :
    EffectiveInteractionDynamicsContext Bool Bool Unit Unit Unit where
  selectedRegime := ()
  selectedOrder := false
  selectedDynamics := ()
  powerCounting := generatedWithoutFiniteCounting.powerCounting
  interactionAt := fun _ => ()
  interactionConstructedPerturbativelyThrough := fun _ _ _ => False
  fullDynamicsPerturbativeAt := fun _ _ => True
  interactionIterationRequiredForAt := fun _ _ _ => False
  fullDynamicsGeneratedByIterationOf := fun _ _ _ => False

def physicalClaimsInterpretation :
    EffectiveInteractionDynamicsInterpretation
      TestTheory TestWorld Unit Unit Bool Unit where
  theoryUsesEffectiveInteractionModel := fun _ _ => True
  effectiveInteractionModelRepresentsWorld := fun _ _ => True
  theoryFullDynamicsPerturbativeAt := fun _ _ _ => False
  theoryFullDynamicsGeneratedByIterationOf := fun _ _ _ _ => True
  physicalFullDynamicsPerturbativeAt := fun _ _ _ => False
  physicalFullDynamicsGeneratedByIterationOf := fun _ _ _ _ => True

theorem physical_full_dynamics_truth_does_not_reconstruct_interaction_route :
    let model := physicalClaimsWithoutTechnicalRoute.selectedModel
    (physicalClaimsWithoutTechnicalRoute.toTheoryModelContext
        physicalClaimsInterpretation).trueIn
        (effectiveInteractionWorldAt TestWorld.selected model)
        .fullDynamicsRequireNonperturbativeTreatment ((), ()) ∧
      (physicalClaimsWithoutTechnicalRoute.toTheoryModelContext
        physicalClaimsInterpretation).trueIn
        (effectiveInteractionWorldAt TestWorld.selected model)
        .fullDynamicsGeneratedByIteration ((), ()) ∧
      ¬physicalClaimsWithoutTechnicalRoute.MixedInteractionDynamicsRouteAt
        model := by
  refine
    ⟨⟨rfl, rfl, trivial, id⟩,
      ⟨rfl, rfl, trivial, trivial⟩, ?_⟩
  intro route
  exact route.2.1.2.2

theorem theory_and_world_full_dynamics_claims_do_not_reconstruct_interaction_route :
    let model := physicalClaimsWithoutTechnicalRoute.selectedModel
    (∀ claim,
      (physicalClaimsWithoutTechnicalRoute.toTheoryModelContext
          physicalClaimsInterpretation).theoryEntails
          (effectiveInteractionTheoryAt TestTheory.selected model)
          claim ((), ()) ∧
        (physicalClaimsWithoutTechnicalRoute.toTheoryModelContext
          physicalClaimsInterpretation).trueIn
          (effectiveInteractionWorldAt TestWorld.selected model)
          claim ((), ())) ∧
      ¬physicalClaimsWithoutTechnicalRoute.MixedInteractionDynamicsRouteAt
        model := by
  constructor
  · intro claim
    cases claim with
    | fullDynamicsRequireNonperturbativeTreatment =>
        exact
          ⟨⟨rfl, rfl, trivial, id⟩,
            ⟨rfl, rfl, trivial, id⟩⟩
    | fullDynamicsGeneratedByIteration =>
        exact
          ⟨⟨rfl, rfl, trivial, trivial⟩,
            ⟨rfl, rfl, trivial, trivial⟩⟩
  · intro route
    exact route.2.1.2.2

def selectedModelGroundingWithoutTechnicalRoute :
    constructedWithoutCompletion.TheoryModelGroundingAt
      physicalClaimsInterpretation
      .selected .selected
      constructedWithoutCompletion.selectedModel := by
  apply
    constructedWithoutCompletion
      |>.theory_model_inputs_establish_grounding
        physicalClaimsInterpretation
  · exact
      ⟨rfl,
        countermodel_power_counting_is_nonvacuously_sound,
        countermodel_power_counting_is_complete_through_leading_order,
        trivial⟩
  · trivial
  · trivial
  · intro claim _modelConclusion
    cases claim with
    | fullDynamicsRequireNonperturbativeTreatment => exact id
    | fullDynamicsGeneratedByIteration => trivial
  · intro claim _modelConclusion
    cases claim with
    | fullDynamicsRequireNonperturbativeTreatment => exact id
    | fullDynamicsGeneratedByIteration => trivial

theorem theory_model_grounding_does_not_supply_interaction_route :
    constructedWithoutCompletion.TheoryModelGroundingAt
        physicalClaimsInterpretation
        .selected .selected
        constructedWithoutCompletion.selectedModel ∧
      ¬constructedWithoutCompletion.MixedInteractionDynamicsRouteAt
        constructedWithoutCompletion.selectedModel := by
  refine ⟨selectedModelGroundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact route.2.2.2.1

theorem theory_model_grounding_does_not_supply_direct_interaction_dynamics :
    constructedWithoutCompletion.TheoryModelGroundingAt
        physicalClaimsInterpretation
        .selected .selected
        constructedWithoutCompletion.selectedModel ∧
      ¬constructedWithoutCompletion.EstablishedMixedInteractionDynamicsAt
        constructedWithoutCompletion.selectedModel := by
  refine ⟨selectedModelGroundingWithoutTechnicalRoute, ?_⟩
  intro established
  have route :=
    constructedWithoutCompletion
      |>.established_organization_exposes_complete_route established
  exact route.2.2.2.1

def selectedSemanticsPowerCounting :
    EffectiveTheory.PowerCountingContext Bool Bool Bool where
  contributesAt := fun term regime order =>
    regime = false ∧
      ((term = false ∧ order = false) ∨
        (term = true ∧ order = true))
  noLaterThan := fun lower upper => lower = false ∨ upper = true
  suppressedRelativeTo := fun regime correction leading =>
    regime = false ∧ correction = true ∧ leading = false
  retainedThrough := fun term order => term = false ∧ order = false
  resummedAt := fun _ _ => False
  perturbativeAt := fun _ _ => False

theorem selected_semantics_power_counting_is_nonvacuously_sound :
    selectedSemanticsPowerCounting.NonvacuousSoundAt false := by
  constructor
  · intro leading correction leadingOrder correctionOrder
    cases leading <;> cases correction <;>
      cases leadingOrder <;> cases correctionOrder <;>
        simp [selectedSemanticsPowerCounting]
  · exact
      ⟨false, true, false, true,
        by simp [selectedSemanticsPowerCounting,
          EffectiveTheory.PowerCountingContext.StrictContributionComparisonAt]⟩

theorem selected_semantics_power_counting_is_complete_through_selected_order :
    selectedSemanticsPowerCounting.CompleteThrough false false := by
  intro term contributionOrder
  cases term <;> cases contributionOrder <;>
    simp [selectedSemanticsPowerCounting]

def selectedSemanticsContext :
    EffectiveInteractionDynamicsContext Bool Bool Bool Bool Bool where
  selectedRegime := false
  selectedOrder := false
  selectedDynamics := false
  powerCounting := selectedSemanticsPowerCounting
  interactionAt := id
  interactionConstructedPerturbativelyThrough :=
    fun interaction regime order =>
      interaction = false ∧ regime = false ∧ order = false
  fullDynamicsPerturbativeAt := fun dynamics _ => dynamics = true
  interactionIterationRequiredForAt := fun interaction dynamics regime =>
    interaction = false ∧ dynamics = false ∧ regime = false
  fullDynamicsGeneratedByIterationOf := fun interaction dynamics regime =>
    interaction = false ∧ dynamics = false ∧ regime = false

def selectedSemanticsModel :
    EffectiveInteractionModel Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedInteractionModel :
    EffectiveInteractionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with interaction := true }

def changedDynamicsModel :
    EffectiveInteractionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with dynamics := true }

def changedOrderModel :
    EffectiveInteractionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with order := true }

def changedRegimeModel :
    EffectiveInteractionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedNonvacuousPowerCountingModel :
    EffectiveInteractionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      powerCountingNonvacuouslySoundAt := fun _ => False }

def changedPowerCountingCompleteModel :
    EffectiveInteractionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      powerCountingCompleteThrough := fun _ _ => False }

def changedInteractionAtModel :
    EffectiveInteractionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with interactionAt := fun _ => true }

def changedConstructedModel :
    EffectiveInteractionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      interactionConstructedPerturbativelyThrough := fun _ _ _ => False }

def changedFullDynamicsPerturbativeModel :
    EffectiveInteractionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      fullDynamicsPerturbativeAt := fun _ _ => True }

def changedIterationRequiredModel :
    EffectiveInteractionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      interactionIterationRequiredForAt := fun _ _ _ => False }

def changedGenerationModel :
    EffectiveInteractionModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      fullDynamicsGeneratedByIterationOf := fun _ _ _ => False }

theorem selected_semantics_model_realizes_nonvacuous_effective_interaction_route :
    selectedSemanticsModel.NonvacuousEffectiveInteractionDynamicsAt := by
  refine
    ⟨rfl, selected_semantics_power_counting_is_nonvacuously_sound,
      selected_semantics_power_counting_is_complete_through_selected_order,
      ?_, ?_, ?_, ?_⟩ <;>
    simp [EffectiveInteractionModel.InteractionConstructedPerturbativelyThrough,
      EffectiveInteractionModel.FullDynamicsRequireNonperturbativeTreatment,
      EffectiveInteractionModel.IterationRequired,
      EffectiveInteractionModel.FullDynamicsGeneratedByIteration,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

def selectedSemanticsMixedRoute :
    selectedSemanticsContext.MixedInteractionDynamicsRouteAt
      selectedSemanticsModel :=
  ⟨rfl,
    ⟨selected_semantics_model_realizes_nonvacuous_effective_interaction_route.2.1,
      selected_semantics_model_realizes_nonvacuous_effective_interaction_route.2.2.1,
      selected_semantics_model_realizes_nonvacuous_effective_interaction_route.2.2.2.1⟩,
    selected_semantics_model_realizes_nonvacuous_effective_interaction_route.2.2.2.2.1,
    selected_semantics_model_realizes_nonvacuous_effective_interaction_route.2.2.2.2.2.1,
    selected_semantics_model_realizes_nonvacuous_effective_interaction_route.2.2.2.2.2.2⟩

/--
A complete mixed route, established organization, and ordinary reduction do
not manufacture the paper-local derivation that produced the interaction and
iteration argument.
-/
theorem
    completed_mixed_route_and_ordinary_reduction_without_source_derivation_have_no_source_sensitive_reduction :
    selectedSemanticsContext.MixedInteractionDynamicsRouteAt
        selectedSemanticsModel ∧
      selectedSemanticsContext.EstablishedMixedInteractionDynamicsAt
          selectedSemanticsModel ∧
        selectedSemanticsModel.DirectEffectiveInteractionDerivationalReductionAt ∧
          ¬selectedSemanticsModel.DirectSourceEffectiveInteractionDerivationalReductionAt
            () (fun _ : Unit => False) := by
  have route := selectedSemanticsMixedRoute
  have established :=
    selectedSemanticsContext
      |>.applicable_mixed_route_establishes_interaction_dynamics_organization
        route
  have ordinary :=
    selectedSemanticsContext
      |>.applicable_mixed_route_realizes_effective_interaction_derivational_reduction
        route
  refine ⟨route, established, ordinary, ?_⟩
  intro sourced
  exact sourced.2.2.1.2.2.1

theorem selected_semantics_route_realizes_structural_effective_interaction_dynamics_explanation :
    selectedSemanticsContext.DirectStructuralEffectiveInteractionDynamicsExplanationAt
      selectedSemanticsModel :=
  selectedSemanticsContext
    |>.applicable_mixed_route_realizes_structural_effective_interaction_dynamics_explanation
      selectedSemanticsMixedRoute

/--
A complete route, established organization, and ordinary explanation do not
manufacture the paper-local derivation that produced the interaction and
iteration argument.
-/
theorem
    completed_mixed_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    selectedSemanticsContext.MixedInteractionDynamicsRouteAt
        selectedSemanticsModel ∧
      selectedSemanticsContext.EstablishedMixedInteractionDynamicsAt
          selectedSemanticsModel ∧
        selectedSemanticsContext.DirectStructuralEffectiveInteractionDynamicsExplanationAt
            selectedSemanticsModel ∧
          ¬(selectedSemanticsContext
            |>.DirectSourceStructuralEffectiveInteractionDynamicsExplanationAt
              selectedSemanticsModel () (fun _ : Unit => False)) := by
  have route := selectedSemanticsMixedRoute
  have established :=
    selectedSemanticsContext
      |>.applicable_mixed_route_establishes_interaction_dynamics_organization
        route
  have ordinary :=
    selectedSemanticsContext
      |>.applicable_mixed_route_realizes_structural_effective_interaction_dynamics_explanation
        route
  refine ⟨route, established, ordinary, ?_⟩
  intro sourced
  exact
    selectedSemanticsContext
      |>.source_structural_effective_interaction_dynamics_explanation_exposes_derivation
        sourced

inductive SelectedEffectiveInteractionIndex where
  | interaction
  | dynamics
  | order
  | regime
deriving DecidableEq, Repr

def modelWithChangedSelectedEffectiveInteractionIndex :
    SelectedEffectiveInteractionIndex →
      EffectiveInteractionModel Bool Bool Bool Bool
  | .interaction => changedInteractionModel
  | .dynamics => changedDynamicsModel
  | .order => changedOrderModel
  | .regime => changedRegimeModel

inductive EffectiveInteractionRelationComponent where
  | powerCountingSoundness
  | powerCountingCompleteness
  | interactionMap
  | perturbativeConstruction
  | fullDynamicsPerturbativity
  | iterationRequirement
  | iterationGeneration
deriving DecidableEq, Repr

def modelWithChangedEffectiveInteractionRelation :
    EffectiveInteractionRelationComponent →
      EffectiveInteractionModel Bool Bool Bool Bool
  | .powerCountingSoundness => changedNonvacuousPowerCountingModel
  | .powerCountingCompleteness => changedPowerCountingCompleteModel
  | .interactionMap => changedInteractionAtModel
  | .perturbativeConstruction => changedConstructedModel
  | .fullDynamicsPerturbativity => changedFullDynamicsPerturbativeModel
  | .iterationRequirement => changedIterationRequiredModel
  | .iterationGeneration => changedGenerationModel

theorem all_four_selected_effective_interaction_indices_change_route_used_semantics :
    ∀ index : SelectedEffectiveInteractionIndex,
      ¬EffectiveInteractionModel.NonvacuousEffectiveInteractionDynamicsAt
        (modelWithChangedSelectedEffectiveInteractionIndex index) := by
  intro index
  cases index with
  | interaction =>
      intro route
      simpa [modelWithChangedSelectedEffectiveInteractionIndex,
        changedInteractionModel, selectedSemanticsModel,
        selectedSemanticsContext, selectedModel, modelAt] using route.1
  | dynamics =>
      intro route
      exact route.2.2.2.2.1 rfl
  | order =>
      intro route
      simpa [modelWithChangedSelectedEffectiveInteractionIndex,
        changedOrderModel, selectedSemanticsModel,
        selectedSemanticsContext, selectedModel, modelAt] using route.1
  | regime =>
      intro route
      have sound := route.2.1
      change selectedSemanticsPowerCounting.NonvacuousSoundAt true at sound
      rcases sound.2 with
        ⟨leading, correction, leadingOrder, correctionOrder, comparison⟩
      simpa [selectedSemanticsPowerCounting,
        EffectiveTheory.PowerCountingContext.StrictContributionComparisonAt]
        using comparison.1

theorem all_seven_effective_interaction_relation_families_change_route_used_semantics :
    ∀ component : EffectiveInteractionRelationComponent,
      ¬EffectiveInteractionModel.NonvacuousEffectiveInteractionDynamicsAt
        (modelWithChangedEffectiveInteractionRelation component) := by
  intro component
  cases component with
  | powerCountingSoundness =>
      intro route
      simpa [modelWithChangedEffectiveInteractionRelation,
        EffectiveInteractionModel.PowerCountingNonvacuouslySound,
        changedNonvacuousPowerCountingModel] using route.2.1
  | powerCountingCompleteness =>
      intro route
      simpa [modelWithChangedEffectiveInteractionRelation,
        EffectiveInteractionModel.PowerCountingCompleteThrough,
        changedPowerCountingCompleteModel] using route.2.2.1
  | interactionMap =>
      intro route
      simpa [modelWithChangedEffectiveInteractionRelation,
        changedInteractionAtModel, selectedSemanticsModel,
        selectedSemanticsContext, selectedModel, modelAt] using route.1
  | perturbativeConstruction =>
      intro route
      simpa [modelWithChangedEffectiveInteractionRelation,
        EffectiveInteractionModel.InteractionConstructedPerturbativelyThrough,
        changedConstructedModel] using route.2.2.2.1
  | fullDynamicsPerturbativity =>
      intro route
      exact route.2.2.2.2.1 trivial
  | iterationRequirement =>
      intro route
      simpa [modelWithChangedEffectiveInteractionRelation,
        EffectiveInteractionModel.IterationRequired,
        changedIterationRequiredModel] using route.2.2.2.2.2.1
  | iterationGeneration =>
      intro route
      simpa [modelWithChangedEffectiveInteractionRelation,
        EffectiveInteractionModel.FullDynamicsGeneratedByIteration,
        changedGenerationModel] using route.2.2.2.2.2.2

theorem selected_effective_interaction_indices_are_distinct :
    selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedInteractionModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedDynamicsModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedOrderModel) ∧
      ¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.interaction) equal
    simp [changedInteractionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.dynamics) equal
    simp [changedDynamicsModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.order) equal
    simp [changedOrderModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_effective_interaction_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedNonvacuousPowerCountingModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedPowerCountingCompleteModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedInteractionAtModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedConstructedModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedFullDynamicsPerturbativeModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedIterationRequiredModel) ∧
      ¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedGenerationModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changedSound :
        changedNonvacuousPowerCountingModel
          |>.powerCountingNonvacuouslySoundAt false :=
      selected.symm ▸
        selected_semantics_power_counting_is_nonvacuously_sound
    exact changedSound
  · intro selected
    have changedComplete :
        changedPowerCountingCompleteModel
          |>.powerCountingCompleteThrough false false :=
      selected.symm ▸
        selected_semantics_power_counting_is_complete_through_selected_order
    exact changedComplete
  · intro selected
    have changed :=
      congrArg (fun model => model.interactionAt false) selected
    simp [changedInteractionAtModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.interactionConstructedPerturbativelyThrough
            false false false)
        selected
    simp [changedConstructedModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.fullDynamicsPerturbativeAt false false)
        selected
    simp [changedFullDynamicsPerturbativeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.interactionIterationRequiredForAt false false false)
        selected
    simp [changedIterationRequiredModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.fullDynamicsGeneratedByIterationOf false false false)
        selected
    simp [changedGenerationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_effective_interaction_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedInteractionModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedDynamicsModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedOrderModel) ∧
      ¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedRegimeModel) ∧
    ((¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedNonvacuousPowerCountingModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedPowerCountingCompleteModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedInteractionAtModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedConstructedModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedFullDynamicsPerturbativeModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedIterationRequiredModel) ∧
      ¬selectedSemanticsContext.SelectedEffectiveInteractionSemanticsAt
        changedGenerationModel) :=
  ⟨selected_effective_interaction_indices_are_distinct,
    selected_effective_interaction_relations_are_not_semantically_inert⟩

/-- The three independently sourced nuclear-EFT constructions are not interchangeable. -/
inductive PhysicalNuclearSource where
  | ordonezRayVanKolck1995
  | epelbaumGloeckleMeissner1998
  | epelbaumGloeckleMeissner1999
deriving DecidableEq, Repr

inductive PhysicalNuclearInteractionRole where
  | energyDependentOldFashionedIrreduciblePotential
  | hermitianEnergyIndependentUnitaryProjectedPotential
  | regulatedNextToNextToLeadingTwoNucleonPotential
  | reducibleNucleonicIntermediateStateControl
  | nonHermitianBlochHorowitzControl
deriving DecidableEq, Repr

inductive PhysicalNuclearDynamicsRole where
  | gaussianCoordinateSpaceScatteringAndDeuteron
  | formalUnitaryProjectedFewNucleonIteration
  | regulatedMomentumSpaceScatteringAndDeuteron
  | finiteBornApproximationControl
deriving DecidableEq, Repr

inductive PhysicalNuclearTermRole where
  | leadingOnePionExchange
  | derivativeContactOrTwoPionCorrection
deriving DecidableEq, Repr

inductive PhysicalNuclearRegulatorKind where
  | formalProjection
  | gaussianCoordinateTransform
  | sharpMomentumCutoff
  | exponentialMomentumCutoff
deriving DecidableEq, Repr

inductive PhysicalNuclearSourceBridge where
  | commonChiralPionNucleonDegreesOfFreedom
  | irreduciblePotentialExcludesPureNucleonicIntermediateStates
  | reducibleNucleonicGraphsRequireNonperturbativeIteration
  | ordonezEnergyDependentOldFashionedPotential
  | ordonezGaussianCoordinateTransform
  | ordonezPhaseShiftAndDeuteronFitBelow100MeV
  | epelbaum1998OkuboUnitaryPionSectorDecoupling
  | epelbaum1998HermitianEnergyIndependentPotential
  | epelbaum1998LeadingThreeNucleonForceCancellation
  | epelbaum1998NumericalFewNucleonProgramRemainsOpen
  | epelbaum1999NineFittedContactParameters
  | epelbaum1999NLOSharpCutoff500MeV
  | epelbaum1999NNLOSharpCutoff875MeV
  | epelbaum1999ExponentialRegulatorUsesPowerTwo
  | epelbaum1999ContactFitBelow100MeV
  | epelbaum1999HigherWavePredictionsBelow300MeV
  | epelbaum1999DeuteronFromRegulatedLippmannSchwingerIteration
deriving DecidableEq, Repr

inductive PhysicalNuclearInterpretiveClaim where
  | selectedFiniteOrderPotentialEstablished
  | selectedSourceScopedIterationEstablished
  | allLowEnergyConstantsDerivedDirectlyFromQCD
  | finiteOrderPotentialExactlyRegulatorIndependent
  | finiteOrderExpansionConvergesAtEveryEnergy
  | ordonezQuantitativeAgreementAbove100MeV
  | leadingThreeNucleonCancellationPersistsAtEveryOrder
  | fittedTwoNucleonDataDetermineAllManyNucleonForces
deriving DecidableEq, Repr

structure PhysicalNuclearTerm where
  source : PhysicalNuclearSource
  role : PhysicalNuclearTermRole
  chiralPower : Nat
deriving DecidableEq, Repr

structure PhysicalNuclearOrder where
  source : PhysicalNuclearSource
  chiralPower : Nat
deriving DecidableEq, Repr

structure PhysicalNuclearRegime where
  source : PhysicalNuclearSource
  softMomentumMeV : Nat
  breakdownScaleMeV : Nat
  regulatorCutoffMeV : Option Nat
  fittedLaboratoryEnergyUpperMeV : Option Nat
  predictedLaboratoryEnergyUpperMeV : Option Nat
deriving DecidableEq, Repr

structure PhysicalNuclearInteraction where
  source : PhysicalNuclearSource
  role : PhysicalNuclearInteractionRole
  maximumChiralPower : Nat
  onePionExchangePresent : Bool
  twoPionExchangePresent : Bool
  contactOperatorsPresent : Bool
  fittedContactParameterCount : Option Nat
  purelyNucleonicIntermediateStatesPresent : Bool
  energyDependent : Bool
  hermitianEstablished : Bool
  unitaryProjected : Bool
  regulatorKind : PhysicalNuclearRegulatorKind
  regulatorCutoffMeV : Option Nat
  exponentialRegulatorPower : Option Nat
  leadingThreeNucleonCancellationEstablished : Bool
deriving DecidableEq, Repr

structure PhysicalNuclearDynamics where
  source : PhysicalNuclearSource
  role : PhysicalNuclearDynamicsRole
  nucleonCount : Nat
  nonperturbative : Bool
  allOrdersLippmannSchwingerIteration : Bool
  finiteBornTruncationOrder : Option Nat
  regulatorCutoffMeV : Option Nat
  deuteronBoundStateEstablished : Bool
  fittedLaboratoryEnergyUpperMeV : Option Nat
  predictedLaboratoryEnergyUpperMeV : Option Nat
deriving DecidableEq, Repr

def physicalNuclearPowerCounting :
    EffectiveTheory.PowerCountingContext
      PhysicalNuclearTerm PhysicalNuclearOrder PhysicalNuclearRegime where
  contributesAt := fun term regime order =>
    term.source = regime.source ∧
      term.chiralPower = order.chiralPower ∧
        order.source = regime.source
  noLaterThan := fun earlier later =>
    earlier.source = later.source ∧ earlier.chiralPower ≤ later.chiralPower
  suppressedRelativeTo := fun regime correction leading =>
    correction.source = regime.source ∧
      leading.source = regime.source ∧
        leading.chiralPower < correction.chiralPower ∧
          regime.softMomentumMeV < regime.breakdownScaleMeV
  retainedThrough := fun term order =>
    term.source = order.source ∧ term.chiralPower ≤ order.chiralPower
  resummedAt := fun term regime =>
    term.source = regime.source ∧ term.role = .leadingOnePionExchange
  perturbativeAt := fun term regime =>
    term.source = regime.source ∧
      term.role = .derivativeContactOrTwoPionCorrection

theorem physical_nuclear_low_energy_power_counting_is_nonvacuously_sound
    (regime : PhysicalNuclearRegime)
    (soft : regime.softMomentumMeV < regime.breakdownScaleMeV) :
    physicalNuclearPowerCounting.NonvacuousSoundAt regime := by
  constructor
  · intro leading correction leadingOrder correctionOrder
      leadingContribution correctionContribution ordered notReverse
    change
      correction.source = regime.source ∧
        leading.source = regime.source ∧
          leading.chiralPower < correction.chiralPower ∧
            regime.softMomentumMeV < regime.breakdownScaleMeV
    refine ⟨correctionContribution.1, leadingContribution.1, ?_, soft⟩
    have strict : leadingOrder.chiralPower < correctionOrder.chiralPower := by
      apply Nat.lt_of_not_ge
      intro reverse
      exact notReverse ⟨ordered.1.symm, reverse⟩
    simpa [leadingContribution.2.1, correctionContribution.2.1] using strict
  · refine
      ⟨⟨regime.source, .leadingOnePionExchange, 0⟩,
        ⟨regime.source, .derivativeContactOrTwoPionCorrection, 2⟩,
        ⟨regime.source, 0⟩, ⟨regime.source, 2⟩, ?_⟩
    simp [EffectiveTheory.PowerCountingContext.StrictContributionComparisonAt,
      physicalNuclearPowerCounting]

theorem physical_nuclear_power_counting_is_complete_through_every_finite_order
    (regime : PhysicalNuclearRegime)
    (requested : PhysicalNuclearOrder) :
    physicalNuclearPowerCounting.CompleteThrough regime requested := by
  intro term contributionOrder contributes ordered
  change term.source = requested.source ∧
    term.chiralPower ≤ requested.chiralPower
  constructor
  · exact contributes.1.trans (contributes.2.2.symm.trans ordered.1)
  · simpa [contributes.2.1] using ordered.2

def physicalOrdonez1995Regime : PhysicalNuclearRegime where
  source := .ordonezRayVanKolck1995
  softMomentumMeV := 100
  breakdownScaleMeV := 1000
  regulatorCutoffMeV := none
  fittedLaboratoryEnergyUpperMeV := some 100
  predictedLaboratoryEnergyUpperMeV := none

def physicalEpelbaum1998Regime : PhysicalNuclearRegime where
  source := .epelbaumGloeckleMeissner1998
  softMomentumMeV := 100
  breakdownScaleMeV := 1200
  regulatorCutoffMeV := none
  fittedLaboratoryEnergyUpperMeV := none
  predictedLaboratoryEnergyUpperMeV := none

def physicalEpelbaum1999Regime : PhysicalNuclearRegime where
  source := .epelbaumGloeckleMeissner1999
  softMomentumMeV := 100
  breakdownScaleMeV := 1000
  regulatorCutoffMeV := some 875
  fittedLaboratoryEnergyUpperMeV := some 100
  predictedLaboratoryEnergyUpperMeV := some 300

def physicalNuclearRegimeAt : PhysicalNuclearSource → PhysicalNuclearRegime
  | .ordonezRayVanKolck1995 => physicalOrdonez1995Regime
  | .epelbaumGloeckleMeissner1998 => physicalEpelbaum1998Regime
  | .epelbaumGloeckleMeissner1999 => physicalEpelbaum1999Regime

def physicalOrdonez1995Interaction : PhysicalNuclearInteraction where
  source := .ordonezRayVanKolck1995
  role := .energyDependentOldFashionedIrreduciblePotential
  maximumChiralPower := 3
  onePionExchangePresent := true
  twoPionExchangePresent := true
  contactOperatorsPresent := true
  fittedContactParameterCount := none
  purelyNucleonicIntermediateStatesPresent := false
  energyDependent := true
  hermitianEstablished := false
  unitaryProjected := false
  regulatorKind := .gaussianCoordinateTransform
  regulatorCutoffMeV := none
  exponentialRegulatorPower := none
  leadingThreeNucleonCancellationEstablished := false

def physicalEpelbaum1998Interaction : PhysicalNuclearInteraction where
  source := .epelbaumGloeckleMeissner1998
  role := .hermitianEnergyIndependentUnitaryProjectedPotential
  maximumChiralPower := 2
  onePionExchangePresent := true
  twoPionExchangePresent := true
  contactOperatorsPresent := true
  fittedContactParameterCount := none
  purelyNucleonicIntermediateStatesPresent := false
  energyDependent := false
  hermitianEstablished := true
  unitaryProjected := true
  regulatorKind := .formalProjection
  regulatorCutoffMeV := none
  exponentialRegulatorPower := none
  leadingThreeNucleonCancellationEstablished := true

def physicalEpelbaum1999Interaction : PhysicalNuclearInteraction where
  source := .epelbaumGloeckleMeissner1999
  role := .regulatedNextToNextToLeadingTwoNucleonPotential
  maximumChiralPower := 3
  onePionExchangePresent := true
  twoPionExchangePresent := true
  contactOperatorsPresent := true
  fittedContactParameterCount := some 9
  purelyNucleonicIntermediateStatesPresent := false
  energyDependent := false
  hermitianEstablished := true
  unitaryProjected := true
  regulatorKind := .sharpMomentumCutoff
  regulatorCutoffMeV := some 875
  exponentialRegulatorPower := none
  leadingThreeNucleonCancellationEstablished := false

def physicalNuclearInteractionAt :
    PhysicalNuclearSource → PhysicalNuclearInteraction
  | .ordonezRayVanKolck1995 => physicalOrdonez1995Interaction
  | .epelbaumGloeckleMeissner1998 => physicalEpelbaum1998Interaction
  | .epelbaumGloeckleMeissner1999 => physicalEpelbaum1999Interaction

def physicalOrdonez1995Dynamics : PhysicalNuclearDynamics where
  source := .ordonezRayVanKolck1995
  role := .gaussianCoordinateSpaceScatteringAndDeuteron
  nucleonCount := 2
  nonperturbative := true
  allOrdersLippmannSchwingerIteration := true
  finiteBornTruncationOrder := none
  regulatorCutoffMeV := none
  deuteronBoundStateEstablished := true
  fittedLaboratoryEnergyUpperMeV := some 100
  predictedLaboratoryEnergyUpperMeV := none

def physicalEpelbaum1998Dynamics : PhysicalNuclearDynamics where
  source := .epelbaumGloeckleMeissner1998
  role := .formalUnitaryProjectedFewNucleonIteration
  nucleonCount := 2
  nonperturbative := true
  allOrdersLippmannSchwingerIteration := true
  finiteBornTruncationOrder := none
  regulatorCutoffMeV := none
  deuteronBoundStateEstablished := false
  fittedLaboratoryEnergyUpperMeV := none
  predictedLaboratoryEnergyUpperMeV := none

def physicalEpelbaum1999Dynamics : PhysicalNuclearDynamics where
  source := .epelbaumGloeckleMeissner1999
  role := .regulatedMomentumSpaceScatteringAndDeuteron
  nucleonCount := 2
  nonperturbative := true
  allOrdersLippmannSchwingerIteration := true
  finiteBornTruncationOrder := none
  regulatorCutoffMeV := some 875
  deuteronBoundStateEstablished := true
  fittedLaboratoryEnergyUpperMeV := some 100
  predictedLaboratoryEnergyUpperMeV := some 300

def physicalNuclearDynamicsAt : PhysicalNuclearSource → PhysicalNuclearDynamics
  | .ordonezRayVanKolck1995 => physicalOrdonez1995Dynamics
  | .epelbaumGloeckleMeissner1998 => physicalEpelbaum1998Dynamics
  | .epelbaumGloeckleMeissner1999 => physicalEpelbaum1999Dynamics

def physicalNuclearOrderAt (source : PhysicalNuclearSource) : PhysicalNuclearOrder :=
  ⟨source, (physicalNuclearInteractionAt source).maximumChiralPower⟩

def PhysicalLowEnergyNuclearRegimeAt (regime : PhysicalNuclearRegime) : Prop :=
  0 < regime.softMomentumMeV ∧
    regime.softMomentumMeV < regime.breakdownScaleMeV

def PhysicalIrreducibleChiralPotentialAt
    (interaction : PhysicalNuclearInteraction)
    (order : PhysicalNuclearOrder)
    (regime : PhysicalNuclearRegime) : Prop :=
  interaction.source = regime.source ∧
    order.source = regime.source ∧
      interaction.maximumChiralPower = order.chiralPower ∧
        interaction.onePionExchangePresent = true ∧
          interaction.twoPionExchangePresent = true ∧
            interaction.contactOperatorsPresent = true ∧
              interaction.purelyNucleonicIntermediateStatesPresent = false ∧
                PhysicalLowEnergyNuclearRegimeAt regime

def PhysicalNuclearRegulatorConsistencyAt
    (interaction : PhysicalNuclearInteraction)
    (dynamics : PhysicalNuclearDynamics)
    (regime : PhysicalNuclearRegime) : Prop :=
  interaction.regulatorCutoffMeV = regime.regulatorCutoffMeV ∧
    dynamics.regulatorCutoffMeV = regime.regulatorCutoffMeV ∧
      match interaction.regulatorKind with
      | .formalProjection =>
          interaction.regulatorCutoffMeV = none ∧
            interaction.exponentialRegulatorPower = none
      | .gaussianCoordinateTransform =>
          interaction.exponentialRegulatorPower = none
      | .sharpMomentumCutoff =>
          interaction.regulatorCutoffMeV.isSome = true ∧
            interaction.exponentialRegulatorPower = none
      | .exponentialMomentumCutoff =>
          interaction.regulatorCutoffMeV.isSome = true ∧
            interaction.exponentialRegulatorPower = some 2

def PhysicalNonperturbativeNuclearIterationAt
    (interaction : PhysicalNuclearInteraction)
    (dynamics : PhysicalNuclearDynamics)
    (regime : PhysicalNuclearRegime) : Prop :=
  interaction.source = dynamics.source ∧
    dynamics.source = regime.source ∧
      dynamics.nucleonCount = 2 ∧
        dynamics.nonperturbative = true ∧
          dynamics.allOrdersLippmannSchwingerIteration = true ∧
            dynamics.finiteBornTruncationOrder = none ∧
              PhysicalNuclearRegulatorConsistencyAt interaction dynamics regime

def PhysicalSourceSpecificNuclearSubstanceAt
    (source : PhysicalNuclearSource)
    (interaction : PhysicalNuclearInteraction)
    (dynamics : PhysicalNuclearDynamics)
    (regime : PhysicalNuclearRegime) : Prop :=
  match source with
  | .ordonezRayVanKolck1995 =>
      interaction.role = .energyDependentOldFashionedIrreduciblePotential ∧
        interaction.energyDependent = true ∧
          interaction.regulatorKind = .gaussianCoordinateTransform ∧
            dynamics.role = .gaussianCoordinateSpaceScatteringAndDeuteron ∧
              dynamics.deuteronBoundStateEstablished = true ∧
                regime.fittedLaboratoryEnergyUpperMeV = some 100 ∧
                  dynamics.fittedLaboratoryEnergyUpperMeV = some 100
  | .epelbaumGloeckleMeissner1998 =>
      interaction.role = .hermitianEnergyIndependentUnitaryProjectedPotential ∧
        interaction.unitaryProjected = true ∧
          interaction.energyDependent = false ∧
            interaction.hermitianEstablished = true ∧
              interaction.leadingThreeNucleonCancellationEstablished = true ∧
                dynamics.role = .formalUnitaryProjectedFewNucleonIteration ∧
                  dynamics.deuteronBoundStateEstablished = false
  | .epelbaumGloeckleMeissner1999 =>
      interaction.role = .regulatedNextToNextToLeadingTwoNucleonPotential ∧
        interaction.unitaryProjected = true ∧
          interaction.hermitianEstablished = true ∧
            interaction.fittedContactParameterCount = some 9 ∧
              interaction.maximumChiralPower = 3 ∧
                interaction.regulatorCutoffMeV = some 875 ∧
                  dynamics.role = .regulatedMomentumSpaceScatteringAndDeuteron ∧
                    dynamics.deuteronBoundStateEstablished = true ∧
                      regime.fittedLaboratoryEnergyUpperMeV = some 100 ∧
                        regime.predictedLaboratoryEnergyUpperMeV = some 300 ∧
                          dynamics.fittedLaboratoryEnergyUpperMeV = some 100 ∧
                            dynamics.predictedLaboratoryEnergyUpperMeV = some 300

def physicalNuclearInteractionAtOrder
    (source : PhysicalNuclearSource)
    (order : PhysicalNuclearOrder) : PhysicalNuclearInteraction :=
  { physicalNuclearInteractionAt source with
      maximumChiralPower := order.chiralPower }

def physicalNuclearEffectiveInteractionContextAt
    (source : PhysicalNuclearSource) :
    EffectiveInteractionDynamicsContext
      PhysicalNuclearTerm PhysicalNuclearOrder PhysicalNuclearRegime
        PhysicalNuclearInteraction PhysicalNuclearDynamics where
  selectedRegime := physicalNuclearRegimeAt source
  selectedOrder := physicalNuclearOrderAt source
  selectedDynamics := physicalNuclearDynamicsAt source
  powerCounting := physicalNuclearPowerCounting
  interactionAt := physicalNuclearInteractionAtOrder source
  interactionConstructedPerturbativelyThrough :=
    fun interaction regime order =>
      interaction = physicalNuclearInteractionAtOrder source order ∧
        PhysicalIrreducibleChiralPotentialAt interaction order regime
  fullDynamicsPerturbativeAt := fun dynamics _regime =>
    dynamics.nonperturbative = false
  interactionIterationRequiredForAt :=
    PhysicalNonperturbativeNuclearIterationAt
  fullDynamicsGeneratedByIterationOf :=
    fun interaction dynamics regime =>
      PhysicalNonperturbativeNuclearIterationAt interaction dynamics regime ∧
        dynamics.allOrdersLippmannSchwingerIteration = true

def physicalOrdonez1995Context :=
  physicalNuclearEffectiveInteractionContextAt .ordonezRayVanKolck1995

def physicalEpelbaum1998Context :=
  physicalNuclearEffectiveInteractionContextAt .epelbaumGloeckleMeissner1998

def physicalEpelbaum1999Context :=
  physicalNuclearEffectiveInteractionContextAt .epelbaumGloeckleMeissner1999

def physicalNuclearModelAt (source : PhysicalNuclearSource) :
    EffectiveInteractionModel
      PhysicalNuclearInteraction PhysicalNuclearDynamics
        PhysicalNuclearOrder PhysicalNuclearRegime :=
  (physicalNuclearEffectiveInteractionContextAt source).selectedModel

def physicalOrdonez1995Model :=
  physicalNuclearModelAt .ordonezRayVanKolck1995

def physicalEpelbaum1998Model :=
  physicalNuclearModelAt .epelbaumGloeckleMeissner1998

def physicalEpelbaum1999Model :=
  physicalNuclearModelAt .epelbaumGloeckleMeissner1999

def PhysicalSourceNuclearEffectiveDynamicsAt
    (source : PhysicalNuclearSource)
    (model : EffectiveInteractionModel
      PhysicalNuclearInteraction PhysicalNuclearDynamics
        PhysicalNuclearOrder PhysicalNuclearRegime) : Prop :=
  model.interaction.source = source ∧
    model.dynamics.source = source ∧
      model.order.source = source ∧
        model.regime.source = source ∧
          PhysicalIrreducibleChiralPotentialAt
              model.interaction model.order model.regime ∧
            PhysicalNonperturbativeNuclearIterationAt
                model.interaction model.dynamics model.regime ∧
              PhysicalSourceSpecificNuclearSubstanceAt
                  source model.interaction model.dynamics model.regime ∧
                model.NonvacuousEffectiveInteractionDynamicsAt

def physicalNuclearEFTSourceBridges :
    PhysicalNuclearSource → List PhysicalNuclearSourceBridge
  | .ordonezRayVanKolck1995 =>
      [.commonChiralPionNucleonDegreesOfFreedom,
        .irreduciblePotentialExcludesPureNucleonicIntermediateStates,
        .reducibleNucleonicGraphsRequireNonperturbativeIteration,
        .ordonezEnergyDependentOldFashionedPotential,
        .ordonezGaussianCoordinateTransform,
        .ordonezPhaseShiftAndDeuteronFitBelow100MeV]
  | .epelbaumGloeckleMeissner1998 =>
      [.commonChiralPionNucleonDegreesOfFreedom,
        .irreduciblePotentialExcludesPureNucleonicIntermediateStates,
        .reducibleNucleonicGraphsRequireNonperturbativeIteration,
        .epelbaum1998OkuboUnitaryPionSectorDecoupling,
        .epelbaum1998HermitianEnergyIndependentPotential,
        .epelbaum1998LeadingThreeNucleonForceCancellation,
        .epelbaum1998NumericalFewNucleonProgramRemainsOpen]
  | .epelbaumGloeckleMeissner1999 =>
      [.commonChiralPionNucleonDegreesOfFreedom,
        .irreduciblePotentialExcludesPureNucleonicIntermediateStates,
        .reducibleNucleonicGraphsRequireNonperturbativeIteration,
        .epelbaum1998OkuboUnitaryPionSectorDecoupling,
        .epelbaum1998HermitianEnergyIndependentPotential,
        .epelbaum1999NineFittedContactParameters,
        .epelbaum1999NLOSharpCutoff500MeV,
        .epelbaum1999NNLOSharpCutoff875MeV,
        .epelbaum1999ExponentialRegulatorUsesPowerTwo,
        .epelbaum1999ContactFitBelow100MeV,
        .epelbaum1999HigherWavePredictionsBelow300MeV,
        .epelbaum1999DeuteronFromRegulatedLippmannSchwingerIteration]

def physicalNuclearEFTSourceBridgeAt
    (source : PhysicalNuclearSource)
    (bridge : PhysicalNuclearSourceBridge) : Prop :=
  bridge ∈ physicalNuclearEFTSourceBridges source

def physicalNuclearInterpretationPossibility :
    PossibilityStatusContext
      PhysicalNuclearInterpretiveClaim PhysicalNuclearSource where
  consideredPossibleAt := fun claim source =>
    (claim = .allLowEnergyConstantsDerivedDirectlyFromQCD ∧
        source = .ordonezRayVanKolck1995) ∨
      (claim = .finiteOrderPotentialExactlyRegulatorIndependent ∧
          source = .epelbaumGloeckleMeissner1999) ∨
        (claim = .finiteOrderExpansionConvergesAtEveryEnergy ∧
            source = .epelbaumGloeckleMeissner1999) ∨
          (claim = .ordonezQuantitativeAgreementAbove100MeV ∧
              source = .ordonezRayVanKolck1995) ∨
            (claim = .leadingThreeNucleonCancellationPersistsAtEveryOrder ∧
                source = .epelbaumGloeckleMeissner1998) ∨
              (claim = .fittedTwoNucleonDataDetermineAllManyNucleonForces ∧
                  source = .epelbaumGloeckleMeissner1999)

def physicalNuclearInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalNuclearInterpretiveClaim PhysicalNuclearSource where
  establishedAt := fun claim _source =>
    claim = .selectedFiniteOrderPotentialEstablished ∨
      claim = .selectedSourceScopedIterationEstablished

theorem physical_ordonez_1995_irreducible_potential_and_iteration_are_nonvacuous :
    PhysicalSourceNuclearEffectiveDynamicsAt
      .ordonezRayVanKolck1995 physicalOrdonez1995Model := by
  have sound := physical_nuclear_low_energy_power_counting_is_nonvacuously_sound
    physicalOrdonez1995Regime (by decide)
  have complete :=
    physical_nuclear_power_counting_is_complete_through_every_finite_order
      physicalOrdonez1995Regime
        (physicalNuclearOrderAt .ordonezRayVanKolck1995)
  simp [PhysicalSourceNuclearEffectiveDynamicsAt,
    EffectiveInteractionModel.NonvacuousEffectiveInteractionDynamicsAt,
    EffectiveInteractionModel.PowerCountingNonvacuouslySound,
    EffectiveInteractionModel.PowerCountingCompleteThrough,
    EffectiveInteractionModel.InteractionConstructedPerturbativelyThrough,
    EffectiveInteractionModel.FullDynamicsRequireNonperturbativeTreatment,
    EffectiveInteractionModel.IterationRequired,
    EffectiveInteractionModel.FullDynamicsGeneratedByIteration,
    physicalOrdonez1995Model, physicalNuclearModelAt,
    physicalNuclearEffectiveInteractionContextAt, selectedModel, modelAt,
    physicalNuclearInteractionAtOrder, physicalNuclearOrderAt,
    physicalNuclearInteractionAt, physicalNuclearDynamicsAt,
    physicalNuclearRegimeAt, physicalOrdonez1995Interaction,
    physicalOrdonez1995Dynamics, physicalOrdonez1995Regime,
    PhysicalIrreducibleChiralPotentialAt,
    PhysicalLowEnergyNuclearRegimeAt,
    PhysicalNonperturbativeNuclearIterationAt,
    PhysicalNuclearRegulatorConsistencyAt,
    PhysicalSourceSpecificNuclearSubstanceAt]
  exact ⟨sound, complete⟩

theorem physical_epelbaum_1998_unitary_projected_potential_and_iteration_are_nonvacuous :
    PhysicalSourceNuclearEffectiveDynamicsAt
      .epelbaumGloeckleMeissner1998 physicalEpelbaum1998Model := by
  have sound := physical_nuclear_low_energy_power_counting_is_nonvacuously_sound
    physicalEpelbaum1998Regime (by decide)
  have complete :=
    physical_nuclear_power_counting_is_complete_through_every_finite_order
      physicalEpelbaum1998Regime
        (physicalNuclearOrderAt .epelbaumGloeckleMeissner1998)
  simp [PhysicalSourceNuclearEffectiveDynamicsAt,
    EffectiveInteractionModel.NonvacuousEffectiveInteractionDynamicsAt,
    EffectiveInteractionModel.PowerCountingNonvacuouslySound,
    EffectiveInteractionModel.PowerCountingCompleteThrough,
    EffectiveInteractionModel.InteractionConstructedPerturbativelyThrough,
    EffectiveInteractionModel.FullDynamicsRequireNonperturbativeTreatment,
    EffectiveInteractionModel.IterationRequired,
    EffectiveInteractionModel.FullDynamicsGeneratedByIteration,
    physicalEpelbaum1998Model, physicalNuclearModelAt,
    physicalNuclearEffectiveInteractionContextAt, selectedModel, modelAt,
    physicalNuclearInteractionAtOrder, physicalNuclearOrderAt,
    physicalNuclearInteractionAt, physicalNuclearDynamicsAt,
    physicalNuclearRegimeAt, physicalEpelbaum1998Interaction,
    physicalEpelbaum1998Dynamics, physicalEpelbaum1998Regime,
    PhysicalIrreducibleChiralPotentialAt,
    PhysicalLowEnergyNuclearRegimeAt,
    PhysicalNonperturbativeNuclearIterationAt,
    PhysicalNuclearRegulatorConsistencyAt,
    PhysicalSourceSpecificNuclearSubstanceAt]
  exact ⟨sound, complete⟩

theorem physical_epelbaum_1999_regulated_nnlo_potential_and_iteration_are_nonvacuous :
    PhysicalSourceNuclearEffectiveDynamicsAt
      .epelbaumGloeckleMeissner1999 physicalEpelbaum1999Model := by
  have sound := physical_nuclear_low_energy_power_counting_is_nonvacuously_sound
    physicalEpelbaum1999Regime (by decide)
  have complete :=
    physical_nuclear_power_counting_is_complete_through_every_finite_order
      physicalEpelbaum1999Regime
        (physicalNuclearOrderAt .epelbaumGloeckleMeissner1999)
  simp [PhysicalSourceNuclearEffectiveDynamicsAt,
    EffectiveInteractionModel.NonvacuousEffectiveInteractionDynamicsAt,
    EffectiveInteractionModel.PowerCountingNonvacuouslySound,
    EffectiveInteractionModel.PowerCountingCompleteThrough,
    EffectiveInteractionModel.InteractionConstructedPerturbativelyThrough,
    EffectiveInteractionModel.FullDynamicsRequireNonperturbativeTreatment,
    EffectiveInteractionModel.IterationRequired,
    EffectiveInteractionModel.FullDynamicsGeneratedByIteration,
    physicalEpelbaum1999Model, physicalNuclearModelAt,
    physicalNuclearEffectiveInteractionContextAt, selectedModel, modelAt,
    physicalNuclearInteractionAtOrder, physicalNuclearOrderAt,
    physicalNuclearInteractionAt, physicalNuclearDynamicsAt,
    physicalNuclearRegimeAt, physicalEpelbaum1999Interaction,
    physicalEpelbaum1999Dynamics, physicalEpelbaum1999Regime,
    PhysicalIrreducibleChiralPotentialAt,
    PhysicalLowEnergyNuclearRegimeAt,
    PhysicalNonperturbativeNuclearIterationAt,
    PhysicalNuclearRegulatorConsistencyAt,
    PhysicalSourceSpecificNuclearSubstanceAt]
  exact ⟨sound, complete⟩

def physicalEpelbaum1999NLOInteraction :=
  { physicalEpelbaum1999Interaction with
      maximumChiralPower := 2
      regulatorCutoffMeV := some 500 }

def physicalEpelbaum1999NLORegime :=
  { physicalEpelbaum1999Regime with regulatorCutoffMeV := some 500 }

def physicalEpelbaum1999NLODynamics :=
  { physicalEpelbaum1999Dynamics with regulatorCutoffMeV := some 500 }

theorem physical_epelbaum_1999_nlo_and_nnlo_regulators_are_order_distinct :
    PhysicalIrreducibleChiralPotentialAt
        physicalEpelbaum1999NLOInteraction
          ⟨.epelbaumGloeckleMeissner1999, 2⟩
            physicalEpelbaum1999NLORegime ∧
      PhysicalNuclearRegulatorConsistencyAt
          physicalEpelbaum1999NLOInteraction
            physicalEpelbaum1999NLODynamics
              physicalEpelbaum1999NLORegime ∧
        PhysicalIrreducibleChiralPotentialAt
            physicalEpelbaum1999Interaction
              ⟨.epelbaumGloeckleMeissner1999, 3⟩
                physicalEpelbaum1999Regime ∧
          PhysicalNuclearRegulatorConsistencyAt
              physicalEpelbaum1999Interaction
                physicalEpelbaum1999Dynamics
                  physicalEpelbaum1999Regime ∧
            physicalEpelbaum1999NLOInteraction.regulatorCutoffMeV = some 500 ∧
              physicalEpelbaum1999Interaction.regulatorCutoffMeV = some 875 ∧
                physicalEpelbaum1999NLOInteraction.maximumChiralPower <
                  physicalEpelbaum1999Interaction.maximumChiralPower := by
  simp [PhysicalIrreducibleChiralPotentialAt,
    PhysicalLowEnergyNuclearRegimeAt,
    PhysicalNuclearRegulatorConsistencyAt,
    physicalEpelbaum1999NLOInteraction,
    physicalEpelbaum1999NLODynamics,
    physicalEpelbaum1999NLORegime,
    physicalEpelbaum1999Interaction, physicalEpelbaum1999Dynamics,
    physicalEpelbaum1999Regime]

def physicalEpelbaum1999ReduciblePotential :=
  { physicalEpelbaum1999Interaction with
      purelyNucleonicIntermediateStatesPresent := true }

def physicalEpelbaum1998BlochHorowitzSubstitution :=
  { physicalEpelbaum1998Interaction with
      role := .nonHermitianBlochHorowitzControl
      energyDependent := true
      hermitianEstablished := false
      unitaryProjected := false }

def physicalEpelbaum1998UncancelledThreeNucleonPotential :=
  { physicalEpelbaum1998Interaction with
      leadingThreeNucleonCancellationEstablished := false }

def physicalEpelbaum1999MissingPionExchange :=
  { physicalEpelbaum1999Interaction with onePionExchangePresent := false }

def physicalEpelbaum1999MissingContactFit :=
  { physicalEpelbaum1999Interaction with fittedContactParameterCount := none }

def physicalEpelbaum1999WrongRegulatorExponent :=
  { physicalEpelbaum1999Interaction with
      regulatorKind := .exponentialMomentumCutoff
      exponentialRegulatorPower := some 1 }

def physicalEpelbaum1999ExponentialRegulator :=
  { physicalEpelbaum1999Interaction with
      regulatorKind := .exponentialMomentumCutoff
      exponentialRegulatorPower := some 2 }

def physicalEpelbaum1999MismatchedDynamicsCutoff :=
  { physicalEpelbaum1999Dynamics with regulatorCutoffMeV := some 500 }

def physicalEpelbaum1999FiniteBornDynamics :=
  { physicalEpelbaum1999Dynamics with
      role := .finiteBornApproximationControl
      allOrdersLippmannSchwingerIteration := false
      finiteBornTruncationOrder := some 3 }

def physicalEpelbaum1999NoDeuteronDynamics :=
  { physicalEpelbaum1999Dynamics with deuteronBoundStateEstablished := false }

def physicalEpelbaum1999HardMomentumRegime :=
  { physicalEpelbaum1999Regime with softMomentumMeV := 1000 }

def physicalEpelbaum1999OverclaimedFitRegime :=
  { physicalEpelbaum1999Regime with
      fittedLaboratoryEnergyUpperMeV := some 300 }

theorem finite_order_potentials_do_not_authorize_reducible_graphs_or_unregulated_dynamics :
    ¬PhysicalIrreducibleChiralPotentialAt
        physicalEpelbaum1999ReduciblePotential
          (physicalNuclearOrderAt .epelbaumGloeckleMeissner1999)
            physicalEpelbaum1999Regime ∧
      ¬PhysicalIrreducibleChiralPotentialAt
          physicalEpelbaum1999MissingPionExchange
            (physicalNuclearOrderAt .epelbaumGloeckleMeissner1999)
              physicalEpelbaum1999Regime ∧
        ¬PhysicalLowEnergyNuclearRegimeAt
            physicalEpelbaum1999HardMomentumRegime ∧
          ¬PhysicalNonperturbativeNuclearIterationAt
              physicalEpelbaum1999Interaction
                physicalEpelbaum1999FiniteBornDynamics
                  physicalEpelbaum1999Regime ∧
            ¬PhysicalNuclearRegulatorConsistencyAt
                physicalEpelbaum1999Interaction
                  physicalEpelbaum1999MismatchedDynamicsCutoff
                    physicalEpelbaum1999Regime := by
  simp [PhysicalIrreducibleChiralPotentialAt,
    PhysicalLowEnergyNuclearRegimeAt,
    PhysicalNonperturbativeNuclearIterationAt,
    PhysicalNuclearRegulatorConsistencyAt,
    physicalEpelbaum1999ReduciblePotential,
    physicalEpelbaum1999MissingPionExchange,
    physicalEpelbaum1999FiniteBornDynamics,
    physicalEpelbaum1999MismatchedDynamicsCutoff,
    physicalEpelbaum1999HardMomentumRegime,
    physicalEpelbaum1999Interaction, physicalEpelbaum1999Dynamics,
    physicalEpelbaum1999Regime]

theorem unitary_projection_contact_fits_and_regulator_powers_do_not_collapse :
    ¬PhysicalSourceSpecificNuclearSubstanceAt
        .epelbaumGloeckleMeissner1998
          physicalEpelbaum1998BlochHorowitzSubstitution
            physicalEpelbaum1998Dynamics physicalEpelbaum1998Regime ∧
      ¬PhysicalSourceSpecificNuclearSubstanceAt
          .epelbaumGloeckleMeissner1999
            physicalEpelbaum1999MissingContactFit
              physicalEpelbaum1999Dynamics physicalEpelbaum1999Regime ∧
        ¬PhysicalNuclearRegulatorConsistencyAt
            physicalEpelbaum1999WrongRegulatorExponent
              physicalEpelbaum1999Dynamics physicalEpelbaum1999Regime ∧
          PhysicalNuclearRegulatorConsistencyAt
              physicalEpelbaum1999ExponentialRegulator
                physicalEpelbaum1999Dynamics physicalEpelbaum1999Regime ∧
            ¬PhysicalSourceSpecificNuclearSubstanceAt
                .epelbaumGloeckleMeissner1998
                  physicalEpelbaum1998UncancelledThreeNucleonPotential
                    physicalEpelbaum1998Dynamics physicalEpelbaum1998Regime ∧
              ¬PhysicalSourceSpecificNuclearSubstanceAt
                .epelbaumGloeckleMeissner1999
                  physicalEpelbaum1999Interaction
                    physicalEpelbaum1999NoDeuteronDynamics
                      physicalEpelbaum1999Regime ∧
                ¬PhysicalSourceSpecificNuclearSubstanceAt
                    .epelbaumGloeckleMeissner1999
                      physicalEpelbaum1999Interaction
                        physicalEpelbaum1999Dynamics
                          physicalEpelbaum1999OverclaimedFitRegime := by
  simp [PhysicalSourceSpecificNuclearSubstanceAt,
    PhysicalNuclearRegulatorConsistencyAt,
    physicalEpelbaum1998BlochHorowitzSubstitution,
    physicalEpelbaum1998UncancelledThreeNucleonPotential,
    physicalEpelbaum1999MissingContactFit,
    physicalEpelbaum1999WrongRegulatorExponent,
    physicalEpelbaum1999ExponentialRegulator,
    physicalEpelbaum1999NoDeuteronDynamics,
    physicalEpelbaum1999OverclaimedFitRegime,
    physicalEpelbaum1998Interaction, physicalEpelbaum1998Dynamics,
    physicalEpelbaum1999Interaction,
    physicalEpelbaum1999Dynamics, physicalEpelbaum1999Regime]

theorem nuclear_source_overclaims_remain_epistemically_open :
    physicalNuclearInterpretationPossibility.TentativeAt
          physicalNuclearInterpretationEstablishment
            .allLowEnergyConstantsDerivedDirectlyFromQCD
              .ordonezRayVanKolck1995 ∧
      physicalNuclearInterpretationPossibility.TentativeAt
          physicalNuclearInterpretationEstablishment
            .finiteOrderPotentialExactlyRegulatorIndependent
              .epelbaumGloeckleMeissner1999 ∧
        physicalNuclearInterpretationPossibility.TentativeAt
            physicalNuclearInterpretationEstablishment
              .finiteOrderExpansionConvergesAtEveryEnergy
                .epelbaumGloeckleMeissner1999 ∧
          physicalNuclearInterpretationPossibility.TentativeAt
              physicalNuclearInterpretationEstablishment
                .ordonezQuantitativeAgreementAbove100MeV
                  .ordonezRayVanKolck1995 ∧
            physicalNuclearInterpretationPossibility.TentativeAt
                physicalNuclearInterpretationEstablishment
                  .leadingThreeNucleonCancellationPersistsAtEveryOrder
                    .epelbaumGloeckleMeissner1998 ∧
              physicalNuclearInterpretationPossibility.TentativeAt
                  physicalNuclearInterpretationEstablishment
                    .fittedTwoNucleonDataDetermineAllManyNucleonForces
                      .epelbaumGloeckleMeissner1999 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalNuclearInterpretationPossibility,
    physicalNuclearInterpretationEstablishment]

theorem nuclear_sources_cannot_exchange_derivations_fit_windows_or_dynamical_claims :
    ¬PhysicalSourceNuclearEffectiveDynamicsAt
        .epelbaumGloeckleMeissner1998 physicalOrdonez1995Model ∧
      ¬PhysicalSourceNuclearEffectiveDynamicsAt
          .ordonezRayVanKolck1995 physicalEpelbaum1998Model ∧
        ¬PhysicalSourceNuclearEffectiveDynamicsAt
            .epelbaumGloeckleMeissner1998 physicalEpelbaum1999Model ∧
          physicalEpelbaum1998Dynamics.deuteronBoundStateEstablished = false ∧
            physicalEpelbaum1999Dynamics.deuteronBoundStateEstablished = true ∧
              physicalOrdonez1995Interaction.energyDependent = true ∧
                physicalEpelbaum1998Interaction.energyDependent = false := by
  simp [PhysicalSourceNuclearEffectiveDynamicsAt,
    physicalOrdonez1995Model, physicalEpelbaum1998Model,
    physicalEpelbaum1999Model, physicalNuclearModelAt,
    physicalNuclearEffectiveInteractionContextAt, selectedModel, modelAt,
    physicalNuclearInteractionAtOrder, physicalNuclearOrderAt,
    physicalNuclearInteractionAt, physicalNuclearDynamicsAt,
    physicalNuclearRegimeAt, physicalOrdonez1995Interaction,
    physicalEpelbaum1998Interaction, physicalEpelbaum1999Interaction,
    physicalEpelbaum1998Dynamics, physicalEpelbaum1999Dynamics]

theorem nuclear_effective_dynamics_distinguishes_chiral_potentials_unitary_projection_regulated_iteration_and_source_scope :
    PhysicalSourceNuclearEffectiveDynamicsAt
        .ordonezRayVanKolck1995 physicalOrdonez1995Model ∧
      PhysicalSourceNuclearEffectiveDynamicsAt
          .epelbaumGloeckleMeissner1998 physicalEpelbaum1998Model ∧
        PhysicalSourceNuclearEffectiveDynamicsAt
            .epelbaumGloeckleMeissner1999 physicalEpelbaum1999Model ∧
          physicalOrdonez1995Interaction.role ≠
              physicalEpelbaum1998Interaction.role ∧
            physicalEpelbaum1998Interaction.maximumChiralPower = 2 ∧
              physicalEpelbaum1999Interaction.maximumChiralPower = 3 ∧
                physicalEpelbaum1999Interaction.fittedContactParameterCount =
                    some 9 ∧
                  physicalEpelbaum1999Interaction.regulatorCutoffMeV =
                      some 875 ∧
                    physicalEpelbaum1999Regime.fittedLaboratoryEnergyUpperMeV =
                        some 100 ∧
                      physicalEpelbaum1999Regime.predictedLaboratoryEnergyUpperMeV =
                          some 300 ∧
                        physicalEpelbaum1999NLOInteraction.regulatorCutoffMeV =
                            some 500 ∧
                          physicalNuclearEFTSourceBridgeAt
                            .epelbaumGloeckleMeissner1998
                              .epelbaum1998LeadingThreeNucleonForceCancellation ∧
                            ¬physicalNuclearEFTSourceBridgeAt
                              .ordonezRayVanKolck1995
                                .epelbaum1998OkuboUnitaryPionSectorDecoupling ∧
                              physicalNuclearEFTSourceBridgeAt
                                .epelbaumGloeckleMeissner1999
                                  .epelbaum1999NineFittedContactParameters ∧
                                ¬PhysicalIrreducibleChiralPotentialAt
                                  physicalEpelbaum1999ReduciblePotential
                                    (physicalNuclearOrderAt
                                      .epelbaumGloeckleMeissner1999)
                                      physicalEpelbaum1999Regime ∧
                                  ¬PhysicalNonperturbativeNuclearIterationAt
                                    physicalEpelbaum1999Interaction
                                      physicalEpelbaum1999FiniteBornDynamics
                                        physicalEpelbaum1999Regime ∧
                                    ¬PhysicalNuclearRegulatorConsistencyAt
                                      physicalEpelbaum1999WrongRegulatorExponent
                                        physicalEpelbaum1999Dynamics
                                          physicalEpelbaum1999Regime ∧
                                      PhysicalNuclearRegulatorConsistencyAt
                                        physicalEpelbaum1999ExponentialRegulator
                                          physicalEpelbaum1999Dynamics
                                            physicalEpelbaum1999Regime ∧
                                        ¬PhysicalSourceSpecificNuclearSubstanceAt
                                          .epelbaumGloeckleMeissner1999
                                            physicalEpelbaum1999Interaction
                                              physicalEpelbaum1999Dynamics
                                                physicalEpelbaum1999OverclaimedFitRegime ∧
                                          physicalNuclearInterpretationPossibility.TentativeAt
                                              physicalNuclearInterpretationEstablishment
                                                .finiteOrderPotentialExactlyRegulatorIndependent
                                                  .epelbaumGloeckleMeissner1999 := by
  refine ⟨physical_ordonez_1995_irreducible_potential_and_iteration_are_nonvacuous,
    physical_epelbaum_1998_unitary_projected_potential_and_iteration_are_nonvacuous,
    physical_epelbaum_1999_regulated_nnlo_potential_and_iteration_are_nonvacuous,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [physicalNuclearEFTSourceBridgeAt, physicalNuclearEFTSourceBridges]
  · simp [physicalNuclearEFTSourceBridgeAt, physicalNuclearEFTSourceBridges]
  · simp [physicalNuclearEFTSourceBridgeAt, physicalNuclearEFTSourceBridges]
  · exact finite_order_potentials_do_not_authorize_reducible_graphs_or_unregulated_dynamics.1
  · exact finite_order_potentials_do_not_authorize_reducible_graphs_or_unregulated_dynamics.2.2.2.1
  · exact unitary_projection_contact_fits_and_regulator_powers_do_not_collapse.2.2.1
  · exact unitary_projection_contact_fits_and_regulator_powers_do_not_collapse.2.2.2.1
  · exact unitary_projection_contact_fits_and_regulator_powers_do_not_collapse.2.2.2.2.2.2
  · exact nuclear_source_overclaims_remain_epistemically_open.2.1.1
  · exact nuclear_source_overclaims_remain_epistemically_open.2.1.2

end Countermodels

end EffectiveInteractionDynamicsContext

end PhysicsLogic.Framework
