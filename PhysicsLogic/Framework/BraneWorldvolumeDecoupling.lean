import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ReductionAndEmergence

/-!
# Brane-Worldvolume Decoupling

Maldacena 1997 and Itzhaki-Maldacena-Sonnenschein-Yankielowicz 1998
independently use the same narrow open-string low-energy inference. A selected
brane system and field-theory limit retain an identified worldvolume
description. In the low-energy parent theory, that description and the
asymptotic bulk are distinct sectors which decouple in both directions.

The proof-free shared model retains all five selected physical indices and all
eight proposition-valued relation families used by the route. Exact model
selection therefore preserves the paper-local meanings of the brane setup,
field-theory limit, surviving description, parent-sector decomposition, and
mutual decoupling.

This module does not define a D-brane, string theory, super-Yang-Mills theory,
near-horizon geometry, holographic duality, effective coupling, or
supergravity validity window. It also does not infer a closed-string
near-horizon description from the open-string decomposition. Those meanings
and stronger routes remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ReductionAndEmergence

universe uSystem uDescription uLimit uDerivation uTheory uWorld

/--
Proof-free data selecting one brane system, its description roles, one
field-theory limit, and every relation family used by the shared route.

No field supplies a proof of setup, survival, decomposition, decoupling,
route applicability, or physical grounding.
-/
structure BraneWorldvolumeDecouplingModel
    (System : Type uSystem)
    (Description : Type uDescription)
    (Limit : Type uLimit) where
  system : System
  parent : Description
  worldvolume : Description
  asymptoticBulk : Description
  limit : Limit
  selectedBraneSystem : System → Prop
  parentDescription : System → Description → Prop
  worldvolumeDescription : System → Description → Prop
  asymptoticBulkDescription : System → Description → Prop
  fieldTheoryLimit : System → Limit → Prop
  survivesLimit : Description → Limit → Prop
  lowEnergySectorOf : Description → Description → Limit → Prop
  decouplesFrom : Description → Description → Limit → Prop

/--
Proof-free source description of one paper-local brane-decoupling derivation.
It retains the exact selected model and a typed derivation token, but no proof
that the derivation obtains and no surviving or decoupled-sector output.
-/
structure BraneWorldvolumeDecouplingSourceDescription
    (System : Type uSystem)
    (Description : Type uDescription)
    (Limit : Type uLimit)
    (Derivation : Type uDerivation) where
  model : BraneWorldvolumeDecouplingModel System Description Limit
  sourceDerivation : Derivation

/-- The theory using the selected decoupling model is a separate role. -/
structure BraneWorldvolumeDecouplingTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (Description : Type uDescription)
    (Limit : Type uLimit) where
  theory : Theory
  model : BraneWorldvolumeDecouplingModel System Description Limit

/-- The represented physical situation is separate from model and theory. -/
structure BraneWorldvolumeDecouplingWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (Description : Type uDescription)
    (Limit : Type uLimit) where
  world : World
  model : BraneWorldvolumeDecouplingModel System Description Limit

/-- Exact shared claims retained by the open-string decoupling route. -/
inductive BraneWorldvolumeDecouplingClaim where
  | selectedBraneWorldvolumeDecouplingSemantics
  | braneLimitSetup
  | worldvolumeSurvives
  | openStringLowEnergyDecomposition
  | decouplingCalculation
  | routeApplicable
  | establishedWorldvolumeDecoupling
  | nonvacuousWorldvolumeDecoupling
deriving DecidableEq, Repr

/-- Paper-local grounding of the shared technical model. -/
structure BraneWorldvolumeDecouplingInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (Description : Type uDescription)
    (Limit : Type uLimit) where
  theoryUsesDecouplingModel :
    Theory → BraneWorldvolumeDecouplingModel System Description Limit → Prop
  decouplingModelRepresentsWorld :
    BraneWorldvolumeDecouplingModel System Description Limit → World → Prop
  theoryClaim :
    Theory → BraneWorldvolumeDecouplingModel System Description Limit →
      BraneWorldvolumeDecouplingClaim → Prop
  physicalClaim :
    World → BraneWorldvolumeDecouplingModel System Description Limit →
      BraneWorldvolumeDecouplingClaim → Prop

/--
Relational semantics for the repeated open-string low-energy decomposition.
All physical identifications remain supplied by paper-local adapters.
-/
structure BraneWorldvolumeDecouplingContext
    (System : Type uSystem)
    (Description : Type uDescription)
    (Limit : Type uLimit) where
  selectedSystem : System
  selectedParentDescription : Description
  selectedWorldvolumeDescription : Description
  selectedAsymptoticBulkDescription : Description
  selectedLimit : Limit
  selectedBraneSystem : System → Prop
  parentDescription : System → Description → Prop
  worldvolumeDescription : System → Description → Prop
  asymptoticBulkDescription : System → Description → Prop
  fieldTheoryLimit : System → Limit → Prop
  survivesLimit : Description → Limit → Prop
  lowEnergySectorOf : Description → Description → Limit → Prop
  decouplesFrom : Description → Description → Limit → Prop

/-- Parent open-string description at one selected brane limit. -/
structure ParentBraneLimitDescription
    (System : Type uSystem)
    (Description : Type uDescription)
    (Limit : Type uLimit) where
  system : System
  parent : Description
  asymptoticBulk : Description
  limit : Limit

/-- Worldvolume description surviving the selected field-theory limit. -/
structure SurvivingWorldvolumeLimitDescription
    (System : Type uSystem)
    (Description : Type uDescription)
    (Limit : Type uLimit) where
  system : System
  worldvolume : Description
  limit : Limit

/-- The worldvolume sector survives and decouples from the spectator bulk. -/
structure DecoupledWorldvolumeLimitBehavior
    (System : Type uSystem)
    (Description : Type uDescription)
    (Limit : Type uLimit) where
  system : System
  worldvolume : Description
  asymptoticBulk : Description
  limit : Limit

/--
The proof-free open-string low-energy construction used to explain one
selected decoupled worldvolume sector. It retains the selected brane,
description roles, and limit, but no setup, survival, or decoupling proof.
-/
structure OpenStringLowEnergyDecouplingConstraint
    (System : Type uSystem)
    (Description : Type uDescription)
    (Limit : Type uLimit) where
  system : System
  parent : Description
  worldvolume : Description
  asymptoticBulk : Description
  limit : Limit

/--
The situated output explained by the low-energy construction: the selected
worldvolume survives while it and the asymptotic bulk are mutually decoupled
sectors of the parent description.
-/
structure SurvivingMutuallyDecoupledWorldvolumePhenomenon
    (System : Type uSystem)
    (Description : Type uDescription)
    (Limit : Type uLimit) where
  system : System
  worldvolume : Description
  asymptoticBulk : Description
  limit : Limit

/--
Source-sensitive explanation constraint for one brane low-energy route. It
keeps the proof-free construction, one typed paper derivation, and its
proposition-valued realization relation, but no completed decoupling output.
-/
structure BraneWorldvolumeDecouplingExplanationSourceConstraint
    (System : Type uSystem)
    (Description : Type uDescription)
    (Limit : Type uLimit)
    (Derivation : Type uDerivation) where
  decouplingConstruction :
    OpenStringLowEnergyDecouplingConstraint System Description Limit
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

namespace BraneWorldvolumeDecouplingModel

variable
  {System : Type uSystem}
  {Description : Type uDescription}
  {Limit : Type uLimit}
  (model :
    BraneWorldvolumeDecouplingModel System Description Limit)

def BraneLimitSetup : Prop :=
  model.selectedBraneSystem model.system ∧
    model.parentDescription model.system model.parent ∧
      model.worldvolumeDescription model.system model.worldvolume ∧
        model.asymptoticBulkDescription
          model.system model.asymptoticBulk ∧
          model.fieldTheoryLimit model.system model.limit ∧
            model.parent ≠ model.worldvolume ∧
              model.parent ≠ model.asymptoticBulk ∧
                model.worldvolume ≠ model.asymptoticBulk

def WorldvolumeSurvives : Prop :=
  model.survivesLimit model.worldvolume model.limit

def OpenStringLowEnergyDecomposition : Prop :=
  model.lowEnergySectorOf model.worldvolume model.parent model.limit ∧
    model.lowEnergySectorOf model.asymptoticBulk model.parent model.limit ∧
      model.decouplesFrom
          model.worldvolume model.asymptoticBulk model.limit ∧
        model.decouplesFrom
          model.asymptoticBulk model.worldvolume model.limit

def WorldvolumeDecouplingCalculation : Prop :=
  model.BraneLimitSetup →
    model.WorldvolumeSurvives ∧
      model.OpenStringLowEnergyDecomposition

def TechnicalRouteApplicable : Prop :=
  model.BraneLimitSetup ∧
    model.WorldvolumeDecouplingCalculation

/--
Direct physical content of one completed open-string low-energy
decomposition. Unlike exact selected-record semantics, this proposition keeps
the actual brane-limit setup, surviving worldvolume sector, and mutual
decoupling at one model. It stores no implication-valued calculation contract.
-/
def NonvacuousBraneWorldvolumeDecouplingAt : Prop :=
  model.BraneLimitSetup ∧
    model.WorldvolumeSurvives ∧
      model.OpenStringLowEnergyDecomposition

/-- The selected parent description, spectator sector, and field-theory limit. -/
def selectedParentBraneLimitDescription :
    ParentBraneLimitDescription System Description Limit where
  system := model.system
  parent := model.parent
  asymptoticBulk := model.asymptoticBulk
  limit := model.limit

/-- The selected worldvolume description in the field-theory limit. -/
def selectedSurvivingWorldvolumeLimitDescription :
    SurvivingWorldvolumeLimitDescription System Description Limit where
  system := model.system
  worldvolume := model.worldvolume
  limit := model.limit

/-- The selected mutual-decoupling behavior of worldvolume and spectator bulk. -/
def selectedDecoupledWorldvolumeLimitBehavior :
    DecoupledWorldvolumeLimitBehavior System Description Limit where
  system := model.system
  worldvolume := model.worldvolume
  asymptoticBulk := model.asymptoticBulk
  limit := model.limit

/-- The selected proof-free construction for the structural explanation. -/
def selectedOpenStringLowEnergyDecouplingConstraint :
    OpenStringLowEnergyDecouplingConstraint System Description Limit where
  system := model.system
  parent := model.parent
  worldvolume := model.worldvolume
  asymptoticBulk := model.asymptoticBulk
  limit := model.limit

/-- The selected situated surviving-and-decoupled worldvolume phenomenon. -/
def selectedSurvivingMutuallyDecoupledWorldvolumePhenomenon :
    SurvivingMutuallyDecoupledWorldvolumePhenomenon
      System Description Limit where
  system := model.system
  worldvolume := model.worldvolume
  asymptoticBulk := model.asymptoticBulk
  limit := model.limit

/--
The selected output phenomenon omits the setup that explains it: survival and
the complete two-sector mutual decoupling both hold at the selected model.
-/
def SurvivingMutuallyDecoupledWorldvolumePhenomenonAt : Prop :=
  model.WorldvolumeSurvives ∧
    model.OpenStringLowEnergyDecomposition

/-- The selected construction plus one typed source derivation relation. -/
def selectedBraneWorldvolumeDecouplingExplanationSourceConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    BraneWorldvolumeDecouplingExplanationSourceConstraint
      System Description Limit Derivation where
  decouplingConstruction :=
    model.selectedOpenStringLowEnergyDecouplingConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- Exact model and typed paper-local derivation selected as the source. -/
def selectedBraneWorldvolumeDecouplingSourceDescription
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation) :
    BraneWorldvolumeDecouplingSourceDescription
      System Description Limit Derivation where
  model := model
  sourceDerivation := sourceDerivation

/--
Derivational semantics for the open-string low-energy limit. Realization
requires an actual brane-limit setup, survival of the worldvolume description,
and its identification as a low-energy sector of the parent. Micro support
requires the complete two-sector decomposition and mutual decoupling. Macro
exhibition retains both survival and that complete decoupled behavior.
-/
def toWorldvolumeDerivationalReductionContext :
    RealizationContext
      (ParentBraneLimitDescription System Description Limit)
      (SurvivingWorldvolumeLimitDescription System Description Limit)
      (DecoupledWorldvolumeLimitBehavior System Description Limit) where
  realizes := fun micro macroDescription =>
    micro = model.selectedParentBraneLimitDescription ∧
      macroDescription =
          model.selectedSurvivingWorldvolumeLimitDescription ∧
        model.BraneLimitSetup ∧
          model.WorldvolumeSurvives ∧
            model.lowEnergySectorOf
              model.worldvolume model.parent model.limit
  microSupports := fun micro behavior =>
    micro = model.selectedParentBraneLimitDescription ∧
      behavior = model.selectedDecoupledWorldvolumeLimitBehavior ∧
        model.OpenStringLowEnergyDecomposition
  macroExhibits := fun macroDescription behavior =>
    macroDescription =
        model.selectedSurvivingWorldvolumeLimitDescription ∧
      behavior = model.selectedDecoupledWorldvolumeLimitBehavior ∧
        model.WorldvolumeSurvives ∧
          model.OpenStringLowEnergyDecomposition

/--
One actual parent/worldvolume pair, its complete decoupling support, the
derivation bridge, and the exhibited surviving worldvolume behavior.
-/
def DirectBraneWorldvolumeDerivationalReductionAt : Prop :=
  model.toWorldvolumeDerivationalReductionContext.DerivationBridge ∧
    model.toWorldvolumeDerivationalReductionContext.realizes
        model.selectedParentBraneLimitDescription
          model.selectedSurvivingWorldvolumeLimitDescription ∧
      model.toWorldvolumeDerivationalReductionContext.microSupports
          model.selectedParentBraneLimitDescription
            model.selectedDecoupledWorldvolumeLimitBehavior ∧
        model.toWorldvolumeDerivationalReductionContext.macroExhibits
          model.selectedSurvivingWorldvolumeLimitDescription
            model.selectedDecoupledWorldvolumeLimitBehavior

/-!
The source-sensitive projection has the same surviving description and
decoupled behavior as the route-only projection. Its source is instead the
exact model plus one typed paper derivation. Source support requires that the
derivation obtains and retains the raw implication-valued worldvolume
calculation. No completed decoupling endpoint is stored in the source type.
-/
def toSourceWorldvolumeDerivationalReductionContext
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    RealizationContext
      (BraneWorldvolumeDecouplingSourceDescription
        System Description Limit Derivation)
      (SurvivingWorldvolumeLimitDescription System Description Limit)
      (DecoupledWorldvolumeLimitBehavior System Description Limit) where
  realizes := fun source macroDescription =>
    source =
        model.selectedBraneWorldvolumeDecouplingSourceDescription
          sourceDerivation ∧
      macroDescription =
          model.selectedSurvivingWorldvolumeLimitDescription ∧
        model.BraneLimitSetup
  microSupports := fun source behavior =>
    source =
        model.selectedBraneWorldvolumeDecouplingSourceDescription
          sourceDerivation ∧
      behavior = model.selectedDecoupledWorldvolumeLimitBehavior ∧
        derivationObtains sourceDerivation ∧
          model.WorldvolumeDecouplingCalculation
  macroExhibits := fun macroDescription behavior =>
    macroDescription =
        model.selectedSurvivingWorldvolumeLimitDescription ∧
      behavior = model.selectedDecoupledWorldvolumeLimitBehavior ∧
        model.WorldvolumeSurvives ∧
          model.OpenStringLowEnergyDecomposition

/-- Source-sensitive derivational reduction of one selected brane limit. -/
def DirectSourceBraneWorldvolumeDerivationalReductionAt
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  let sourceContext :=
    model.toSourceWorldvolumeDerivationalReductionContext
      sourceDerivation derivationObtains
  sourceContext.DerivationBridge ∧
    sourceContext.realizes
        (model.selectedBraneWorldvolumeDecouplingSourceDescription
          sourceDerivation)
        model.selectedSurvivingWorldvolumeLimitDescription ∧
      sourceContext.microSupports
          (model.selectedBraneWorldvolumeDecouplingSourceDescription
            sourceDerivation)
          model.selectedDecoupledWorldvolumeLimitBehavior ∧
        sourceContext.macroExhibits
          model.selectedSurvivingWorldvolumeLimitDescription
            model.selectedDecoupledWorldvolumeLimitBehavior

theorem nonvacuous_brane_decoupling_realizes_derivational_reduction
    (result : model.NonvacuousBraneWorldvolumeDecouplingAt) :
    model.DirectBraneWorldvolumeDerivationalReductionAt := by
  rcases result with ⟨setup, survives, decomposition⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro micro macroDescription behavior realizes supports
    exact
      ⟨realizes.2.1, supports.2.1, realizes.2.2.2.1, supports.2.2⟩
  · exact ⟨rfl, rfl, setup, survives, decomposition.1⟩
  · exact ⟨rfl, rfl, decomposition⟩
  · exact ⟨rfl, rfl, survives, decomposition⟩

end BraneWorldvolumeDecouplingModel

namespace BraneWorldvolumeDecouplingContext

variable
  {System : Type uSystem}
  {Description : Type uDescription}
  {Limit : Type uLimit}
  (context :
    BraneWorldvolumeDecouplingContext System Description Limit)

def modelAt
    (system : System)
    (parent worldvolume asymptoticBulk : Description)
    (limit : Limit) :
    BraneWorldvolumeDecouplingModel System Description Limit :=
  {
    system := system
    parent := parent
    worldvolume := worldvolume
    asymptoticBulk := asymptoticBulk
    limit := limit
    selectedBraneSystem := context.selectedBraneSystem
    parentDescription := context.parentDescription
    worldvolumeDescription := context.worldvolumeDescription
    asymptoticBulkDescription := context.asymptoticBulkDescription
    fieldTheoryLimit := context.fieldTheoryLimit
    survivesLimit := context.survivesLimit
    lowEnergySectorOf := context.lowEnergySectorOf
    decouplesFrom := context.decouplesFrom
  }

/--
The unique decoupling model fixed by the context's five selected physical
values and eight route-used relation families.
-/
def selectedModel :
    BraneWorldvolumeDecouplingModel System Description Limit :=
  context.modelAt
    context.selectedSystem context.selectedParentDescription
      context.selectedWorldvolumeDescription
        context.selectedAsymptoticBulkDescription context.selectedLimit

/--
Exact brane-worldvolume semantics requires the supplied model to equal the
context-selected model, rather than a model reconstructed from its own
indices.
-/
def SelectedBraneWorldvolumeDecouplingSemanticsAt
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit) :
    Prop :=
  model = context.selectedModel

def BraneLimitSetupAt
    (_context :
      BraneWorldvolumeDecouplingContext System Description Limit)
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit) : Prop :=
  model.BraneLimitSetup

def WorldvolumeSurvivesAt
    (_context :
      BraneWorldvolumeDecouplingContext System Description Limit)
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit) : Prop :=
  model.WorldvolumeSurvives

def OpenStringLowEnergyDecompositionAt
    (_context :
      BraneWorldvolumeDecouplingContext System Description Limit)
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit) : Prop :=
  model.OpenStringLowEnergyDecomposition

def WorldvolumeDecouplingCalculationAt
    (_context :
      BraneWorldvolumeDecouplingContext System Description Limit)
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit) : Prop :=
  model.WorldvolumeDecouplingCalculation

def BraneWorldvolumeDecouplingRouteApplicableAt
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit) : Prop :=
  context.SelectedBraneWorldvolumeDecouplingSemanticsAt model ∧
    model.TechnicalRouteApplicable

def EstablishedBraneWorldvolumeDecouplingAt
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit) : Prop :=
  context.SelectedBraneWorldvolumeDecouplingSemanticsAt model ∧
    model.NonvacuousBraneWorldvolumeDecouplingAt

/--
Ordinary structural semantics for one selected open-string low-energy route.
The constraint is proof-free and satisfaction requires the complete raw route;
the explained phenomenon retains survival and mutual sector decoupling but
not the setup that earned it.
-/
def toStructuralExplanationContext
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit) :
    StructuralExplanationContext
      (BraneWorldvolumeDecouplingModel System Description Limit)
      (OpenStringLowEnergyDecouplingConstraint System Description Limit)
      (SurvivingMutuallyDecoupledWorldvolumePhenomenon
        System Description Limit)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedOpenStringLowEnergyDecouplingConstraint ∧
        scope = () ∧
          context.BraneWorldvolumeDecouplingRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon =
          model.selectedSurvivingMutuallyDecoupledWorldvolumePhenomenon ∧
        scope = () ∧
          candidate.SurvivingMutuallyDecoupledWorldvolumePhenomenonAt

/-- Ordinary structural explanation of one selected brane decoupling route. -/
def DirectStructuralBraneWorldvolumeDecouplingExplanationAt
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedSurvivingMutuallyDecoupledWorldvolumePhenomenon ()

/--
Source-sensitive structural semantics for one selected brane decoupling
route. The source constraint adds one typed paper derivation and its
realization relation without storing an established endpoint or reduction.
-/
def toSourceStructuralExplanationContext
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (BraneWorldvolumeDecouplingModel System Description Limit)
      (BraneWorldvolumeDecouplingExplanationSourceConstraint
        System Description Limit Derivation)
      (SurvivingMutuallyDecoupledWorldvolumePhenomenon
        System Description Limit)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedBraneWorldvolumeDecouplingExplanationSourceConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            context.BraneWorldvolumeDecouplingRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon =
          model.selectedSurvivingMutuallyDecoupledWorldvolumePhenomenon ∧
        scope = () ∧
          candidate.SurvivingMutuallyDecoupledWorldvolumePhenomenonAt

/-- Source-sensitive structural explanation of one selected brane route. -/
def DirectSourceStructuralBraneWorldvolumeDecouplingExplanationAt
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedSurvivingMutuallyDecoupledWorldvolumePhenomenon ()

theorem established_decoupling_iff_selected_and_nonvacuous
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit} :
    context.EstablishedBraneWorldvolumeDecouplingAt model ↔
      context.SelectedBraneWorldvolumeDecouplingSemanticsAt model ∧
        model.NonvacuousBraneWorldvolumeDecouplingAt :=
  Iff.rfl

def BraneWorldvolumeDecouplingClaimHoldsAt
    (model : BraneWorldvolumeDecouplingModel System Description Limit)
    (claim : BraneWorldvolumeDecouplingClaim) : Prop :=
  match claim with
  | .selectedBraneWorldvolumeDecouplingSemantics =>
      context.SelectedBraneWorldvolumeDecouplingSemanticsAt model
  | .braneLimitSetup =>
      context.BraneLimitSetupAt model
  | .worldvolumeSurvives =>
      context.WorldvolumeSurvivesAt model
  | .openStringLowEnergyDecomposition =>
      context.OpenStringLowEnergyDecompositionAt model
  | .decouplingCalculation =>
      context.WorldvolumeDecouplingCalculationAt model
  | .routeApplicable =>
      context.BraneWorldvolumeDecouplingRouteApplicableAt model
  | .establishedWorldvolumeDecoupling =>
      context.EstablishedBraneWorldvolumeDecouplingAt model
  | .nonvacuousWorldvolumeDecoupling =>
      model.NonvacuousBraneWorldvolumeDecouplingAt

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BraneWorldvolumeDecouplingInterpretation
        Theory World System Description Limit) :
    TheoryModelContext
      (BraneWorldvolumeDecouplingWorld
        World System Description Limit)
      (BraneWorldvolumeDecouplingTheory
        Theory System Description Limit)
      (BraneWorldvolumeDecouplingModel System Description Limit)
      BraneWorldvolumeDecouplingClaim
      Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedBraneWorldvolumeDecouplingSemanticsAt model ∧
        context.BraneLimitSetupAt model ∧
          interpretation.theoryUsesDecouplingModel theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedBraneWorldvolumeDecouplingSemanticsAt model ∧
        context.BraneLimitSetupAt model ∧
          interpretation.decouplingModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedBraneWorldvolumeDecouplingSemanticsAt model ∧
      context.BraneWorldvolumeDecouplingClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesDecouplingModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.decouplingModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def decouplingTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : BraneWorldvolumeDecouplingModel System Description Limit) :
    BraneWorldvolumeDecouplingTheory Theory System Description Limit :=
  ⟨theory, model⟩

def decouplingWorldAt
    {World : Type uWorld}
    (world : World)
    (model : BraneWorldvolumeDecouplingModel System Description Limit) :
    BraneWorldvolumeDecouplingWorld World System Description Limit :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BraneWorldvolumeDecouplingInterpretation
        Theory World System Description Limit)
    (theory : Theory)
    (world : World)
    (model : BraneWorldvolumeDecouplingModel System Description Limit) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (decouplingTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (decouplingWorldAt world model) ()

def TheoryModelGroundedBraneWorldvolumeDecouplingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BraneWorldvolumeDecouplingInterpretation
        Theory World System Description Limit)
    (theory : Theory)
    (world : World)
    (model : BraneWorldvolumeDecouplingModel System Description Limit) : Prop :=
  context.EstablishedBraneWorldvolumeDecouplingAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculation_make_decoupling_route_applicable
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (selected :
      context.SelectedBraneWorldvolumeDecouplingSemanticsAt model)
    (setup :
      context.BraneLimitSetupAt model)
    (calculation :
      context.WorldvolumeDecouplingCalculationAt model) :
    context.BraneWorldvolumeDecouplingRouteApplicableAt model :=
  ⟨selected, setup, calculation⟩

/-- The applicable route directly exhibits the model-native decoupling. -/
theorem applicable_route_exhibits_nonvacuous_brane_worldvolume_decoupling
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (route :
      context.BraneWorldvolumeDecouplingRouteApplicableAt model) :
    model.NonvacuousBraneWorldvolumeDecouplingAt := by
  have outputs := route.2.2 route.2.1
  exact ⟨route.2.1, outputs⟩

/--
The complete raw route exhibits the situated surviving-and-mutually-decoupled
worldvolume phenomenon without first packaging an established endpoint.
-/
theorem
    applicable_route_exhibits_surviving_mutually_decoupled_worldvolume_phenomenon
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (route :
      context.BraneWorldvolumeDecouplingRouteApplicableAt model) :
    model.SurvivingMutuallyDecoupledWorldvolumePhenomenonAt :=
  route.2.2 route.2.1

theorem applicable_route_establishes_brane_worldvolume_decoupling
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (route :
      context.BraneWorldvolumeDecouplingRouteApplicableAt model) :
    context.EstablishedBraneWorldvolumeDecouplingAt model := by
  exact
    ⟨route.1,
      context
        |>.applicable_route_exhibits_nonvacuous_brane_worldvolume_decoupling
          route⟩

/--
The raw applicable route structurally explains the selected decoupled
worldvolume phenomenon without consuming an established endpoint or
derivational-reduction wrapper.
-/
theorem
    applicable_route_realizes_structural_brane_worldvolume_decoupling_explanation
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (route :
      context.BraneWorldvolumeDecouplingRouteApplicableAt model) :
    context.DirectStructuralBraneWorldvolumeDecouplingExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
    model.selectedOpenStringLowEnergyDecouplingConstraint
    model.selectedSurvivingMutuallyDecoupledWorldvolumePhenomenon ()
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedScope, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_surviving_mutually_decoupled_worldvolume_phenomenon
            candidateRoute⟩

/--
A realized typed paper derivation and complete raw route source-sensitively
explain the selected decoupled worldvolume phenomenon without consuming an
established endpoint, ordinary explanation, or derivational reduction.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_brane_worldvolume_decoupling_explanation
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route :
      context.BraneWorldvolumeDecouplingRouteApplicableAt model) :
    context.DirectSourceStructuralBraneWorldvolumeDecouplingExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedBraneWorldvolumeDecouplingExplanationSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedSurvivingMutuallyDecoupledWorldvolumePhenomenon ()
  · exact ⟨rfl, rfl, rfl, sourceRealized, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedScope, _sourceRealized,
        candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_surviving_mutually_decoupled_worldvolume_phenomenon
            candidateRoute⟩

/-- Source-sensitive structural explanation exposes its paper derivation. -/
theorem
    source_structural_brane_worldvolume_decoupling_explanation_exposes_derivation
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralBraneWorldvolumeDecouplingExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting source provenance retains the ordinary structural explanation. -/
theorem
    source_structural_brane_worldvolume_decoupling_explanation_entails_ordinary_explanation
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralBraneWorldvolumeDecouplingExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralBraneWorldvolumeDecouplingExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_brane_worldvolume_decoupling_explanation
        satisfies.2.2.2.2

/-- Structural explanation exposes the situated decoupled-worldvolume output. -/
theorem
    structural_brane_worldvolume_decoupling_explanation_exposes_phenomenon
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (explanation :
      context.DirectStructuralBraneWorldvolumeDecouplingExplanationAt model) :
    model.SurvivingMutuallyDecoupledWorldvolumePhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedSurvivingMutuallyDecoupledWorldvolumePhenomenon ()
          explanation
  exact obtains.2.2.2

/-- The raw applicable route realizes derivational reduction directly. -/
theorem applicable_route_realizes_brane_worldvolume_derivational_reduction
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (route :
      context.BraneWorldvolumeDecouplingRouteApplicableAt model) :
    model.DirectBraneWorldvolumeDerivationalReductionAt :=
  model.nonvacuous_brane_decoupling_realizes_derivational_reduction
    (context
      |>.applicable_route_exhibits_nonvacuous_brane_worldvolume_decoupling
        route)

/--
A realized paper derivation and raw applicable route establish the
source-sensitive reduction without consuming an established or nonvacuous
endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_brane_worldvolume_derivational_reduction
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route :
      context.BraneWorldvolumeDecouplingRouteApplicableAt model) :
    model.DirectSourceBraneWorldvolumeDerivationalReductionAt
      sourceDerivation derivationObtains := by
  have outputs := route.2.2 route.2.1
  refine
    ⟨?_, ⟨rfl, rfl, route.2.1⟩,
      ⟨rfl, rfl, sourceRealized, route.2.2⟩,
      ⟨rfl, rfl, outputs.1, outputs.2⟩⟩
  intro source macroDescription behavior realizes supports
  rcases realizes with ⟨rfl, rfl, candidateSetup⟩
  rcases supports with
    ⟨_sourceEq, rfl, _sourceRealized, candidateCalculation⟩
  have candidateOutputs := candidateCalculation candidateSetup
  exact ⟨rfl, rfl, candidateOutputs.1, candidateOutputs.2⟩

/-- A source-sensitive reduction exposes its paper-local derivation. -/
theorem
    source_brane_worldvolume_derivational_reduction_exposes_source_derivation
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      model.DirectSourceBraneWorldvolumeDerivationalReductionAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation :=
  reduction.2.2.1.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary
worldvolume derivational reduction.
-/
theorem
    source_brane_worldvolume_derivational_reduction_entails_ordinary_reduction
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourceReduction :
      model.DirectSourceBraneWorldvolumeDerivationalReductionAt
        sourceDerivation derivationObtains) :
    model.DirectBraneWorldvolumeDerivationalReductionAt := by
  rcases sourceReduction with
    ⟨sourceBridge, sourceRealizes, sourceSupports, sourceExhibits⟩
  rcases sourceRealizes with
    ⟨_selectedSource, _selectedTarget, setup⟩
  rcases sourceSupports with
    ⟨_selectedSourceAgain, _selectedBehavior, sourceRealized,
      calculation⟩
  rcases sourceExhibits with
    ⟨_selectedTargetAgain, _selectedBehaviorAgain, survives,
      decomposition⟩
  refine
    ⟨?_, ⟨rfl, rfl, setup, survives, decomposition.1⟩,
      ⟨rfl, rfl, decomposition⟩,
      ⟨rfl, rfl, survives, decomposition⟩⟩
  intro micro macroDescription behavior realizes supports
  rcases realizes with
    ⟨_ordinarySource, targetEq, candidateSetup, _candidateSurvives,
      _candidateSector⟩
  rcases supports with
    ⟨_ordinarySourceAgain, behaviorEq, _candidateDecomposition⟩
  exact
    sourceBridge
      (model.selectedBraneWorldvolumeDecouplingSourceDescription
        sourceDerivation)
      macroDescription behavior
      ⟨rfl, targetEq, candidateSetup⟩
      ⟨rfl, behaviorEq, sourceRealized, calculation⟩

/-- Source-sensitive reduction exposes the selected decoupled behavior. -/
theorem
    source_brane_worldvolume_derivational_reduction_exposes_decoupled_behavior
    (model :
      BraneWorldvolumeDecouplingModel System Description Limit)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      model.DirectSourceBraneWorldvolumeDerivationalReductionAt
        sourceDerivation derivationObtains) :
    (model.toSourceWorldvolumeDerivationalReductionContext
      sourceDerivation derivationObtains).macroExhibits
        model.selectedSurvivingWorldvolumeLimitDescription
          model.selectedDecoupledWorldvolumeLimitBehavior :=
  reduction.2.2.2

/--
After the implication-valued calculation is consumed, established
decoupling exposes the direct model-native worldvolume decomposition.
-/
theorem
    established_decoupling_exhibits_nonvacuous_brane_worldvolume_decoupling
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (established :
      context.EstablishedBraneWorldvolumeDecouplingAt model) :
    model.NonvacuousBraneWorldvolumeDecouplingAt :=
  established.2

/-- The completed open-string limit realizes a derivational reduction only. -/
theorem established_decoupling_realizes_derivational_reduction
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (established :
      context.EstablishedBraneWorldvolumeDecouplingAt model) :
    model.DirectBraneWorldvolumeDerivationalReductionAt :=
  model.nonvacuous_brane_decoupling_realizes_derivational_reduction
    established.2

theorem established_decoupling_exposes_selected_semantics
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (established :
      context.EstablishedBraneWorldvolumeDecouplingAt model) :
    context.SelectedBraneWorldvolumeDecouplingSemanticsAt model :=
  established.1

theorem established_decoupling_exposes_complete_setup
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (established :
      context.EstablishedBraneWorldvolumeDecouplingAt model) :
    context.BraneLimitSetupAt model :=
  established.2.1

theorem established_decoupling_exposes_calculation
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (established :
      context.EstablishedBraneWorldvolumeDecouplingAt model) :
    context.WorldvolumeDecouplingCalculationAt model :=
  fun _setup => ⟨established.2.2.1, established.2.2.2⟩

theorem established_decoupling_exposes_surviving_worldvolume
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (established :
      context.EstablishedBraneWorldvolumeDecouplingAt model) :
    context.WorldvolumeSurvivesAt model :=
  established.2.2.1

theorem established_decoupling_exposes_open_string_decomposition
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (established :
      context.EstablishedBraneWorldvolumeDecouplingAt model) :
    context.OpenStringLowEnergyDecompositionAt model :=
  established.2.2.2

theorem established_decoupling_exposes_mutual_decoupling
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (established :
      context.EstablishedBraneWorldvolumeDecouplingAt model) :
    model.decouplesFrom
        model.worldvolume model.asymptoticBulk model.limit ∧
      model.decouplesFrom
        model.asymptoticBulk model.worldvolume model.limit :=
  ⟨established.2.2.2.2.2.1, established.2.2.2.2.2.2⟩

theorem established_decoupling_exposes_complete_route
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (established :
      context.EstablishedBraneWorldvolumeDecouplingAt model) :
    context.BraneWorldvolumeDecouplingRouteApplicableAt model :=
  ⟨established.1, established.2.1,
    fun _setup => ⟨established.2.2.1, established.2.2.2⟩⟩

theorem established_decoupling_realizes_every_shared_claim
    {model :
      BraneWorldvolumeDecouplingModel System Description Limit}
    (established :
      context.EstablishedBraneWorldvolumeDecouplingAt model) :
    ∀ claim,
      context.BraneWorldvolumeDecouplingClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedBraneWorldvolumeDecouplingSemantics =>
      exact established.1
  | braneLimitSetup => exact established.2.1
  | worldvolumeSurvives => exact established.2.2.1
  | openStringLowEnergyDecomposition => exact established.2.2.2
  | decouplingCalculation =>
      exact fun _setup => ⟨established.2.2.1, established.2.2.2⟩
  | routeApplicable =>
      exact
        ⟨established.1, established.2.1,
          fun _setup => ⟨established.2.2.1, established.2.2.2⟩⟩
  | establishedWorldvolumeDecoupling => exact established
  | nonvacuousWorldvolumeDecoupling =>
      exact
        context
          |>.established_decoupling_exhibits_nonvacuous_brane_worldvolume_decoupling
            established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BraneWorldvolumeDecouplingInterpretation
        Theory World System Description Limit)
    (theory : Theory)
    (world : World)
    (model : BraneWorldvolumeDecouplingModel System Description Limit)
    (selected :
      context.SelectedBraneWorldvolumeDecouplingSemanticsAt model)
    (setup : context.BraneLimitSetupAt model)
    (theoryUses :
      interpretation.theoryUsesDecouplingModel theory model)
    (represents :
      interpretation.decouplingModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.BraneWorldvolumeDecouplingClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.BraneWorldvolumeDecouplingClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BraneWorldvolumeDecouplingInterpretation
        Theory World System Description Limit}
    {theory : Theory}
    {world : World}
    {model : BraneWorldvolumeDecouplingModel System Description Limit}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedBraneWorldvolumeDecouplingSemanticsAt model ∧
      context.BraneLimitSetupAt model :=
  ⟨grounding.1.1.2.1, grounding.1.1.2.2.1⟩

theorem established_decoupling_and_grounding_establish_grounded_decoupling
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BraneWorldvolumeDecouplingInterpretation
        Theory World System Description Limit)
    (theory : Theory)
    (world : World)
    (model : BraneWorldvolumeDecouplingModel System Description Limit)
    (established :
      context.EstablishedBraneWorldvolumeDecouplingAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedBraneWorldvolumeDecouplingAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_decoupling_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BraneWorldvolumeDecouplingInterpretation
        Theory World System Description Limit}
    {theory : Theory}
    {world : World}
    {model : BraneWorldvolumeDecouplingModel System Description Limit}
    (grounded :
      context.TheoryModelGroundedBraneWorldvolumeDecouplingAt
        interpretation theory world model) :
    context.BraneWorldvolumeDecouplingRouteApplicableAt model :=
  context.established_decoupling_exposes_complete_route grounded.1

theorem grounded_decoupling_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BraneWorldvolumeDecouplingInterpretation
        Theory World System Description Limit}
    {theory : Theory}
    {world : World}
    {model : BraneWorldvolumeDecouplingModel System Description Limit}
    (grounded :
      context.TheoryModelGroundedBraneWorldvolumeDecouplingAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_decoupling_transfers_all_shared_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BraneWorldvolumeDecouplingInterpretation
        Theory World System Description Limit}
    {theory : Theory}
    {world : World}
    {model : BraneWorldvolumeDecouplingModel System Description Limit}
    (grounded :
      context.TheoryModelGroundedBraneWorldvolumeDecouplingAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (decouplingTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (decouplingWorldAt world model) claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨context.established_decoupling_exposes_selected_semantics grounded.1,
      context.established_decoupling_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

inductive TestSystem where
  | selected
deriving DecidableEq

inductive TestDescription where
  | parent
  | worldvolume
  | bulk
deriving DecidableEq

inductive TestLimit where
  | lowEnergy
deriving DecidableEq

def survivalOnly :
    BraneWorldvolumeDecouplingContext
      TestSystem TestDescription TestLimit where
  selectedSystem := .selected
  selectedParentDescription := .parent
  selectedWorldvolumeDescription := .worldvolume
  selectedAsymptoticBulkDescription := .bulk
  selectedLimit := .lowEnergy
  selectedBraneSystem := fun _ => True
  parentDescription := fun _ description => description = .parent
  worldvolumeDescription := fun _ description => description = .worldvolume
  asymptoticBulkDescription := fun _ description => description = .bulk
  fieldTheoryLimit := fun _ limit => limit = .lowEnergy
  survivesLimit := fun description _ => description = .worldvolume
  lowEnergySectorOf := fun _ _ _ => True
  decouplesFrom := fun _ _ _ => False

def survivalOnlyModel :
    BraneWorldvolumeDecouplingModel
      TestSystem TestDescription TestLimit :=
  survivalOnly.selectedModel

theorem setup_and_survival_do_not_imply_open_string_decoupling :
    survivalOnly.BraneLimitSetupAt survivalOnlyModel ∧
      survivalOnly.WorldvolumeSurvivesAt survivalOnlyModel ∧
      ¬survivalOnly.OpenStringLowEnergyDecompositionAt
        survivalOnlyModel := by
  exact
    ⟨⟨trivial, rfl, rfl, rfl, rfl,
        by simp [survivalOnlyModel, survivalOnly, selectedModel, modelAt],
        by simp [survivalOnlyModel, survivalOnly, selectedModel, modelAt],
        by simp [survivalOnlyModel, survivalOnly, selectedModel, modelAt]⟩,
      rfl,
      by
        simp [
          survivalOnlyModel, selectedModel, survivalOnly, modelAt,
          OpenStringLowEnergyDecompositionAt,
          BraneWorldvolumeDecouplingModel.OpenStringLowEnergyDecomposition]⟩

def oneWayOnly :
    BraneWorldvolumeDecouplingContext
      TestSystem TestDescription TestLimit where
  selectedSystem := .selected
  selectedParentDescription := .parent
  selectedWorldvolumeDescription := .worldvolume
  selectedAsymptoticBulkDescription := .bulk
  selectedLimit := .lowEnergy
  selectedBraneSystem := fun _ => True
  parentDescription := fun _ description => description = .parent
  worldvolumeDescription := fun _ description => description = .worldvolume
  asymptoticBulkDescription := fun _ description => description = .bulk
  fieldTheoryLimit := fun _ limit => limit = .lowEnergy
  survivesLimit := fun _ _ => True
  lowEnergySectorOf := fun _ _ _ => True
  decouplesFrom := fun left right _ =>
    left = .worldvolume ∧ right = .bulk

def oneWayOnlyModel :
    BraneWorldvolumeDecouplingModel
      TestSystem TestDescription TestLimit :=
  oneWayOnly.selectedModel

theorem one_way_decoupling_does_not_supply_mutual_decomposition :
    oneWayOnlyModel.decouplesFrom .worldvolume .bulk .lowEnergy ∧
      ¬oneWayOnly.OpenStringLowEnergyDecompositionAt
        oneWayOnlyModel := by
  exact
    ⟨⟨rfl, rfl⟩,
      by
        simp [
          oneWayOnlyModel, selectedModel, oneWayOnly, modelAt,
          OpenStringLowEnergyDecompositionAt,
          BraneWorldvolumeDecouplingModel.OpenStringLowEnergyDecomposition]⟩

theorem surviving_low_energy_sector_without_decoupling_is_not_derivational_reduction :
    let model := survivalOnlyModel
    let reduction := model.toWorldvolumeDerivationalReductionContext
    reduction.realizes
        model.selectedParentBraneLimitDescription
          model.selectedSurvivingWorldvolumeLimitDescription ∧
      ¬reduction.microSupports
          model.selectedParentBraneLimitDescription
            model.selectedDecoupledWorldvolumeLimitBehavior ∧
        ¬reduction.macroExhibits
            model.selectedSurvivingWorldvolumeLimitDescription
              model.selectedDecoupledWorldvolumeLimitBehavior ∧
          ¬model.DirectBraneWorldvolumeDerivationalReductionAt := by
  simp [survivalOnlyModel, survivalOnly, selectedModel, modelAt,
    BraneWorldvolumeDecouplingModel.toWorldvolumeDerivationalReductionContext,
    BraneWorldvolumeDecouplingModel.selectedParentBraneLimitDescription,
    BraneWorldvolumeDecouplingModel.selectedSurvivingWorldvolumeLimitDescription,
    BraneWorldvolumeDecouplingModel.selectedDecoupledWorldvolumeLimitBehavior,
    BraneWorldvolumeDecouplingModel.DirectBraneWorldvolumeDerivationalReductionAt,
    BraneWorldvolumeDecouplingModel.BraneLimitSetup,
    BraneWorldvolumeDecouplingModel.WorldvolumeSurvives,
    BraneWorldvolumeDecouplingModel.OpenStringLowEnergyDecomposition]

theorem one_way_decoupling_is_not_worldvolume_derivational_reduction :
    let model := oneWayOnlyModel
    let reduction := model.toWorldvolumeDerivationalReductionContext
    reduction.realizes
        model.selectedParentBraneLimitDescription
          model.selectedSurvivingWorldvolumeLimitDescription ∧
      model.decouplesFrom model.worldvolume model.asymptoticBulk model.limit ∧
        ¬reduction.microSupports
            model.selectedParentBraneLimitDescription
              model.selectedDecoupledWorldvolumeLimitBehavior ∧
          ¬model.DirectBraneWorldvolumeDerivationalReductionAt := by
  simp [oneWayOnlyModel, oneWayOnly, selectedModel, modelAt,
    BraneWorldvolumeDecouplingModel.toWorldvolumeDerivationalReductionContext,
    BraneWorldvolumeDecouplingModel.selectedParentBraneLimitDescription,
    BraneWorldvolumeDecouplingModel.selectedSurvivingWorldvolumeLimitDescription,
    BraneWorldvolumeDecouplingModel.selectedDecoupledWorldvolumeLimitBehavior,
    BraneWorldvolumeDecouplingModel.DirectBraneWorldvolumeDerivationalReductionAt,
    BraneWorldvolumeDecouplingModel.BraneLimitSetup,
    BraneWorldvolumeDecouplingModel.WorldvolumeSurvives,
    BraneWorldvolumeDecouplingModel.OpenStringLowEnergyDecomposition]

def vacuousCalculation :
    BraneWorldvolumeDecouplingContext
      TestSystem TestDescription TestLimit where
  selectedSystem := .selected
  selectedParentDescription := .parent
  selectedWorldvolumeDescription := .worldvolume
  selectedAsymptoticBulkDescription := .bulk
  selectedLimit := .lowEnergy
  selectedBraneSystem := fun _ => False
  parentDescription := fun _ _ => True
  worldvolumeDescription := fun _ _ => True
  asymptoticBulkDescription := fun _ _ => True
  fieldTheoryLimit := fun _ _ => True
  survivesLimit := fun _ _ => False
  lowEnergySectorOf := fun _ _ _ => False
  decouplesFrom := fun _ _ _ => False

def vacuousCalculationModel :
    BraneWorldvolumeDecouplingModel
      TestSystem TestDescription TestLimit :=
  vacuousCalculation.selectedModel

theorem implication_valued_calculation_without_setup_is_not_applicable :
    vacuousCalculation.WorldvolumeDecouplingCalculationAt
        vacuousCalculationModel ∧
      ¬vacuousCalculation.BraneWorldvolumeDecouplingRouteApplicableAt
        vacuousCalculationModel := by
  constructor
  · intro setup
    exact False.elim setup.1
  · simp [
      BraneWorldvolumeDecouplingRouteApplicableAt,
      BraneWorldvolumeDecouplingModel.TechnicalRouteApplicable,
      BraneWorldvolumeDecouplingModel.BraneLimitSetup,
      vacuousCalculationModel, selectedModel, vacuousCalculation, modelAt]

/--
The implication-valued calculation can hold with no brane-limit setup, but
the direct model-native result cannot: it separately retains that setup.
-/
theorem
    implication_valued_calculation_without_setup_is_not_directly_nonvacuous :
    vacuousCalculationModel.WorldvolumeDecouplingCalculation /\
      ¬vacuousCalculationModel.NonvacuousBraneWorldvolumeDecouplingAt := by
  constructor
  · intro setup
    exact False.elim setup.1
  · intro direct
    exact direct.1.1

/--
All surviving-and-decoupled output relations may obtain while the selected
brane setup is absent. The phenomenon therefore does not explain itself.
-/
def phenomenonWithoutSetup :
    BraneWorldvolumeDecouplingContext
      TestSystem TestDescription TestLimit where
  selectedSystem := .selected
  selectedParentDescription := .parent
  selectedWorldvolumeDescription := .worldvolume
  selectedAsymptoticBulkDescription := .bulk
  selectedLimit := .lowEnergy
  selectedBraneSystem := fun _ => False
  parentDescription := fun _ description => description = .parent
  worldvolumeDescription := fun _ description => description = .worldvolume
  asymptoticBulkDescription := fun _ description => description = .bulk
  fieldTheoryLimit := fun _ limit => limit = .lowEnergy
  survivesLimit := fun _ _ => True
  lowEnergySectorOf := fun _ _ _ => True
  decouplesFrom := fun _ _ _ => True

def phenomenonWithoutSetupModel :
    BraneWorldvolumeDecouplingModel
      TestSystem TestDescription TestLimit :=
  phenomenonWithoutSetup.selectedModel

theorem
    decoupled_worldvolume_phenomenon_without_setup_has_no_structural_explanation :
    (phenomenonWithoutSetupModel
        |>.SurvivingMutuallyDecoupledWorldvolumePhenomenonAt) ∧
      ¬(phenomenonWithoutSetup
        |>.DirectStructuralBraneWorldvolumeDecouplingExplanationAt
          phenomenonWithoutSetupModel) := by
  constructor
  · exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  · intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    exact satisfies.2.2.2.2.1.1

def completedContext :
    BraneWorldvolumeDecouplingContext
      TestSystem TestDescription TestLimit where
  selectedSystem := .selected
  selectedParentDescription := .parent
  selectedWorldvolumeDescription := .worldvolume
  selectedAsymptoticBulkDescription := .bulk
  selectedLimit := .lowEnergy
  selectedBraneSystem := fun _ => True
  parentDescription := fun _ description => description = .parent
  worldvolumeDescription := fun _ description => description = .worldvolume
  asymptoticBulkDescription := fun _ description => description = .bulk
  fieldTheoryLimit := fun _ limit => limit = .lowEnergy
  survivesLimit := fun description _ => description = .worldvolume
  lowEnergySectorOf := fun _ _ _ => True
  decouplesFrom := fun _ _ _ => True

def completedModel :
    BraneWorldvolumeDecouplingModel
      TestSystem TestDescription TestLimit :=
  completedContext.selectedModel

def completedRoute :
    completedContext.BraneWorldvolumeDecouplingRouteApplicableAt
      completedModel := by
  apply
    completedContext.setup_and_calculation_make_decoupling_route_applicable
  · rfl
  · exact
      ⟨trivial, rfl, rfl, rfl, rfl,
        by
          change TestDescription.parent ≠ TestDescription.worldvolume
          decide,
        by
          change TestDescription.parent ≠ TestDescription.bulk
          decide,
        by
          change TestDescription.worldvolume ≠ TestDescription.bulk
          decide⟩
  intro _
  exact ⟨rfl, trivial, trivial, trivial, trivial⟩

theorem completed_decoupling_result :
    completedContext.EstablishedBraneWorldvolumeDecouplingAt
      completedModel := by
  exact
    completedContext
      |>.applicable_route_establishes_brane_worldvolume_decoupling
        completedRoute

theorem
    completed_decoupling_exhibits_nonvacuous_brane_worldvolume_decoupling :
    completedModel.NonvacuousBraneWorldvolumeDecouplingAt :=
  completedContext
    |>.established_decoupling_exhibits_nonvacuous_brane_worldvolume_decoupling
      completed_decoupling_result

/--
A complete route and route-only derivational reduction do not manufacture a
paper-local source derivation.
-/
theorem
    completed_decoupling_and_route_without_source_derivation_have_no_source_derivational_reduction :
    completedContext.EstablishedBraneWorldvolumeDecouplingAt completedModel ∧
      completedModel.DirectBraneWorldvolumeDerivationalReductionAt ∧
        completedContext.BraneWorldvolumeDecouplingRouteApplicableAt
            completedModel ∧
          ¬completedModel.DirectSourceBraneWorldvolumeDerivationalReductionAt
            () (fun _ : Unit => False) := by
  have routeOnly :
      completedModel.DirectBraneWorldvolumeDerivationalReductionAt :=
    completedContext
      |>.applicable_route_realizes_brane_worldvolume_derivational_reduction
        completedRoute
  refine
    ⟨completed_decoupling_result, routeOnly, completedRoute, ?_⟩
  intro sourced
  exact sourced.2.2.1.2.2.1

/--
Completed decoupling output and ordinary structural explanation still do not
determine which paper-local derivation supplied the low-energy construction.
-/
theorem
    completed_decoupling_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedContext.EstablishedBraneWorldvolumeDecouplingAt completedModel ∧
      completedContext.DirectStructuralBraneWorldvolumeDecouplingExplanationAt
        completedModel ∧
        ¬(completedContext
          |>.DirectSourceStructuralBraneWorldvolumeDecouplingExplanationAt
            completedModel () (fun _ : Unit => False)) := by
  have ordinary :=
    completedContext
      |>.applicable_route_realizes_structural_brane_worldvolume_decoupling_explanation
        completedRoute
  refine ⟨completed_decoupling_result, ordinary, ?_⟩
  intro sourceExplanation
  exact
    completedContext
      |>.source_structural_brane_worldvolume_decoupling_explanation_exposes_derivation
        completedModel sourceExplanation

inductive TestTheory where
  | theory

inductive TestWorld where
  | world

def ungroundedInterpretation :
    BraneWorldvolumeDecouplingInterpretation
      TestTheory TestWorld TestSystem TestDescription TestLimit where
  theoryUsesDecouplingModel := fun _ _ => False
  decouplingModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_decoupling_does_not_supply_theory_model_grounding :
    completedContext.EstablishedBraneWorldvolumeDecouplingAt
        completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        ungroundedInterpretation .theory .world completedModel := by
  constructor
  · exact completed_decoupling_result
  · intro grounding
    exact grounding.1.1.2.2.2

def claimsOnlyInterpretation :
    BraneWorldvolumeDecouplingInterpretation
      TestTheory TestWorld TestSystem TestDescription TestLimit where
  theoryUsesDecouplingModel := fun _ _ => True
  decouplingModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def groundingWithoutDecouplingRoute :
    BraneWorldvolumeDecouplingContext
      TestSystem TestDescription TestLimit :=
  { completedContext with
    survivesLimit := fun _ _ => False
    lowEnergySectorOf := fun _ _ _ => False
    decouplesFrom := fun _ _ _ => False }

def groundingWithoutDecouplingRouteModel :
    BraneWorldvolumeDecouplingModel
      TestSystem TestDescription TestLimit :=
  groundingWithoutDecouplingRoute.selectedModel

def declaredGroundingWithoutDecouplingRoute :
    groundingWithoutDecouplingRoute.TheoryModelGroundingAt
      claimsOnlyInterpretation
      .theory .world groundingWithoutDecouplingRouteModel := by
  apply
    groundingWithoutDecouplingRoute
      |>.theory_model_inputs_establish_grounding
        claimsOnlyInterpretation
        .theory .world groundingWithoutDecouplingRouteModel
  · rfl
  · simp [BraneLimitSetupAt,
      BraneWorldvolumeDecouplingModel.BraneLimitSetup,
      groundingWithoutDecouplingRouteModel,
      groundingWithoutDecouplingRoute, completedContext, selectedModel,
      modelAt]
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_decoupling_route :
    groundingWithoutDecouplingRoute.TheoryModelGroundingAt
        claimsOnlyInterpretation
        .theory .world groundingWithoutDecouplingRouteModel ∧
      ¬(groundingWithoutDecouplingRoute
        |>.BraneWorldvolumeDecouplingRouteApplicableAt
          groundingWithoutDecouplingRouteModel) := by
  constructor
  · exact declaredGroundingWithoutDecouplingRoute
  · intro route
    exact (route.2.2 route.2.1).1

theorem absent_brane_limit_setup_cannot_supply_theory_model_grounding :
    ¬vacuousCalculation.TheoryModelGroundingAt
      claimsOnlyInterpretation .theory .world vacuousCalculationModel := by
  intro grounding
  exact
    (vacuousCalculation
      |>.theory_model_grounding_exposes_selected_setup grounding).2.1

theorem theory_and_world_claims_do_not_reconstruct_decoupling_route :
    let semantics :=
      groundingWithoutDecouplingRoute.toTheoryModelContext
        claimsOnlyInterpretation
    let theory :=
      decouplingTheoryAt TestTheory.theory
        groundingWithoutDecouplingRouteModel
    let world :=
      decouplingWorldAt TestWorld.world
        groundingWithoutDecouplingRouteModel
    (∀ claim, semantics.theoryEntails theory claim ()) ∧
      (∀ claim, semantics.trueIn world claim ()) ∧
        ¬(groundingWithoutDecouplingRoute
          |>.EstablishedBraneWorldvolumeDecouplingAt
            groundingWithoutDecouplingRouteModel) := by
  dsimp
  constructor
  · intro _claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro _claim
      exact ⟨trivial, trivial⟩
    · intro established
      exact
        theory_model_grounding_does_not_supply_decoupling_route.2
          (groundingWithoutDecouplingRoute
            |>.established_decoupling_exposes_complete_route established)

/-- A finite context auditing every component retained by exact model equality. -/
def selectedSemanticsContext :
    BraneWorldvolumeDecouplingContext Bool Bool Bool where
  selectedSystem := false
  selectedParentDescription := false
  selectedWorldvolumeDescription := false
  selectedAsymptoticBulkDescription := false
  selectedLimit := false
  selectedBraneSystem := fun _ => False
  parentDescription := fun _ _ => False
  worldvolumeDescription := fun _ _ => False
  asymptoticBulkDescription := fun _ _ => False
  fieldTheoryLimit := fun _ _ => False
  survivesLimit := fun _ _ => False
  lowEnergySectorOf := fun _ _ _ => False
  decouplesFrom := fun _ _ _ => False

def selectedSemanticsModel :
    BraneWorldvolumeDecouplingModel Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedSystemModel :
    BraneWorldvolumeDecouplingModel Bool Bool Bool :=
  { selectedSemanticsModel with system := true }

def changedParentDescriptionModel :
    BraneWorldvolumeDecouplingModel Bool Bool Bool :=
  { selectedSemanticsModel with parent := true }

def changedWorldvolumeDescriptionModel :
    BraneWorldvolumeDecouplingModel Bool Bool Bool :=
  { selectedSemanticsModel with worldvolume := true }

def changedAsymptoticBulkDescriptionModel :
    BraneWorldvolumeDecouplingModel Bool Bool Bool :=
  { selectedSemanticsModel with asymptoticBulk := true }

def changedLimitModel :
    BraneWorldvolumeDecouplingModel Bool Bool Bool :=
  { selectedSemanticsModel with limit := true }

def changedSelectedBraneSystemModel :
    BraneWorldvolumeDecouplingModel Bool Bool Bool :=
  { selectedSemanticsModel with selectedBraneSystem := fun _ => True }

def changedParentRelationModel :
    BraneWorldvolumeDecouplingModel Bool Bool Bool :=
  { selectedSemanticsModel with parentDescription := fun _ _ => True }

def changedWorldvolumeRelationModel :
    BraneWorldvolumeDecouplingModel Bool Bool Bool :=
  { selectedSemanticsModel with worldvolumeDescription := fun _ _ => True }

def changedAsymptoticBulkRelationModel :
    BraneWorldvolumeDecouplingModel Bool Bool Bool :=
  {
    selectedSemanticsModel with
    asymptoticBulkDescription := fun _ _ => True
  }

def changedFieldTheoryLimitModel :
    BraneWorldvolumeDecouplingModel Bool Bool Bool :=
  { selectedSemanticsModel with fieldTheoryLimit := fun _ _ => True }

def changedSurvivalRelationModel :
    BraneWorldvolumeDecouplingModel Bool Bool Bool :=
  { selectedSemanticsModel with survivesLimit := fun _ _ => True }

def changedLowEnergySectorRelationModel :
    BraneWorldvolumeDecouplingModel Bool Bool Bool :=
  { selectedSemanticsModel with lowEnergySectorOf := fun _ _ _ => True }

def changedDecouplingRelationModel :
    BraneWorldvolumeDecouplingModel Bool Bool Bool :=
  { selectedSemanticsModel with decouplesFrom := fun _ _ _ => True }

/--
A route-shaped finite model with distinct parent, worldvolume, and asymptotic
bulk descriptions. It audits completed open-string decoupling rather than
only equality with a selected record.
-/
def directSensitivityModel :
    BraneWorldvolumeDecouplingModel Bool TestDescription Bool where
  system := false
  parent := TestDescription.parent
  worldvolume := TestDescription.worldvolume
  asymptoticBulk := TestDescription.bulk
  limit := false
  selectedBraneSystem := fun system => system = false
  parentDescription := fun system description =>
    system = false /\ description = TestDescription.parent
  worldvolumeDescription := fun system description =>
    system = false /\ description = TestDescription.worldvolume
  asymptoticBulkDescription := fun system description =>
    system = false /\ description = TestDescription.bulk
  fieldTheoryLimit := fun system limit =>
    system = false /\ limit = false
  survivesLimit := fun description limit =>
    description = TestDescription.worldvolume /\ limit = false
  lowEnergySectorOf := fun sector parentDescription limit =>
    (sector = TestDescription.worldvolume ∨ sector = TestDescription.bulk) /\
      parentDescription = TestDescription.parent /\
        limit = false
  decouplesFrom := fun left right limit =>
    ((left = TestDescription.worldvolume /\
        right = TestDescription.bulk) ∨
      (left = TestDescription.bulk /\
        right = TestDescription.worldvolume)) /\
        limit = false

def directChangedSystemModel :=
  { directSensitivityModel with system := true }
def directChangedParentDescriptionModel :=
  { directSensitivityModel with parent := TestDescription.worldvolume }
def directChangedWorldvolumeDescriptionModel :=
  { directSensitivityModel with worldvolume := TestDescription.parent }
def directChangedAsymptoticBulkDescriptionModel :=
  { directSensitivityModel with asymptoticBulk := TestDescription.parent }
def directChangedLimitModel :=
  { directSensitivityModel with limit := true }

def directChangedSelectedBraneSystemModel :=
  { directSensitivityModel with selectedBraneSystem := fun _ => False }
def directChangedParentRelationModel :=
  { directSensitivityModel with parentDescription := fun _ _ => False }
def directChangedWorldvolumeRelationModel :=
  { directSensitivityModel with worldvolumeDescription := fun _ _ => False }
def directChangedAsymptoticBulkRelationModel :=
  { directSensitivityModel with
      asymptoticBulkDescription := fun _ _ => False }
def directChangedFieldTheoryLimitModel :=
  { directSensitivityModel with fieldTheoryLimit := fun _ _ => False }
def directChangedSurvivalRelationModel :=
  { directSensitivityModel with survivesLimit := fun _ _ => False }
def directChangedLowEnergySectorRelationModel :=
  { directSensitivityModel with lowEnergySectorOf := fun _ _ _ => False }
def directChangedDecouplingRelationModel :=
  { directSensitivityModel with decouplesFrom := fun _ _ _ => False }

theorem all_five_selected_brane_decoupling_indices_are_observable :
    (selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          selectedSemanticsModel) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedSystemModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedParentDescriptionModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedWorldvolumeDescriptionModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedAsymptoticBulkDescriptionModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedLimitModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.system) selected
    simp [
      changedSystemModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.parent) selected
    simp [
      changedParentDescriptionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.worldvolume) selected
    simp [
      changedWorldvolumeDescriptionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.asymptoticBulk) selected
    simp [
      changedAsymptoticBulkDescriptionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.limit) selected
    simp [
      changedLimitModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed

theorem selected_brane_decoupling_relations_are_not_semantically_inert :
    (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedSelectedBraneSystemModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedParentRelationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedWorldvolumeRelationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedAsymptoticBulkRelationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedFieldTheoryLimitModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedSurvivalRelationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedLowEnergySectorRelationModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedDecouplingRelationModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg (fun model => model.selectedBraneSystem false) selected
    simp [
      changedSelectedBraneSystemModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.parentDescription false false) selected
    simp [
      changedParentRelationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.worldvolumeDescription false false)
        selected
    simp [
      changedWorldvolumeRelationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.asymptoticBulkDescription false false)
        selected
    simp [
      changedAsymptoticBulkRelationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.fieldTheoryLimit false false) selected
    simp [
      changedFieldTheoryLimitModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.survivesLimit false false) selected
    simp [
      changedSurvivalRelationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.lowEnergySectorOf false false false)
        selected
    simp [
      changedLowEnergySectorRelationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.decouplesFrom false false false) selected
    simp [
      changedDecouplingRelationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed

theorem
    selected_brane_decoupling_indices_and_relations_are_not_semantically_inert :
    ((selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          selectedSemanticsModel) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedSystemModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedParentDescriptionModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedWorldvolumeDescriptionModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedAsymptoticBulkDescriptionModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedLimitModel)) ∧
    ((¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedSelectedBraneSystemModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedParentRelationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedWorldvolumeRelationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedAsymptoticBulkRelationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedFieldTheoryLimitModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedSurvivalRelationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedLowEnergySectorRelationModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
          changedDecouplingRelationModel)) :=
  ⟨all_five_selected_brane_decoupling_indices_are_observable,
    selected_brane_decoupling_relations_are_not_semantically_inert⟩

theorem
    direct_sensitivity_model_exhibits_nonvacuous_brane_worldvolume_decoupling :
    directSensitivityModel.NonvacuousBraneWorldvolumeDecouplingAt := by
  simp [BraneWorldvolumeDecouplingModel.NonvacuousBraneWorldvolumeDecouplingAt,
    BraneWorldvolumeDecouplingModel.BraneLimitSetup,
    BraneWorldvolumeDecouplingModel.WorldvolumeSurvives,
    BraneWorldvolumeDecouplingModel.OpenStringLowEnergyDecomposition,
    directSensitivityModel]

theorem
    all_five_selected_indices_directly_change_nonvacuous_brane_worldvolume_decoupling :
    directSensitivityModel.NonvacuousBraneWorldvolumeDecouplingAt /\
      ¬directChangedSystemModel.NonvacuousBraneWorldvolumeDecouplingAt /\
        ¬directChangedParentDescriptionModel.NonvacuousBraneWorldvolumeDecouplingAt /\
          ¬directChangedWorldvolumeDescriptionModel.NonvacuousBraneWorldvolumeDecouplingAt /\
            ¬directChangedAsymptoticBulkDescriptionModel.NonvacuousBraneWorldvolumeDecouplingAt /\
              ¬directChangedLimitModel.NonvacuousBraneWorldvolumeDecouplingAt := by
  refine
    ⟨direct_sensitivity_model_exhibits_nonvacuous_brane_worldvolume_decoupling,
      ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [BraneWorldvolumeDecouplingModel.NonvacuousBraneWorldvolumeDecouplingAt,
      BraneWorldvolumeDecouplingModel.BraneLimitSetup,
      BraneWorldvolumeDecouplingModel.WorldvolumeSurvives,
      BraneWorldvolumeDecouplingModel.OpenStringLowEnergyDecomposition,
      directChangedSystemModel, directChangedParentDescriptionModel,
      directChangedWorldvolumeDescriptionModel,
      directChangedAsymptoticBulkDescriptionModel, directChangedLimitModel,
      directSensitivityModel]

theorem
    all_eight_relation_families_directly_change_nonvacuous_brane_worldvolume_decoupling :
    directSensitivityModel.NonvacuousBraneWorldvolumeDecouplingAt /\
      ¬directChangedSelectedBraneSystemModel.NonvacuousBraneWorldvolumeDecouplingAt /\
        ¬directChangedParentRelationModel.NonvacuousBraneWorldvolumeDecouplingAt /\
          ¬directChangedWorldvolumeRelationModel.NonvacuousBraneWorldvolumeDecouplingAt /\
            ¬directChangedAsymptoticBulkRelationModel.NonvacuousBraneWorldvolumeDecouplingAt /\
              ¬directChangedFieldTheoryLimitModel.NonvacuousBraneWorldvolumeDecouplingAt /\
                ¬directChangedSurvivalRelationModel.NonvacuousBraneWorldvolumeDecouplingAt /\
                  ¬directChangedLowEnergySectorRelationModel.NonvacuousBraneWorldvolumeDecouplingAt /\
                    ¬directChangedDecouplingRelationModel.NonvacuousBraneWorldvolumeDecouplingAt := by
  refine
    ⟨direct_sensitivity_model_exhibits_nonvacuous_brane_worldvolume_decoupling,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [BraneWorldvolumeDecouplingModel.NonvacuousBraneWorldvolumeDecouplingAt,
      BraneWorldvolumeDecouplingModel.BraneLimitSetup,
      BraneWorldvolumeDecouplingModel.WorldvolumeSurvives,
      BraneWorldvolumeDecouplingModel.OpenStringLowEnergyDecomposition,
      directChangedSelectedBraneSystemModel,
      directChangedParentRelationModel, directChangedWorldvolumeRelationModel,
      directChangedAsymptoticBulkRelationModel,
      directChangedFieldTheoryLimitModel, directChangedSurvivalRelationModel,
      directChangedLowEnergySectorRelationModel,
      directChangedDecouplingRelationModel, directSensitivityModel]

inductive PhysicalBraneDecouplingSource where
  | maldacena1997D3
  | itzhakiEtAl1998D2
  | itzhakiEtAl1998D6
deriving DecidableEq, Repr

structure PhysicalBraneDecouplingReadout where
  source : PhysicalBraneDecouplingSource
  spatialBraneDimension : Nat
  worldvolumeDimension : Nat
  bulkSpacetimeDimension : Nat
  transverseSpatialDimension : Nat
  gaugeRank : Nat
  radialEnergyScale : Nat
  yangMillsCouplingSquared : Nat
  effectiveCouplingSquared : Nat
  alphaPrimeTendsToZero : Bool
  radialEnergyHeldFixed : Bool
  yangMillsCouplingHeldFixed : Bool
  stringCouplingHeldFixed : Bool
  openStringWorldvolumeSurvives : Bool
  asymptoticClosedStringsDecouple : Bool
  bulkGeodesicsCanEscapeNearHorizonRegion : Bool
  fullHolographicDualityEstablishedByDecoupling : Bool

def physicalMaldacena1997D3Decoupling :
    PhysicalBraneDecouplingReadout where
  source := .maldacena1997D3
  spatialBraneDimension := 3
  worldvolumeDimension := 4
  bulkSpacetimeDimension := 10
  transverseSpatialDimension := 6
  gaugeRank := 8
  radialEnergyScale := 2
  yangMillsCouplingSquared := 1
  effectiveCouplingSquared := 8
  alphaPrimeTendsToZero := true
  radialEnergyHeldFixed := true
  yangMillsCouplingHeldFixed := true
  stringCouplingHeldFixed := true
  openStringWorldvolumeSurvives := true
  asymptoticClosedStringsDecouple := true
  bulkGeodesicsCanEscapeNearHorizonRegion := false
  fullHolographicDualityEstablishedByDecoupling := false

def physicalItzhakiEtAl1998D2Decoupling :
    PhysicalBraneDecouplingReadout where
  source := .itzhakiEtAl1998D2
  spatialBraneDimension := 2
  worldvolumeDimension := 3
  bulkSpacetimeDimension := 10
  transverseSpatialDimension := 7
  gaugeRank := 8
  radialEnergyScale := 2
  yangMillsCouplingSquared := 1
  effectiveCouplingSquared := 4
  alphaPrimeTendsToZero := true
  radialEnergyHeldFixed := true
  yangMillsCouplingHeldFixed := true
  stringCouplingHeldFixed := false
  openStringWorldvolumeSurvives := true
  asymptoticClosedStringsDecouple := true
  bulkGeodesicsCanEscapeNearHorizonRegion := false
  fullHolographicDualityEstablishedByDecoupling := false

def physicalItzhakiEtAl1998D6NonDecoupling :
    PhysicalBraneDecouplingReadout where
  source := .itzhakiEtAl1998D6
  spatialBraneDimension := 6
  worldvolumeDimension := 7
  bulkSpacetimeDimension := 10
  transverseSpatialDimension := 3
  gaugeRank := 8
  radialEnergyScale := 2
  yangMillsCouplingSquared := 1
  effectiveCouplingSquared := 64
  alphaPrimeTendsToZero := true
  radialEnergyHeldFixed := true
  yangMillsCouplingHeldFixed := true
  stringCouplingHeldFixed := false
  openStringWorldvolumeSurvives := true
  asymptoticClosedStringsDecouple := false
  bulkGeodesicsCanEscapeNearHorizonRegion := true
  fullHolographicDualityEstablishedByDecoupling := false

def PhysicalMaldacenaD3DecouplingAt
    (readout : PhysicalBraneDecouplingReadout) : Prop :=
  readout.source = .maldacena1997D3 ∧
    readout.spatialBraneDimension = 3 ∧
      readout.worldvolumeDimension = readout.spatialBraneDimension + 1 ∧
        readout.transverseSpatialDimension =
            readout.bulkSpacetimeDimension -
              readout.worldvolumeDimension ∧
          readout.effectiveCouplingSquared =
              readout.yangMillsCouplingSquared * readout.gaugeRank ∧
            readout.alphaPrimeTendsToZero = true ∧
              readout.radialEnergyHeldFixed = true ∧
                readout.yangMillsCouplingHeldFixed = true ∧
                  readout.openStringWorldvolumeSurvives = true ∧
                    readout.asymptoticClosedStringsDecouple = true ∧
                      readout.bulkGeodesicsCanEscapeNearHorizonRegion = false ∧
                        readout.fullHolographicDualityEstablishedByDecoupling =
                          false

def PhysicalItzhakiD2DecouplingAt
    (readout : PhysicalBraneDecouplingReadout) : Prop :=
  readout.source = .itzhakiEtAl1998D2 ∧
    readout.spatialBraneDimension = 2 ∧
      readout.worldvolumeDimension = readout.spatialBraneDimension + 1 ∧
        readout.transverseSpatialDimension =
            readout.bulkSpacetimeDimension -
              readout.worldvolumeDimension ∧
          readout.effectiveCouplingSquared * readout.radialEnergyScale =
              readout.yangMillsCouplingSquared * readout.gaugeRank ∧
            readout.alphaPrimeTendsToZero = true ∧
              readout.radialEnergyHeldFixed = true ∧
                readout.yangMillsCouplingHeldFixed = true ∧
                  readout.stringCouplingHeldFixed = false ∧
                    readout.asymptoticClosedStringsDecouple = true ∧
                      readout.bulkGeodesicsCanEscapeNearHorizonRegion = false ∧
                        readout.fullHolographicDualityEstablishedByDecoupling =
                          false

def PhysicalItzhakiD6NonDecouplingAt
    (readout : PhysicalBraneDecouplingReadout) : Prop :=
  readout.source = .itzhakiEtAl1998D6 ∧
    readout.spatialBraneDimension = 6 ∧
      readout.worldvolumeDimension = 7 ∧
        readout.transverseSpatialDimension = 3 ∧
          readout.effectiveCouplingSquared =
              readout.yangMillsCouplingSquared * readout.gaugeRank *
                readout.radialEnergyScale ^ 3 ∧
            readout.alphaPrimeTendsToZero = true ∧
              readout.radialEnergyHeldFixed = true ∧
                readout.yangMillsCouplingHeldFixed = true ∧
                  readout.openStringWorldvolumeSurvives = true ∧
                    readout.asymptoticClosedStringsDecouple = false ∧
                      readout.bulkGeodesicsCanEscapeNearHorizonRegion = true ∧
                        readout.fullHolographicDualityEstablishedByDecoupling =
                          false

theorem physical_maldacena_d3_decoupling_is_nonvacuous :
    PhysicalMaldacenaD3DecouplingAt
      physicalMaldacena1997D3Decoupling := by
  simp [PhysicalMaldacenaD3DecouplingAt,
    physicalMaldacena1997D3Decoupling]

theorem physical_itzhaki_d2_decoupling_is_nonvacuous :
    PhysicalItzhakiD2DecouplingAt
      physicalItzhakiEtAl1998D2Decoupling := by
  simp [PhysicalItzhakiD2DecouplingAt,
    physicalItzhakiEtAl1998D2Decoupling]

theorem physical_itzhaki_d6_nondecoupling_is_nonvacuous :
    PhysicalItzhakiD6NonDecouplingAt
      physicalItzhakiEtAl1998D6NonDecoupling := by
  simp [PhysicalItzhakiD6NonDecouplingAt,
    physicalItzhakiEtAl1998D6NonDecoupling]

def physicalD3WrongWorldvolumeDimension :
    PhysicalBraneDecouplingReadout :=
  { physicalMaldacena1997D3Decoupling with worldvolumeDimension := 3 }

def physicalD2StringCouplingIncorrectlyHeldFixed :
    PhysicalBraneDecouplingReadout :=
  { physicalItzhakiEtAl1998D2Decoupling with
    stringCouplingHeldFixed := true }

def physicalD6BulkDecouplingOverclaim :
    PhysicalBraneDecouplingReadout :=
  { physicalItzhakiEtAl1998D6NonDecoupling with
    asymptoticClosedStringsDecouple := true }

def physicalD3DualityIncorrectlyDerivedFromDecoupling :
    PhysicalBraneDecouplingReadout :=
  { physicalMaldacena1997D3Decoupling with
    fullHolographicDualityEstablishedByDecoupling := true }

theorem physical_brane_limits_reject_wrong_scaling_and_d6_decoupling :
    ¬PhysicalMaldacenaD3DecouplingAt physicalD3WrongWorldvolumeDimension ∧
      ¬PhysicalItzhakiD2DecouplingAt
        physicalD2StringCouplingIncorrectlyHeldFixed ∧
        ¬PhysicalItzhakiD6NonDecouplingAt physicalD6BulkDecouplingOverclaim ∧
          ¬PhysicalMaldacenaD3DecouplingAt
            physicalD3DualityIncorrectlyDerivedFromDecoupling := by
  simp [PhysicalMaldacenaD3DecouplingAt,
    PhysicalItzhakiD2DecouplingAt, PhysicalItzhakiD6NonDecouplingAt,
    physicalD3WrongWorldvolumeDimension,
    physicalD2StringCouplingIncorrectlyHeldFixed,
    physicalD6BulkDecouplingOverclaim,
    physicalD3DualityIncorrectlyDerivedFromDecoupling,
    physicalMaldacena1997D3Decoupling,
    physicalItzhakiEtAl1998D2Decoupling,
    physicalItzhakiEtAl1998D6NonDecoupling]

theorem
    brane_limits_distinguish_d3_fixed_coupling_d2_running_and_d6_bulk_escape :
    PhysicalMaldacenaD3DecouplingAt
        physicalMaldacena1997D3Decoupling ∧
      PhysicalItzhakiD2DecouplingAt
        physicalItzhakiEtAl1998D2Decoupling ∧
        PhysicalItzhakiD6NonDecouplingAt
          physicalItzhakiEtAl1998D6NonDecoupling ∧
          physicalMaldacena1997D3Decoupling.worldvolumeDimension = 4 ∧
            physicalItzhakiEtAl1998D2Decoupling.worldvolumeDimension = 3 ∧
              physicalItzhakiEtAl1998D2Decoupling.effectiveCouplingSquared =
                  4 ∧
                physicalItzhakiEtAl1998D6NonDecoupling.bulkGeodesicsCanEscapeNearHorizonRegion =
                    true ∧
                  ¬PhysicalItzhakiD6NonDecouplingAt
                    physicalD6BulkDecouplingOverclaim ∧
                    ¬PhysicalMaldacenaD3DecouplingAt
                      physicalD3DualityIncorrectlyDerivedFromDecoupling := by
  simp [PhysicalMaldacenaD3DecouplingAt,
    PhysicalItzhakiD2DecouplingAt, PhysicalItzhakiD6NonDecouplingAt,
    physicalD6BulkDecouplingOverclaim,
    physicalD3DualityIncorrectlyDerivedFromDecoupling,
    physicalMaldacena1997D3Decoupling,
    physicalItzhakiEtAl1998D2Decoupling,
    physicalItzhakiEtAl1998D6NonDecoupling]

end Countermodels

end BraneWorldvolumeDecouplingContext

end PhysicsLogic.Framework
