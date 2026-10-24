import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resolvent-Decay Localization

Anderson 1958 and MacKinnon-Kramer 1981 independently use the same narrow
logical structure. A disordered system and a long-distance propagation kernel
are selected; a paper-local calculation extracts a localization descriptor
and spatial decay from that kernel; a separate paper-local interpretation
identifies localized behavior in a declared regime while retaining the
qualification that not every state or parameter value has been established
to localize.

Anderson's probabilistic Green-function argument and MacKinnon-Kramer's
controlled finite-bar numerics remain epistemically distinct through their
paper-local kernel calculations and scope predicates. The shared component
selects the actual kernel and localization descriptor rather than adding a
nominal route tag that duplicates those physical data.

The mechanism-neutral shared route does not define general Hamiltonian,
Green-function, resolvent, transfer-matrix, or transport operators. Separate
source-valued audit readouts retain Anderson's locator, heavy-tail, path,
inverse-cube, and isolated-system distinctions and MacKinnon-Kramer's finite
recursion, sampled ranges, critical uncertainties, and transport assumptions.
None of these source-specific controls is promoted into the common inference.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uKernel uDescriptor uRegime uTheory uWorld uDerivation

/--
Proof-free data retained by the repeated localization inference.

The model stores five selected indices and all eight relation families used by
the route. In particular, the negative all-state predicate is retained rather
than silently replacing a scoped localization claim by a universal one.
-/
structure ResolventDecayLocalizationModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (Kernel : Type uKernel)
    (LocalizationDescriptor : Type uDescriptor)
    (Regime : Type uRegime) where
  description : Description
  system : System
  kernel : Kernel
  localizationDescriptor : LocalizationDescriptor
  regime : Regime
  validAt : Description -> Regime -> Prop
  disorderedSystemSelectedAt : System -> Regime -> Prop
  propagationKernelSelectedAt : Kernel -> System -> Regime -> Prop
  localizationDescriptorCalculatedFromKernelAt :
    LocalizationDescriptor -> Kernel -> System -> Regime -> Prop
  spatialDecayEstablishedAt :
    Kernel -> LocalizationDescriptor -> System -> Regime -> Prop
  localizationIdentifiedFromDecayAt :
    System -> LocalizationDescriptor -> Regime -> Prop
  conclusionScopeRetainedAt : System -> Regime -> Prop
  unqualifiedAllStateLocalizationEstablishedAt : System -> Regime -> Prop

/-- The exact repeated constraint selected by one localization route. -/
structure ResolventDecayLocalizationConstraint
    (Description : Type uDescription) (System : Type uSystem)
    (Kernel : Type uKernel) (LocalizationDescriptor : Type uDescriptor)
    (Regime : Type uRegime) where
  description : Description
  system : System
  kernel : Kernel
  localizationDescriptor : LocalizationDescriptor
  regime : Regime

/-- The repeated constraint paired with one typed paper-local derivation. -/
structure ResolventDecayLocalizationDerivationConstraint
    (Description : Type uDescription) (System : Type uSystem)
    (Kernel : Type uKernel) (LocalizationDescriptor : Type uDescriptor)
    (Regime : Type uRegime) (Derivation : Type uDerivation) where
  localizationConstraint :
    ResolventDecayLocalizationConstraint
      Description System Kernel LocalizationDescriptor Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- Scoped localization identified from decay of the selected kernel. -/
structure ResolventDecayLocalizationPhenomenon
    (Description : Type uDescription) (System : Type uSystem)
    (Kernel : Type uKernel) (LocalizationDescriptor : Type uDescriptor)
    (Regime : Type uRegime) where
  description : Description
  system : System
  kernel : Kernel
  localizationDescriptor : LocalizationDescriptor
  regime : Regime

/-- A theory using the exactly selected localization model. -/
structure ResolventDecayLocalizationTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Kernel : Type uKernel)
    (LocalizationDescriptor : Type uDescriptor)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime

/-- A represented world kept distinct from model and theory. -/
structure ResolventDecayLocalizationWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Kernel : Type uKernel)
    (LocalizationDescriptor : Type uDescriptor)
    (Regime : Type uRegime) where
  world : World
  model :
    ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime

/-- Exact shared claims exposed by the repeated inference. -/
inductive ResolventDecayLocalizationClaim where
  | selectedResolventDecaySemantics
  | selectedDisorderedPropagationSetup
  | localizationDescriptorCalculation
  | localizationDescriptorFromKernel
  | spatialKernelDecay
  | localizationInterpretation
  | selectedSpatialLocalization
  | qualifiedLocalizationScope
  | unqualifiedAllStateLocalizationExcluded
  | routeApplicable
  | establishedResolventDecayLocalization
  | nonvacuousResolventDecayLocalization
deriving DecidableEq, Repr

/-- Paper-local theory and world meanings of the neutral shared claims. -/
structure ResolventDecayLocalizationInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Kernel : Type uKernel)
    (LocalizationDescriptor : Type uDescriptor)
    (Regime : Type uRegime) where
  theoryUsesResolventDecayLocalizationModel :
    Theory ->
      ResolventDecayLocalizationModel
        Description System Kernel LocalizationDescriptor Regime -> Prop
  resolventDecayLocalizationModelRepresentsWorld :
    ResolventDecayLocalizationModel
        Description System Kernel LocalizationDescriptor Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      ResolventDecayLocalizationModel
        Description System Kernel LocalizationDescriptor Regime ->
      ResolventDecayLocalizationClaim -> Prop
  physicalClaim :
    World ->
      ResolventDecayLocalizationModel
        Description System Kernel LocalizationDescriptor Regime ->
      ResolventDecayLocalizationClaim -> Prop

/-- Neutral proposition-valued vocabulary for the repeated route. -/
structure ResolventDecayLocalizationContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (Kernel : Type uKernel)
    (LocalizationDescriptor : Type uDescriptor)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedKernel : Kernel
  selectedLocalizationDescriptor : LocalizationDescriptor
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  disorderedSystemSelectedAt : System -> Regime -> Prop
  propagationKernelSelectedAt : Kernel -> System -> Regime -> Prop
  localizationDescriptorCalculatedFromKernelAt :
    LocalizationDescriptor -> Kernel -> System -> Regime -> Prop
  spatialDecayEstablishedAt :
    Kernel -> LocalizationDescriptor -> System -> Regime -> Prop
  localizationIdentifiedFromDecayAt :
    System -> LocalizationDescriptor -> Regime -> Prop
  conclusionScopeRetainedAt : System -> Regime -> Prop
  unqualifiedAllStateLocalizationEstablishedAt : System -> Regime -> Prop

namespace ResolventDecayLocalizationModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Kernel : Type uKernel}
  {LocalizationDescriptor : Type uDescriptor}
  {Regime : Type uRegime}

/-- The selected regime, disordered system, and propagation kernel. -/
def SelectedDisorderedPropagationSetup
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.disorderedSystemSelectedAt model.system model.regime ∧
      model.propagationKernelSelectedAt
        model.kernel model.system model.regime

/-- Exact output promised by the paper-local kernel calculation. -/
def LocalizationDescriptorCalculation
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  model.SelectedDisorderedPropagationSetup ->
    model.localizationDescriptorCalculatedFromKernelAt
        model.localizationDescriptor model.kernel model.system model.regime ∧
      model.spatialDecayEstablishedAt
        model.kernel model.localizationDescriptor model.system model.regime

/-- The selected calculation and both of its retained outputs. -/
def KernelDecayResult
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  model.SelectedDisorderedPropagationSetup ∧
    model.LocalizationDescriptorCalculation ∧
      model.localizationDescriptorCalculatedFromKernelAt
          model.localizationDescriptor model.kernel model.system model.regime ∧
        model.spatialDecayEstablishedAt
          model.kernel model.localizationDescriptor model.system model.regime

/--
Paper-local bridge from established kernel decay to localized behavior and its
scope. The universal all-state claim is explicitly denied.
-/
def LocalizationInterpretation
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  model.KernelDecayResult ->
    model.localizationIdentifiedFromDecayAt
        model.system model.localizationDescriptor model.regime ∧
      model.conclusionScopeRetainedAt model.system model.regime ∧
        ¬model.unqualifiedAllStateLocalizationEstablishedAt
          model.system model.regime

/--
Direct physical content of one completed localization inference. It retains
the actual disordered-propagation setup, kernel-decay outputs, scoped
localization, and explicit exclusion of an unqualified all-state conclusion
at one model. It stores neither implication-valued calculation nor
interpretation contract.
-/
def NonvacuousResolventDecayLocalizationAt
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  model.SelectedDisorderedPropagationSetup ∧
    model.localizationDescriptorCalculatedFromKernelAt
        model.localizationDescriptor model.kernel model.system model.regime ∧
      model.spatialDecayEstablishedAt
          model.kernel model.localizationDescriptor model.system model.regime ∧
        model.localizationIdentifiedFromDecayAt
            model.system model.localizationDescriptor model.regime ∧
          model.conclusionScopeRetainedAt model.system model.regime ∧
            ¬model.unqualifiedAllStateLocalizationEstablishedAt
              model.system model.regime

def selectedResolventDecayLocalizationConstraint
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) :
    ResolventDecayLocalizationConstraint
      Description System Kernel LocalizationDescriptor Regime where
  description := model.description
  system := model.system
  kernel := model.kernel
  localizationDescriptor := model.localizationDescriptor
  regime := model.regime

def selectedResolventDecayLocalizationDerivationConstraint
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ResolventDecayLocalizationDerivationConstraint
      Description System Kernel LocalizationDescriptor Regime Derivation where
  localizationConstraint :=
    model.selectedResolventDecayLocalizationConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedResolventDecayLocalizationPhenomenon
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) :
    ResolventDecayLocalizationPhenomenon
      Description System Kernel LocalizationDescriptor Regime where
  description := model.description
  system := model.system
  kernel := model.kernel
  localizationDescriptor := model.localizationDescriptor
  regime := model.regime

end ResolventDecayLocalizationModel

namespace ResolventDecayLocalizationContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Kernel : Type uKernel}
  {LocalizationDescriptor : Type uDescriptor}
  {Regime : Type uRegime}
  (context : ResolventDecayLocalizationContext
    Description System Kernel LocalizationDescriptor Regime)

/-- Construct the exact proof-free model selected by one paper adapter. -/
def modelAt
    (description : Description)
    (system : System)
    (kernel : Kernel)
    (localizationDescriptor : LocalizationDescriptor)
    (regime : Regime) :
    ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime :=
  {
    description := description
    system := system
    kernel := kernel
    localizationDescriptor := localizationDescriptor
    regime := regime
    validAt := context.validity.validAt
    disorderedSystemSelectedAt := context.disorderedSystemSelectedAt
    propagationKernelSelectedAt := context.propagationKernelSelectedAt
    localizationDescriptorCalculatedFromKernelAt :=
      context.localizationDescriptorCalculatedFromKernelAt
    spatialDecayEstablishedAt := context.spatialDecayEstablishedAt
    localizationIdentifiedFromDecayAt :=
      context.localizationIdentifiedFromDecayAt
    conclusionScopeRetainedAt := context.conclusionScopeRetainedAt
    unqualifiedAllStateLocalizationEstablishedAt :=
      context.unqualifiedAllStateLocalizationEstablishedAt
  }

/-- The unique localization model fixed by the context's five selections. -/
def selectedModel :
    ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime :=
  context.modelAt context.selectedDescription context.selectedSystem
    context.selectedKernel context.selectedLocalizationDescriptor
      context.selectedRegime

/-- Exact retention of all selected indices and relation families. -/
def SelectedResolventDecaySemanticsAt
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  model = context.selectedModel

def SelectedDisorderedPropagationSetupAt
    (_context : ResolventDecayLocalizationContext
      Description System Kernel LocalizationDescriptor Regime)
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  model.SelectedDisorderedPropagationSetup

/-- Exact selected semantics together with the physical propagation setup. -/
def SelectedResolventDecayLocalizationSetupAt
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  context.SelectedResolventDecaySemanticsAt model ∧
    context.SelectedDisorderedPropagationSetupAt model

def LocalizationDescriptorCalculationAt
    (_context : ResolventDecayLocalizationContext
      Description System Kernel LocalizationDescriptor Regime)
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  model.LocalizationDescriptorCalculation

def KernelDecayResultAt
    (_context : ResolventDecayLocalizationContext
      Description System Kernel LocalizationDescriptor Regime)
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  model.KernelDecayResult

def LocalizationInterpretationAt
    (_context : ResolventDecayLocalizationContext
      Description System Kernel LocalizationDescriptor Regime)
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  model.LocalizationInterpretation

/-- Exact shared route, including the selected semantics certificate. -/
def ResolventDecayLocalizationRouteApplicableAt
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  context.SelectedResolventDecaySemanticsAt model ∧
    context.SelectedDisorderedPropagationSetupAt model ∧
      context.LocalizationDescriptorCalculationAt model ∧
        context.LocalizationInterpretationAt model

/--
Output-led localization: exact selected semantics and direct scoped physical
outputs, without storing either implication-valued route contract.
-/
def EstablishedResolventDecayLocalizationAt
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  context.SelectedResolventDecaySemanticsAt model ∧
    model.NonvacuousResolventDecayLocalizationAt

/-!
The ordinary structural projection retains only the repeated inference from
the selected disordered propagation setup and kernel-decay calculation to a
scoped localization phenomenon. The probabilistic locator expansion and the
stabilized recursive finite-bar calculation remain paper-local.
-/
def toStructuralExplanationContext
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) :
    StructuralExplanationContext
      (ResolventDecayLocalizationModel
        Description System Kernel LocalizationDescriptor Regime)
      (ResolventDecayLocalizationConstraint
        Description System Kernel LocalizationDescriptor Regime)
      (ResolventDecayLocalizationPhenomenon
        Description System Kernel LocalizationDescriptor Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedResolventDecayLocalizationConstraint ∧
        regime = model.regime ∧
          context.ResolventDecayLocalizationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedResolventDecayLocalizationPhenomenon ∧
        regime = model.regime ∧
          candidate.NonvacuousResolventDecayLocalizationAt

def DirectStructuralResolventDecayLocalizationExplanationAt
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedResolventDecayLocalizationPhenomenon model.regime

/-! Source-sensitive projection with an independent typed derivation. -/
def toSourceSensitiveStructuralExplanationContext
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ResolventDecayLocalizationModel
        Description System Kernel LocalizationDescriptor Regime)
      (ResolventDecayLocalizationDerivationConstraint
        Description System Kernel LocalizationDescriptor Regime Derivation)
      (ResolventDecayLocalizationPhenomenon
        Description System Kernel LocalizationDescriptor Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedResolventDecayLocalizationDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.ResolventDecayLocalizationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedResolventDecayLocalizationPhenomenon ∧
        regime = model.regime ∧
          candidate.NonvacuousResolventDecayLocalizationAt

def DirectSourceStructuralResolventDecayLocalizationExplanationAt
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
    model sourceDerivation derivationObtains).StructurallyExplains
      model model.selectedResolventDecayLocalizationPhenomenon model.regime

def localizationTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) :
    ResolventDecayLocalizationTheory
      Theory Description System Kernel LocalizationDescriptor Regime :=
  ⟨theory, model⟩

def localizationWorldAt
    {World : Type uWorld}
    (world : World)
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) :
    ResolventDecayLocalizationWorld
      World Description System Kernel LocalizationDescriptor Regime :=
  ⟨world, model⟩

def SharedClaimHoldsAt
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) :
    ResolventDecayLocalizationClaim -> Prop
  | .selectedResolventDecaySemantics =>
      context.SelectedResolventDecaySemanticsAt model
  | .selectedDisorderedPropagationSetup =>
      context.SelectedDisorderedPropagationSetupAt model
  | .localizationDescriptorCalculation =>
      context.LocalizationDescriptorCalculationAt model
  | .localizationDescriptorFromKernel =>
      model.localizationDescriptorCalculatedFromKernelAt
        model.localizationDescriptor model.kernel model.system model.regime
  | .spatialKernelDecay =>
      model.spatialDecayEstablishedAt
        model.kernel model.localizationDescriptor model.system model.regime
  | .localizationInterpretation =>
      context.LocalizationInterpretationAt model
  | .selectedSpatialLocalization =>
      model.localizationIdentifiedFromDecayAt
        model.system model.localizationDescriptor model.regime
  | .qualifiedLocalizationScope =>
      model.conclusionScopeRetainedAt model.system model.regime
  | .unqualifiedAllStateLocalizationExcluded =>
      ¬model.unqualifiedAllStateLocalizationEstablishedAt
        model.system model.regime
  | .routeApplicable =>
      context.ResolventDecayLocalizationRouteApplicableAt model
  | .establishedResolventDecayLocalization =>
      context.EstablishedResolventDecayLocalizationAt model
  | .nonvacuousResolventDecayLocalization =>
      model.NonvacuousResolventDecayLocalizationAt

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ResolventDecayLocalizationInterpretation
        Theory World Description System Kernel LocalizationDescriptor Regime) :
    TheoryModelContext
      (ResolventDecayLocalizationWorld
        World Description System Kernel LocalizationDescriptor Regime)
      (ResolventDecayLocalizationTheory
        Theory Description System Kernel LocalizationDescriptor Regime)
      (ResolventDecayLocalizationModel
        Description System Kernel LocalizationDescriptor Regime)
      ResolventDecayLocalizationClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedResolventDecayLocalizationSetupAt model ∧
        interpretation.theoryUsesResolventDecayLocalizationModel
          theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedResolventDecayLocalizationSetupAt model ∧
        interpretation.resolventDecayLocalizationModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ := context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesResolventDecayLocalizationModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.resolventDecayLocalizationModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ResolventDecayLocalizationInterpretation
        Theory World Description System Kernel LocalizationDescriptor Regime)
    (theory : Theory) (world : World)
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  let theoryUse := localizationTheoryAt theory model
  let representedWorld := localizationWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedResolventDecayLocalizationAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ResolventDecayLocalizationInterpretation
        Theory World Description System Kernel LocalizationDescriptor Regime)
    (theory : Theory) (world : World)
    (model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime) : Prop :=
  context.EstablishedResolventDecayLocalizationAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculation_and_interpretation_make_localization_route_applicable
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (setup : context.SelectedResolventDecayLocalizationSetupAt model)
    (calculation : context.LocalizationDescriptorCalculationAt model)
    (interpretation : context.LocalizationInterpretationAt model) :
    context.ResolventDecayLocalizationRouteApplicableAt model :=
  ⟨setup.1, setup.2, calculation, interpretation⟩

/-- The shared checked deduction from kernel decay to scoped localization. -/
theorem applicable_route_establishes_resolvent_decay_localization
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (applicable :
      context.ResolventDecayLocalizationRouteApplicableAt model) :
    context.EstablishedResolventDecayLocalizationAt model := by
  rcases applicable with ⟨selected, setup, calculation, interpretation⟩
  rcases calculation setup with ⟨descriptor, decay⟩
  have establishedDecay : context.KernelDecayResultAt model :=
    ⟨setup, calculation, descriptor, decay⟩
  rcases interpretation establishedDecay with
    ⟨localized, scope, notUnqualified⟩
  exact ⟨selected, setup, descriptor, decay, localized, scope, notUnqualified⟩

/-- The established endpoint is definitionally exact and output-led. -/
theorem established_localization_iff_selected_semantics_and_direct_outputs
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime} :
    context.EstablishedResolventDecayLocalizationAt model ↔
      context.SelectedResolventDecaySemanticsAt model ∧
        model.NonvacuousResolventDecayLocalizationAt :=
  Iff.rfl

/-- Direct outputs reconstruct both paper-local implication contracts. -/
theorem established_localization_reconstructs_complete_route
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (established : context.EstablishedResolventDecayLocalizationAt model) :
    context.ResolventDecayLocalizationRouteApplicableAt model := by
  rcases established with
    ⟨selected, setup, descriptor, decay, localized, scope, notUnqualified⟩
  exact
    ⟨selected, setup, fun _setup => ⟨descriptor, decay⟩,
      fun _decayResult => ⟨localized, scope, notUnqualified⟩⟩

/--
After the implication-valued calculation and interpretation are consumed,
established localization exposes the complete direct model-native route.
-/
theorem
    established_localization_exhibits_nonvacuous_resolvent_decay_localization
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (established :
      context.EstablishedResolventDecayLocalizationAt model) :
    model.NonvacuousResolventDecayLocalizationAt :=
  established.2

theorem applicable_route_exhibits_resolvent_decay_localization_phenomenon
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (applicable :
      context.ResolventDecayLocalizationRouteApplicableAt model) :
    model.NonvacuousResolventDecayLocalizationAt :=
  context.established_localization_exhibits_nonvacuous_resolvent_decay_localization
    (context.applicable_route_establishes_resolvent_decay_localization
      applicable)

theorem applicable_route_realizes_structural_resolvent_decay_localization_explanation
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (applicable :
      context.ResolventDecayLocalizationRouteApplicableAt model) :
    context.DirectStructuralResolventDecayLocalizationExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedResolventDecayLocalizationConstraint
        model.selectedResolventDecayLocalizationPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, route⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_resolvent_decay_localization_phenomenon
            route⟩

theorem source_derivation_and_applicable_route_realize_source_structural_resolvent_decay_localization_explanation
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.ResolventDecayLocalizationRouteApplicableAt model) :
    context.DirectSourceStructuralResolventDecayLocalizationExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedResolventDecayLocalizationDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedResolventDecayLocalizationPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _source, route⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_resolvent_decay_localization_phenomenon
            route⟩

theorem source_structural_resolvent_decay_localization_explanation_exposes_derivation
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralResolventDecayLocalizationExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

theorem source_structural_resolvent_decay_localization_explanation_entails_ordinary_explanation
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralResolventDecayLocalizationExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralResolventDecayLocalizationExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_resolvent_decay_localization_explanation
        satisfied.2.2.2.2

theorem established_localization_exposes_selected_semantics
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (established :
      context.EstablishedResolventDecayLocalizationAt model) :
    context.SelectedResolventDecaySemanticsAt model :=
  established.1

theorem established_localization_exposes_complete_route
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (established :
      context.EstablishedResolventDecayLocalizationAt model) :
    context.ResolventDecayLocalizationRouteApplicableAt model :=
  context.established_localization_reconstructs_complete_route established

theorem established_localization_exposes_decay_and_localization
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (established :
      context.EstablishedResolventDecayLocalizationAt model) :
    model.spatialDecayEstablishedAt
          model.kernel model.localizationDescriptor model.system model.regime ∧
      model.localizationIdentifiedFromDecayAt
        model.system model.localizationDescriptor model.regime :=
  ⟨established.2.2.2.1, established.2.2.2.2.1⟩

theorem established_localization_retains_qualified_scope
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (established :
      context.EstablishedResolventDecayLocalizationAt model) :
    model.conclusionScopeRetainedAt model.system model.regime ∧
      ¬model.unqualifiedAllStateLocalizationEstablishedAt
        model.system model.regime :=
  ⟨established.2.2.2.2.2.1, established.2.2.2.2.2.2⟩

theorem established_localization_realizes_every_shared_claim
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (established :
      context.EstablishedResolventDecayLocalizationAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedResolventDecaySemantics => exact established.1
  | selectedDisorderedPropagationSetup => exact established.2.1
  | localizationDescriptorCalculation =>
      exact fun _setup => ⟨established.2.2.1, established.2.2.2.1⟩
  | localizationDescriptorFromKernel => exact established.2.2.1
  | spatialKernelDecay => exact established.2.2.2.1
  | localizationInterpretation =>
      exact fun _decayResult =>
        ⟨established.2.2.2.2.1, established.2.2.2.2.2.1,
          established.2.2.2.2.2.2⟩
  | selectedSpatialLocalization => exact established.2.2.2.2.1
  | qualifiedLocalizationScope => exact established.2.2.2.2.2.1
  | unqualifiedAllStateLocalizationExcluded =>
      exact established.2.2.2.2.2.2
  | routeApplicable =>
      exact context.established_localization_exposes_complete_route established
  | establishedResolventDecayLocalization => exact established
  | nonvacuousResolventDecayLocalization =>
      exact established.2

/--
Ground the exact model and selected disordered-propagation setup without
assuming decay, localization, scope, or the established technical route.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ResolventDecayLocalizationInterpretation
        Theory World Description System Kernel LocalizationDescriptor Regime)
    {theory : Theory} {world : World}
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (setup : context.SelectedResolventDecayLocalizationSetupAt model)
    (theoryUse :
      interpretation.theoryUsesResolventDecayLocalizationModel theory model)
    (worldRepresentation :
      interpretation.resolventDecayLocalizationModelRepresentsWorld
        model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (localizationTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (localizationWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, setup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

/-- Grounding fixes the exact model and its physical propagation setup. -/
theorem theory_model_grounding_exposes_selected_localization_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      ResolventDecayLocalizationInterpretation
        Theory World Description System Kernel LocalizationDescriptor Regime}
    {theory : Theory} {world : World}
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedResolventDecayLocalizationSetupAt model :=
  grounding.1.1.2.1

theorem established_localization_and_grounding_establish_grounded_localization
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ResolventDecayLocalizationInterpretation
        Theory World Description System Kernel LocalizationDescriptor Regime)
    {theory : Theory} {world : World}
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (established :
      context.EstablishedResolventDecayLocalizationAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedResolventDecayLocalizationAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_localization_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ResolventDecayLocalizationInterpretation
        Theory World Description System Kernel LocalizationDescriptor Regime)
    {theory : Theory} {world : World}
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (grounded :
      context.TheoryModelGroundedResolventDecayLocalizationAt
        interpretation theory world model) :
    context.ResolventDecayLocalizationRouteApplicableAt model :=
  context.established_localization_exposes_complete_route grounded.1

theorem grounded_localization_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ResolventDecayLocalizationInterpretation
        Theory World Description System Kernel LocalizationDescriptor Regime)
    {theory : Theory} {world : World}
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (grounded :
      context.TheoryModelGroundedResolventDecayLocalizationAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_localization_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ResolventDecayLocalizationInterpretation
        Theory World Description System Kernel LocalizationDescriptor Regime)
    {theory : Theory} {world : World}
    {model : ResolventDecayLocalizationModel
      Description System Kernel LocalizationDescriptor Regime}
    (grounded :
      context.TheoryModelGroundedResolventDecayLocalizationAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (localizationTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (localizationWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_localization_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def setupOnlyContext :
    ResolventDecayLocalizationContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedKernel := ()
  selectedLocalizationDescriptor := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  disorderedSystemSelectedAt := fun _ _ => True
  propagationKernelSelectedAt := fun _ _ _ => True
  localizationDescriptorCalculatedFromKernelAt :=
    fun _ _ _ _ => False
  spatialDecayEstablishedAt := fun _ _ _ _ => False
  localizationIdentifiedFromDecayAt := fun _ _ _ => False
  conclusionScopeRetainedAt := fun _ _ => True
  unqualifiedAllStateLocalizationEstablishedAt := fun _ _ => False

def setupOnlyModel :=
  setupOnlyContext.selectedModel

theorem selected_setup_does_not_supply_kernel_decay_calculation :
    setupOnlyContext.SelectedDisorderedPropagationSetupAt setupOnlyModel ∧
      ¬setupOnlyContext.LocalizationDescriptorCalculationAt
        setupOnlyModel := by
  simp [setupOnlyContext, setupOnlyModel,
    SelectedDisorderedPropagationSetupAt,
    LocalizationDescriptorCalculationAt,
    ResolventDecayLocalizationModel.SelectedDisorderedPropagationSetup,
    ResolventDecayLocalizationModel.LocalizationDescriptorCalculation,
    selectedModel, modelAt]

def decayWithoutLocalizationContext :
    ResolventDecayLocalizationContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedKernel := ()
  selectedLocalizationDescriptor := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  disorderedSystemSelectedAt := fun _ _ => True
  propagationKernelSelectedAt := fun _ _ _ => True
  localizationDescriptorCalculatedFromKernelAt := fun _ _ _ _ => True
  spatialDecayEstablishedAt := fun _ _ _ _ => True
  localizationIdentifiedFromDecayAt := fun _ _ _ => False
  conclusionScopeRetainedAt := fun _ _ => True
  unqualifiedAllStateLocalizationEstablishedAt := fun _ _ => False

def decayWithoutLocalizationModel :=
  decayWithoutLocalizationContext.selectedModel

theorem kernel_decay_does_not_supply_localization_interpretation :
    decayWithoutLocalizationContext.KernelDecayResultAt
        decayWithoutLocalizationModel ∧
      ¬decayWithoutLocalizationContext.LocalizationInterpretationAt
        decayWithoutLocalizationModel := by
  simp [decayWithoutLocalizationContext, decayWithoutLocalizationModel,
    KernelDecayResultAt, LocalizationInterpretationAt,
    ResolventDecayLocalizationModel.KernelDecayResult,
    ResolventDecayLocalizationModel.LocalizationDescriptorCalculation,
    ResolventDecayLocalizationModel.SelectedDisorderedPropagationSetup,
    ResolventDecayLocalizationModel.LocalizationInterpretation,
    selectedModel, modelAt]

def completedContext :
    ResolventDecayLocalizationContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedKernel := ()
  selectedLocalizationDescriptor := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  disorderedSystemSelectedAt := fun _ _ => True
  propagationKernelSelectedAt := fun _ _ _ => True
  localizationDescriptorCalculatedFromKernelAt := fun _ _ _ _ => True
  spatialDecayEstablishedAt := fun _ _ _ _ => True
  localizationIdentifiedFromDecayAt := fun _ _ _ => True
  conclusionScopeRetainedAt := fun _ _ => True
  unqualifiedAllStateLocalizationEstablishedAt :=
    fun _ _ => (1 : Nat) = 2

def completedModel :=
  completedContext.selectedModel

def completedLocalization :
    completedContext.EstablishedResolventDecayLocalizationAt completedModel :=
  completedContext.applicable_route_establishes_resolvent_decay_localization
    ⟨rfl, by simp [completedContext, completedModel,
      SelectedDisorderedPropagationSetupAt,
      ResolventDecayLocalizationModel.SelectedDisorderedPropagationSetup,
      selectedModel, modelAt],
      by simp [completedContext, completedModel,
        LocalizationDescriptorCalculationAt,
        ResolventDecayLocalizationModel.LocalizationDescriptorCalculation,
        ResolventDecayLocalizationModel.SelectedDisorderedPropagationSetup,
        selectedModel, modelAt],
      by simp [completedContext, completedModel,
        LocalizationInterpretationAt,
        ResolventDecayLocalizationModel.LocalizationInterpretation,
        ResolventDecayLocalizationModel.KernelDecayResult,
        ResolventDecayLocalizationModel.LocalizationDescriptorCalculation,
        ResolventDecayLocalizationModel.SelectedDisorderedPropagationSetup,
        selectedModel, modelAt]⟩

theorem
    completed_localization_exhibits_nonvacuous_resolvent_decay_localization :
    completedModel.NonvacuousResolventDecayLocalizationAt :=
  completedContext
    |>.established_localization_exhibits_nonvacuous_resolvent_decay_localization
      completedLocalization

theorem completed_localization_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedContext.EstablishedResolventDecayLocalizationAt completedModel ∧
      completedContext.DirectStructuralResolventDecayLocalizationExplanationAt
        completedModel ∧
      ¬(completedContext
        |>.DirectSourceStructuralResolventDecayLocalizationExplanationAt
          completedModel false
            (fun derivation : Bool => derivation = true)) := by
  have route :=
    completedContext.established_localization_reconstructs_complete_route
      completedLocalization
  refine
    ⟨completedLocalization,
      completedContext
        |>.applicable_route_realizes_structural_resolvent_decay_localization_explanation
          route,
      ?_⟩
  intro sourceExplanation
  have sourceRealized :=
    completedContext
      |>.source_structural_resolvent_decay_localization_explanation_exposes_derivation
        sourceExplanation
  exact Bool.noConfusion sourceRealized

theorem selected_localization_does_not_establish_unqualified_all_state_localization :
    completedContext.EstablishedResolventDecayLocalizationAt completedModel ∧
      ¬completedModel.unqualifiedAllStateLocalizationEstablishedAt () () := by
  exact ⟨completedLocalization, completedLocalization.2.2.2.2.2.2⟩

def allClaimsDeclaredTrue :
    ResolventDecayLocalizationInterpretation
      Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesResolventDecayLocalizationModel := fun _ _ => True
  resolventDecayLocalizationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def absentSetupContext :
    ResolventDecayLocalizationContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedKernel := ()
  selectedLocalizationDescriptor := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  disorderedSystemSelectedAt := fun _ _ => False
  propagationKernelSelectedAt := fun _ _ _ => False
  localizationDescriptorCalculatedFromKernelAt := fun _ _ _ _ => False
  spatialDecayEstablishedAt := fun _ _ _ _ => False
  localizationIdentifiedFromDecayAt := fun _ _ _ => False
  conclusionScopeRetainedAt := fun _ _ => False
  unqualifiedAllStateLocalizationEstablishedAt := fun _ _ => False

def absentSetupModel :=
  absentSetupContext.selectedModel

/--
The implication-valued kernel calculation and localization interpretation can
both hold when setup is false, but the direct model-native result cannot.
-/
theorem
    implication_valued_localization_contracts_without_setup_are_not_directly_nonvacuous :
    absentSetupModel.LocalizationDescriptorCalculation /\
      absentSetupModel.LocalizationInterpretation /\
        ¬absentSetupModel.NonvacuousResolventDecayLocalizationAt := by
  constructor
  · intro setup
    exact False.elim setup.1
  constructor
  · intro decay
    exact False.elim decay.1.1
  · intro direct
    exact direct.1.1

def groundingWithoutRouteContext :
    ResolventDecayLocalizationContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedKernel := ()
  selectedLocalizationDescriptor := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  disorderedSystemSelectedAt := fun _ _ => True
  propagationKernelSelectedAt := fun _ _ _ => True
  localizationDescriptorCalculatedFromKernelAt := fun _ _ _ _ => False
  spatialDecayEstablishedAt := fun _ _ _ _ => False
  localizationIdentifiedFromDecayAt := fun _ _ _ => False
  conclusionScopeRetainedAt := fun _ _ => False
  unqualifiedAllStateLocalizationEstablishedAt := fun _ _ => False

def groundingWithoutRouteModel :=
  groundingWithoutRouteContext.selectedModel

def groundingWithoutLocalizationRoute :
    groundingWithoutRouteContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () groundingWithoutRouteModel :=
  groundingWithoutRouteContext.theory_model_inputs_establish_grounding
    allClaimsDeclaredTrue
      (by
        simp [SelectedResolventDecayLocalizationSetupAt,
          SelectedResolventDecaySemanticsAt,
          SelectedDisorderedPropagationSetupAt,
          ResolventDecayLocalizationModel.SelectedDisorderedPropagationSetup,
          groundingWithoutRouteContext, groundingWithoutRouteModel,
          selectedModel, modelAt])
      trivial trivial
      (fun _ _ => trivial) (fun _ _ => trivial)

theorem absent_selected_setup_cannot_supply_theory_model_grounding :
    ¬absentSetupContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () absentSetupModel := by
  intro grounding
  have setup :=
    absentSetupContext.theory_model_grounding_exposes_selected_localization_setup
      grounding
  simpa [SelectedResolventDecayLocalizationSetupAt,
    SelectedDisorderedPropagationSetupAt,
    ResolventDecayLocalizationModel.SelectedDisorderedPropagationSetup,
    absentSetupContext, absentSetupModel, selectedModel, modelAt] using setup.2.1

def outputsWithoutSelectedSetupContext :
    ResolventDecayLocalizationContext Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedKernel := false
  selectedLocalizationDescriptor := false
  selectedRegime := false
  validity := { validAt := fun _ _ => True }
  disorderedSystemSelectedAt := fun _ _ => True
  propagationKernelSelectedAt := fun _ _ _ => True
  localizationDescriptorCalculatedFromKernelAt := fun _ _ _ _ => True
  spatialDecayEstablishedAt := fun _ _ _ _ => True
  localizationIdentifiedFromDecayAt := fun _ _ _ => True
  conclusionScopeRetainedAt := fun _ _ => True
  unqualifiedAllStateLocalizationEstablishedAt := fun _ _ => False

def outputsWithoutSelectedSetupModel :=
  { outputsWithoutSelectedSetupContext.selectedModel with description := true }

def allBoolClaimsDeclaredTrue :
    ResolventDecayLocalizationInterpretation
      Unit Unit Bool Bool Bool Bool Bool where
  theoryUsesResolventDecayLocalizationModel := fun _ _ => True
  resolventDecayLocalizationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

/--
All direct localization outputs may hold at a model with the wrong selected
description. Those outputs neither repair exact selection nor license
theory/model/world grounding.
-/
theorem localization_outputs_without_selected_setup_cannot_ground :
    outputsWithoutSelectedSetupModel.NonvacuousResolventDecayLocalizationAt ∧
      ¬outputsWithoutSelectedSetupContext.SelectedResolventDecayLocalizationSetupAt
        outputsWithoutSelectedSetupModel ∧
      ¬outputsWithoutSelectedSetupContext.TheoryModelGroundingAt
        allBoolClaimsDeclaredTrue () () outputsWithoutSelectedSetupModel := by
  have direct :
      outputsWithoutSelectedSetupModel.NonvacuousResolventDecayLocalizationAt := by
    simp [ResolventDecayLocalizationModel.NonvacuousResolventDecayLocalizationAt,
      ResolventDecayLocalizationModel.SelectedDisorderedPropagationSetup,
      outputsWithoutSelectedSetupContext, outputsWithoutSelectedSetupModel,
      selectedModel, modelAt]
  have notSetup :
      ¬outputsWithoutSelectedSetupContext.SelectedResolventDecayLocalizationSetupAt
        outputsWithoutSelectedSetupModel := by
    intro setup
    have selected := setup.1
    unfold SelectedResolventDecaySemanticsAt at selected
    have changed := congrArg (fun model => model.description) selected
    simp [outputsWithoutSelectedSetupContext,
      outputsWithoutSelectedSetupModel, selectedModel, modelAt] at changed
  refine ⟨direct, notSetup, ?_⟩
  intro grounding
  exact notSetup
    (outputsWithoutSelectedSetupContext
      |>.theory_model_grounding_exposes_selected_localization_setup grounding)

theorem theory_model_grounding_does_not_supply_localization_route :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
      ¬groundingWithoutRouteContext.ResolventDecayLocalizationRouteApplicableAt
        groundingWithoutRouteModel := by
  refine ⟨groundingWithoutLocalizationRoute, ?_⟩
  intro route
  exact (route.2.2.1 route.2.1).1

theorem theory_and_world_claims_do_not_reconstruct_kernel_decay :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
      ¬groundingWithoutRouteContext.KernelDecayResultAt
        groundingWithoutRouteModel := by
  refine ⟨groundingWithoutLocalizationRoute, ?_⟩
  simp [groundingWithoutRouteContext, groundingWithoutRouteModel,
    KernelDecayResultAt,
    ResolventDecayLocalizationModel.KernelDecayResult,
    ResolventDecayLocalizationModel.SelectedDisorderedPropagationSetup,
    selectedModel, modelAt]

def rejectingInterpretation :
    ResolventDecayLocalizationInterpretation
      Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesResolventDecayLocalizationModel := fun _ _ => False
  resolventDecayLocalizationModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_localization_does_not_supply_theory_model_grounding :
    completedContext.EstablishedResolventDecayLocalizationAt completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  refine ⟨completedLocalization, ?_⟩
  intro grounding
  exact grounding.1.1.2.2

inductive PhysicalLocalizationDescription where
  | andersonLocatorExpansion
  | stabilizedTransferRecursion
deriving DecidableEq, Repr

inductive PhysicalLocalizationSystem where
  | randomTightBindingLattice
  | quasiOneDimensionalBar
deriving DecidableEq, Repr

inductive PhysicalPropagationKernel where
  | disorderAveragedResolvent
  | recursiveFiniteBarResolvent
deriving DecidableEq, Repr

inductive PhysicalLocalizationDescriptor where
  | probabilisticLocatorDecay
  | finiteWidthLocalizationLength
deriving DecidableEq, Repr

inductive PhysicalLocalizationRegime where
  | strongDisorderFiniteEnergy
  | finiteWidthNumericalBar
deriving DecidableEq, Repr

def physicalAndersonLocalizationContext :
    ResolventDecayLocalizationContext
      PhysicalLocalizationDescription PhysicalLocalizationSystem
        PhysicalPropagationKernel PhysicalLocalizationDescriptor
          PhysicalLocalizationRegime where
  selectedDescription := .andersonLocatorExpansion
  selectedSystem := .randomTightBindingLattice
  selectedKernel := .disorderAveragedResolvent
  selectedLocalizationDescriptor := .probabilisticLocatorDecay
  selectedRegime := .strongDisorderFiniteEnergy
  validity :=
    { validAt := fun description regime =>
        match description, regime with
        | .andersonLocatorExpansion, .strongDisorderFiniteEnergy => True
        | .stabilizedTransferRecursion, .finiteWidthNumericalBar => True
        | _, _ => False }
  disorderedSystemSelectedAt := fun system regime =>
    match system, regime with
    | .randomTightBindingLattice, .strongDisorderFiniteEnergy => True
    | .quasiOneDimensionalBar, .finiteWidthNumericalBar => True
    | _, _ => False
  propagationKernelSelectedAt := fun kernel system regime =>
    match kernel, system, regime with
    | .disorderAveragedResolvent, .randomTightBindingLattice,
        .strongDisorderFiniteEnergy => True
    | .recursiveFiniteBarResolvent, .quasiOneDimensionalBar,
        .finiteWidthNumericalBar => True
    | _, _, _ => False
  localizationDescriptorCalculatedFromKernelAt :=
    fun descriptor kernel system regime =>
      match descriptor, kernel, system, regime with
      | .probabilisticLocatorDecay, .disorderAveragedResolvent,
          .randomTightBindingLattice, .strongDisorderFiniteEnergy => True
      | .finiteWidthLocalizationLength, .recursiveFiniteBarResolvent,
          .quasiOneDimensionalBar, .finiteWidthNumericalBar => True
      | _, _, _, _ => False
  spatialDecayEstablishedAt := fun kernel descriptor system regime =>
    match kernel, descriptor, system, regime with
    | .disorderAveragedResolvent, .probabilisticLocatorDecay,
        .randomTightBindingLattice, .strongDisorderFiniteEnergy => True
    | .recursiveFiniteBarResolvent, .finiteWidthLocalizationLength,
        .quasiOneDimensionalBar, .finiteWidthNumericalBar => True
    | _, _, _, _ => False
  localizationIdentifiedFromDecayAt := fun system descriptor regime =>
    match system, descriptor, regime with
    | .randomTightBindingLattice, .probabilisticLocatorDecay,
        .strongDisorderFiniteEnergy => True
    | .quasiOneDimensionalBar, .finiteWidthLocalizationLength,
        .finiteWidthNumericalBar => True
    | _, _, _ => False
  conclusionScopeRetainedAt := fun system regime =>
    match system, regime with
    | .randomTightBindingLattice, .strongDisorderFiniteEnergy => True
    | .quasiOneDimensionalBar, .finiteWidthNumericalBar => True
    | _, _ => False
  unqualifiedAllStateLocalizationEstablishedAt := fun _ _ => False

def physicalAndersonLocalizationModel :
    ResolventDecayLocalizationModel
      PhysicalLocalizationDescription PhysicalLocalizationSystem
        PhysicalPropagationKernel PhysicalLocalizationDescriptor
          PhysicalLocalizationRegime :=
  physicalAndersonLocalizationContext.selectedModel

def physicalDescriptorWithoutSpatialDecayContext :
    ResolventDecayLocalizationContext
      PhysicalLocalizationDescription PhysicalLocalizationSystem
        PhysicalPropagationKernel PhysicalLocalizationDescriptor
          PhysicalLocalizationRegime :=
  { physicalAndersonLocalizationContext with
    spatialDecayEstablishedAt := fun kernel descriptor system regime =>
      match kernel, descriptor, system, regime with
      | .recursiveFiniteBarResolvent, .finiteWidthLocalizationLength,
          .quasiOneDimensionalBar, .finiteWidthNumericalBar => True
      | _, _, _, _ => False }

def physicalDescriptorWithoutSpatialDecayModel :
    ResolventDecayLocalizationModel
      PhysicalLocalizationDescription PhysicalLocalizationSystem
        PhysicalPropagationKernel PhysicalLocalizationDescriptor
          PhysicalLocalizationRegime :=
  physicalDescriptorWithoutSpatialDecayContext.selectedModel

def physicalDecayWithoutLocalizationInterpretationContext :
    ResolventDecayLocalizationContext
      PhysicalLocalizationDescription PhysicalLocalizationSystem
        PhysicalPropagationKernel PhysicalLocalizationDescriptor
          PhysicalLocalizationRegime :=
  { physicalAndersonLocalizationContext with
    localizationIdentifiedFromDecayAt := fun system descriptor regime =>
      match system, descriptor, regime with
      | .quasiOneDimensionalBar, .finiteWidthLocalizationLength,
          .finiteWidthNumericalBar => True
      | _, _, _ => False }

def physicalDecayWithoutLocalizationInterpretationModel :
    ResolventDecayLocalizationModel
      PhysicalLocalizationDescription PhysicalLocalizationSystem
        PhysicalPropagationKernel PhysicalLocalizationDescriptor
          PhysicalLocalizationRegime :=
  physicalDecayWithoutLocalizationInterpretationContext.selectedModel

def physicalUnqualifiedLocalizationClaimContext :
    ResolventDecayLocalizationContext
      PhysicalLocalizationDescription PhysicalLocalizationSystem
        PhysicalPropagationKernel PhysicalLocalizationDescriptor
          PhysicalLocalizationRegime :=
  { physicalAndersonLocalizationContext with
    unqualifiedAllStateLocalizationEstablishedAt := fun system regime =>
      match system, regime with
      | .randomTightBindingLattice, .strongDisorderFiniteEnergy => True
      | _, _ => False }

def physicalUnqualifiedLocalizationClaimModel :
    ResolventDecayLocalizationModel
      PhysicalLocalizationDescription PhysicalLocalizationSystem
        PhysicalPropagationKernel PhysicalLocalizationDescriptor
          PhysicalLocalizationRegime :=
  physicalUnqualifiedLocalizationClaimContext.selectedModel

def finiteBarLocalizationControlContext :
    ResolventDecayLocalizationContext
      PhysicalLocalizationDescription PhysicalLocalizationSystem
        PhysicalPropagationKernel PhysicalLocalizationDescriptor
          PhysicalLocalizationRegime :=
  { physicalAndersonLocalizationContext with
    selectedDescription := .stabilizedTransferRecursion
    selectedSystem := .quasiOneDimensionalBar
    selectedKernel := .recursiveFiniteBarResolvent
    selectedLocalizationDescriptor := .finiteWidthLocalizationLength
    selectedRegime := .finiteWidthNumericalBar }

def finiteBarLocalizationControlModel :
    ResolventDecayLocalizationModel
      PhysicalLocalizationDescription PhysicalLocalizationSystem
        PhysicalPropagationKernel PhysicalLocalizationDescriptor
          PhysicalLocalizationRegime :=
  finiteBarLocalizationControlContext.selectedModel

theorem resolvent_localization_distinguishes_disorder_kernels_descriptors_scopes_and_controls :
    physicalAndersonLocalizationModel.system ≠
        finiteBarLocalizationControlModel.system ∧
      physicalAndersonLocalizationModel.kernel ≠
          finiteBarLocalizationControlModel.kernel ∧
        physicalAndersonLocalizationModel.localizationDescriptor ≠
            finiteBarLocalizationControlModel.localizationDescriptor ∧
          physicalDescriptorWithoutSpatialDecayModel.localizationDescriptorCalculatedFromKernelAt
              .probabilisticLocatorDecay .disorderAveragedResolvent
                .randomTightBindingLattice .strongDisorderFiniteEnergy ∧
            ¬physicalDescriptorWithoutSpatialDecayModel.spatialDecayEstablishedAt
                .disorderAveragedResolvent .probabilisticLocatorDecay
                  .randomTightBindingLattice .strongDisorderFiniteEnergy ∧
              physicalDecayWithoutLocalizationInterpretationModel.spatialDecayEstablishedAt
                  .disorderAveragedResolvent .probabilisticLocatorDecay
                    .randomTightBindingLattice .strongDisorderFiniteEnergy ∧
                ¬physicalDecayWithoutLocalizationInterpretationModel.localizationIdentifiedFromDecayAt
                    .randomTightBindingLattice .probabilisticLocatorDecay
                      .strongDisorderFiniteEnergy ∧
                  physicalUnqualifiedLocalizationClaimModel.unqualifiedAllStateLocalizationEstablishedAt
                      .randomTightBindingLattice
                        .strongDisorderFiniteEnergy ∧
                    ¬physicalUnqualifiedLocalizationClaimModel.NonvacuousResolventDecayLocalizationAt ∧
                      physicalAndersonLocalizationContext.EstablishedResolventDecayLocalizationAt
                          physicalAndersonLocalizationModel ∧
                        finiteBarLocalizationControlContext.EstablishedResolventDecayLocalizationAt
                            finiteBarLocalizationControlModel := by
  simp [physicalAndersonLocalizationModel,
    finiteBarLocalizationControlModel,
    physicalDescriptorWithoutSpatialDecayModel,
    physicalDecayWithoutLocalizationInterpretationModel,
    physicalUnqualifiedLocalizationClaimModel,
    physicalAndersonLocalizationContext,
    finiteBarLocalizationControlContext,
    physicalDescriptorWithoutSpatialDecayContext,
    physicalDecayWithoutLocalizationInterpretationContext,
    physicalUnqualifiedLocalizationClaimContext,
    EstablishedResolventDecayLocalizationAt,
    SelectedResolventDecaySemanticsAt,
    ResolventDecayLocalizationModel.NonvacuousResolventDecayLocalizationAt,
    ResolventDecayLocalizationModel.SelectedDisorderedPropagationSetup,
    selectedModel, modelAt]

namespace ModelSensitivity

def sensitivityContext :
    ResolventDecayLocalizationContext Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedKernel := false
  selectedLocalizationDescriptor := false
  selectedRegime := false
  validity := { validAt := fun _ _ => True }
  disorderedSystemSelectedAt := fun _ _ => True
  propagationKernelSelectedAt := fun _ _ _ => True
  localizationDescriptorCalculatedFromKernelAt :=
    fun descriptor kernel _ _ => descriptor = false ∧ kernel = false
  spatialDecayEstablishedAt :=
    fun kernel descriptor _ _ => kernel = false ∧ descriptor = false
  localizationIdentifiedFromDecayAt :=
    fun _ descriptor _ => descriptor = false
  conclusionScopeRetainedAt := fun _ _ => True
  unqualifiedAllStateLocalizationEstablishedAt := fun _ _ => True

def sensitivityModel :=
  sensitivityContext.selectedModel

def changedDescriptionModel := { sensitivityModel with description := true }
def changedSystemModel := { sensitivityModel with system := true }
def changedKernelModel := { sensitivityModel with kernel := true }
def changedDescriptorModel :=
  { sensitivityModel with localizationDescriptor := true }
def changedRegimeModel := { sensitivityModel with regime := true }

theorem selected_kernel_and_descriptor_are_semantically_active :
    sensitivityModel.localizationDescriptorCalculatedFromKernelAt
        sensitivityModel.localizationDescriptor sensitivityModel.kernel
          sensitivityModel.system sensitivityModel.regime ∧
      sensitivityModel.spatialDecayEstablishedAt
          sensitivityModel.kernel sensitivityModel.localizationDescriptor
            sensitivityModel.system sensitivityModel.regime ∧
        sensitivityModel.localizationIdentifiedFromDecayAt
            sensitivityModel.system sensitivityModel.localizationDescriptor
              sensitivityModel.regime ∧
          ¬(changedKernelModel.localizationDescriptorCalculatedFromKernelAt
              changedKernelModel.localizationDescriptor
                changedKernelModel.kernel changedKernelModel.system
                  changedKernelModel.regime) ∧
            ¬(changedKernelModel.spatialDecayEstablishedAt
                changedKernelModel.kernel
                  changedKernelModel.localizationDescriptor
                    changedKernelModel.system changedKernelModel.regime) ∧
              ¬(changedDescriptorModel
                  |>.localizationDescriptorCalculatedFromKernelAt
                    changedDescriptorModel.localizationDescriptor
                      changedDescriptorModel.kernel changedDescriptorModel.system
                        changedDescriptorModel.regime) ∧
                ¬(changedDescriptorModel.spatialDecayEstablishedAt
                    changedDescriptorModel.kernel
                      changedDescriptorModel.localizationDescriptor
                        changedDescriptorModel.system changedDescriptorModel.regime) ∧
                  ¬(changedDescriptorModel.localizationIdentifiedFromDecayAt
                      changedDescriptorModel.system
                        changedDescriptorModel.localizationDescriptor
                          changedDescriptorModel.regime) := by
  simp [sensitivityModel, sensitivityContext, selectedModel, modelAt,
    changedKernelModel, changedDescriptorModel]

theorem all_five_selected_indices_are_observable :
    sensitivityContext.SelectedResolventDecaySemanticsAt sensitivityModel ∧
      (¬sensitivityContext.SelectedResolventDecaySemanticsAt
        changedDescriptionModel) ∧
      (¬sensitivityContext.SelectedResolventDecaySemanticsAt
        changedSystemModel) ∧
      (¬sensitivityContext.SelectedResolventDecaySemanticsAt
        changedKernelModel) ∧
      (¬sensitivityContext.SelectedResolventDecaySemanticsAt
        changedDescriptorModel) ∧
      ¬sensitivityContext.SelectedResolventDecaySemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    unfold SelectedResolventDecaySemanticsAt at selected
    have changed := congrArg (fun model => model.description) selected
    simp [changedDescriptionModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedResolventDecaySemanticsAt at selected
    have changed := congrArg (fun model => model.system) selected
    simp [changedSystemModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedResolventDecaySemanticsAt at selected
    have changed := congrArg (fun model => model.kernel) selected
    simp [changedKernelModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedResolventDecaySemanticsAt at selected
    have changed :=
      congrArg (fun model => model.localizationDescriptor) selected
    simp [changedDescriptorModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedResolventDecaySemanticsAt at selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed

def changedValidityModel :=
  { sensitivityModel with validAt := fun _ _ => False }
def changedDisorderedSystemRelationModel :=
  { sensitivityModel with disorderedSystemSelectedAt := fun _ _ => False }
def changedKernelSelectionRelationModel :=
  { sensitivityModel with propagationKernelSelectedAt := fun _ _ _ => False }
def changedDescriptorCalculationRelationModel :=
  { sensitivityModel with
      localizationDescriptorCalculatedFromKernelAt :=
        fun _ _ _ _ => False }
def changedSpatialDecayRelationModel :=
  { sensitivityModel with spatialDecayEstablishedAt :=
      fun _ _ _ _ => False }
def changedLocalizationRelationModel :=
  { sensitivityModel with localizationIdentifiedFromDecayAt :=
      fun _ _ _ => False }
def changedScopeRelationModel :=
  { sensitivityModel with conclusionScopeRetainedAt :=
      fun _ _ => False }
def changedUnqualifiedRelationModel :=
  { sensitivityModel with
      unqualifiedAllStateLocalizationEstablishedAt := fun _ _ => False }

/--
A route-shaped finite model for direct activity checks. Positive relations
hold only at the selected data, while the unqualified all-state predicate is
false at the selected system and regime as required by the scoped conclusion.
-/
def directSensitivityModel :=
  { sensitivityModel with
      validAt := fun description regime =>
        description = false /\ regime = false
      disorderedSystemSelectedAt := fun system regime =>
        system = false /\ regime = false
      propagationKernelSelectedAt := fun kernel system regime =>
        kernel = false /\ system = false /\ regime = false
      localizationDescriptorCalculatedFromKernelAt :=
        fun descriptor kernel system regime =>
          descriptor = false /\ kernel = false /\ system = false /\
            regime = false
      spatialDecayEstablishedAt := fun kernel descriptor system regime =>
        kernel = false /\ descriptor = false /\ system = false /\
          regime = false
      localizationIdentifiedFromDecayAt :=
        fun system descriptor regime =>
          system = false /\ descriptor = false /\ regime = false
      conclusionScopeRetainedAt := fun system regime =>
        system = false /\ regime = false
      unqualifiedAllStateLocalizationEstablishedAt := fun _ _ => False }

def directChangedDescriptionModel :=
  { directSensitivityModel with description := true }
def directChangedSystemModel :=
  { directSensitivityModel with system := true }
def directChangedKernelModel :=
  { directSensitivityModel with kernel := true }
def directChangedDescriptorModel :=
  { directSensitivityModel with localizationDescriptor := true }
def directChangedRegimeModel :=
  { directSensitivityModel with regime := true }

def directChangedValidityModel :=
  { directSensitivityModel with validAt := fun _ _ => False }
def directChangedDisorderedSystemRelationModel :=
  { directSensitivityModel with
      disorderedSystemSelectedAt := fun _ _ => False }
def directChangedKernelSelectionRelationModel :=
  { directSensitivityModel with
      propagationKernelSelectedAt := fun _ _ _ => False }
def directChangedDescriptorCalculationRelationModel :=
  { directSensitivityModel with
      localizationDescriptorCalculatedFromKernelAt :=
        fun _ _ _ _ => False }
def directChangedSpatialDecayRelationModel :=
  { directSensitivityModel with spatialDecayEstablishedAt :=
      fun _ _ _ _ => False }
def directChangedLocalizationRelationModel :=
  { directSensitivityModel with localizationIdentifiedFromDecayAt :=
      fun _ _ _ => False }
def directChangedScopeRelationModel :=
  { directSensitivityModel with conclusionScopeRetainedAt :=
      fun _ _ => False }
def directChangedUnqualifiedRelationModel :=
  { directSensitivityModel with
      unqualifiedAllStateLocalizationEstablishedAt := fun _ _ => True }

private theorem changed_relation_breaks_selected_semantics
    (changed : ResolventDecayLocalizationModel Bool Bool Bool Bool Bool)
    (observe :
      ResolventDecayLocalizationModel Bool Bool Bool Bool Bool -> Prop)
    (changedFalse : ¬observe changed)
    (selectedTrue : observe sensitivityContext.selectedModel) :
    ¬sensitivityContext.SelectedResolventDecaySemanticsAt changed := by
  intro selected
  unfold SelectedResolventDecaySemanticsAt at selected
  apply changedFalse
  rw [selected]
  exact selectedTrue

theorem all_eight_relation_families_are_observable :
    ¬sensitivityContext.SelectedResolventDecaySemanticsAt
        changedValidityModel ∧
      ¬sensitivityContext.SelectedResolventDecaySemanticsAt
          changedDisorderedSystemRelationModel ∧
        ¬sensitivityContext.SelectedResolventDecaySemanticsAt
            changedKernelSelectionRelationModel ∧
          ¬sensitivityContext.SelectedResolventDecaySemanticsAt
              changedDescriptorCalculationRelationModel ∧
            ¬sensitivityContext.SelectedResolventDecaySemanticsAt
                changedSpatialDecayRelationModel ∧
              ¬sensitivityContext.SelectedResolventDecaySemanticsAt
                  changedLocalizationRelationModel ∧
                ¬sensitivityContext.SelectedResolventDecaySemanticsAt
                    changedScopeRelationModel ∧
                  ¬sensitivityContext.SelectedResolventDecaySemanticsAt
                    changedUnqualifiedRelationModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply changed_relation_breaks_selected_semantics
      changedValidityModel (fun model => model.validAt false false)
    · simp [changedValidityModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedDisorderedSystemRelationModel
        (fun model => model.disorderedSystemSelectedAt false false)
    · simp [changedDisorderedSystemRelationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedKernelSelectionRelationModel
        (fun model => model.propagationKernelSelectedAt false false false)
    · simp [changedKernelSelectionRelationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedDescriptorCalculationRelationModel
        (fun model =>
          model.localizationDescriptorCalculatedFromKernelAt
            false false false false)
    · simp [changedDescriptorCalculationRelationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedSpatialDecayRelationModel
        (fun model =>
          model.spatialDecayEstablishedAt false false false false)
    · simp [changedSpatialDecayRelationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedLocalizationRelationModel
        (fun model =>
          model.localizationIdentifiedFromDecayAt false false false)
    · simp [changedLocalizationRelationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedScopeRelationModel
        (fun model => model.conclusionScopeRetainedAt false false)
    · simp [changedScopeRelationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedUnqualifiedRelationModel
        (fun model =>
          model.unqualifiedAllStateLocalizationEstablishedAt false false)
    · simp [changedUnqualifiedRelationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]

theorem all_thirteen_model_components_are_observable :
    (sensitivityContext.SelectedResolventDecaySemanticsAt sensitivityModel ∧
      (¬sensitivityContext.SelectedResolventDecaySemanticsAt
        changedDescriptionModel) ∧
      (¬sensitivityContext.SelectedResolventDecaySemanticsAt
        changedSystemModel) ∧
      (¬sensitivityContext.SelectedResolventDecaySemanticsAt
        changedKernelModel) ∧
      (¬sensitivityContext.SelectedResolventDecaySemanticsAt
        changedDescriptorModel) ∧
      ¬sensitivityContext.SelectedResolventDecaySemanticsAt
        changedRegimeModel) ∧
      (¬sensitivityContext.SelectedResolventDecaySemanticsAt
          changedValidityModel ∧
        ¬sensitivityContext.SelectedResolventDecaySemanticsAt
            changedDisorderedSystemRelationModel ∧
          ¬sensitivityContext.SelectedResolventDecaySemanticsAt
              changedKernelSelectionRelationModel ∧
            ¬sensitivityContext.SelectedResolventDecaySemanticsAt
                changedDescriptorCalculationRelationModel ∧
              ¬sensitivityContext.SelectedResolventDecaySemanticsAt
                  changedSpatialDecayRelationModel ∧
                ¬sensitivityContext.SelectedResolventDecaySemanticsAt
                    changedLocalizationRelationModel ∧
                  ¬sensitivityContext.SelectedResolventDecaySemanticsAt
                      changedScopeRelationModel ∧
                    ¬sensitivityContext.SelectedResolventDecaySemanticsAt
                      changedUnqualifiedRelationModel) :=
  ⟨all_five_selected_indices_are_observable,
    all_eight_relation_families_are_observable⟩

theorem
    direct_sensitivity_model_exhibits_nonvacuous_resolvent_decay_localization :
    directSensitivityModel.NonvacuousResolventDecayLocalizationAt := by
  simp [ResolventDecayLocalizationModel.NonvacuousResolventDecayLocalizationAt,
    ResolventDecayLocalizationModel.SelectedDisorderedPropagationSetup,
    directSensitivityModel, sensitivityModel, sensitivityContext,
    selectedModel, modelAt]

theorem
    all_five_selected_indices_directly_change_nonvacuous_resolvent_decay_localization :
    directSensitivityModel.NonvacuousResolventDecayLocalizationAt /\
      ¬directChangedDescriptionModel.NonvacuousResolventDecayLocalizationAt /\
        ¬directChangedSystemModel.NonvacuousResolventDecayLocalizationAt /\
          ¬directChangedKernelModel.NonvacuousResolventDecayLocalizationAt /\
            ¬directChangedDescriptorModel.NonvacuousResolventDecayLocalizationAt /\
              ¬directChangedRegimeModel.NonvacuousResolventDecayLocalizationAt := by
  refine
    ⟨direct_sensitivity_model_exhibits_nonvacuous_resolvent_decay_localization,
      ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ResolventDecayLocalizationModel.NonvacuousResolventDecayLocalizationAt,
      ResolventDecayLocalizationModel.SelectedDisorderedPropagationSetup,
      directChangedDescriptionModel, directChangedSystemModel,
      directChangedKernelModel, directChangedDescriptorModel,
      directChangedRegimeModel, directSensitivityModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt]

theorem
    all_eight_relation_families_directly_change_nonvacuous_resolvent_decay_localization :
    directSensitivityModel.NonvacuousResolventDecayLocalizationAt /\
      ¬directChangedValidityModel.NonvacuousResolventDecayLocalizationAt /\
        ¬directChangedDisorderedSystemRelationModel.NonvacuousResolventDecayLocalizationAt /\
          ¬directChangedKernelSelectionRelationModel.NonvacuousResolventDecayLocalizationAt /\
            ¬directChangedDescriptorCalculationRelationModel.NonvacuousResolventDecayLocalizationAt /\
              ¬directChangedSpatialDecayRelationModel.NonvacuousResolventDecayLocalizationAt /\
                ¬directChangedLocalizationRelationModel.NonvacuousResolventDecayLocalizationAt /\
                  ¬directChangedScopeRelationModel.NonvacuousResolventDecayLocalizationAt /\
                    ¬directChangedUnqualifiedRelationModel.NonvacuousResolventDecayLocalizationAt := by
  refine
    ⟨direct_sensitivity_model_exhibits_nonvacuous_resolvent_decay_localization,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ResolventDecayLocalizationModel.NonvacuousResolventDecayLocalizationAt,
      ResolventDecayLocalizationModel.SelectedDisorderedPropagationSetup,
      directChangedValidityModel,
      directChangedDisorderedSystemRelationModel,
      directChangedKernelSelectionRelationModel,
      directChangedDescriptorCalculationRelationModel,
      directChangedSpatialDecayRelationModel,
      directChangedLocalizationRelationModel, directChangedScopeRelationModel,
      directChangedUnqualifiedRelationModel, directSensitivityModel,
      sensitivityModel, sensitivityContext, selectedModel, modelAt]

end ModelSensitivity

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalLocalizationSource where
  | anderson1958
  | macKinnonKramer1981
deriving DecidableEq, Repr

inductive PhysicalLocalizationSourceDerivation where
  | probabilisticLocatorAndNonrepeatingPaths
  | stabilizedFiniteBarResolventAndScaling
deriving DecidableEq, Repr

inductive PhysicalLocalizationSourceBranch where
  | andersonRandomLatticeLocator
  | andersonHeavyTailTypicalValue
  | andersonCoherentReturnAndHighOrderPaths
  | andersonInverseCubeBoundary
  | andersonIsolatedNoDiffusion
  | macKinnonKramerStabilizedRecursion
  | macKinnonKramerSampledTwoDimensionalBranch
  | macKinnonKramerUncertainThreeDimensionalTransition
  | macKinnonKramerConditionalTransportReconstruction
deriving DecidableEq, Repr

inductive PhysicalLocalizationScopeClaim where
  | andersonTypicalStateLocalization
  | andersonRareResonanceDivergentMean
  | andersonQualifiedShortRangeNoDiffusion
  | andersonInverseCubeTransportPossibility
  | macKinnonKramerSampledTwoDimensionalLocalization
  | macKinnonKramerUncertainThreeDimensionalFit
  | macKinnonKramerConditionalLandauerReconstruction
  | allStatesLocalizeAtEveryEnergy
  | finiteTypicalLocatorImpliesFiniteMean
  | isolatedNoDiffusionDeterminesBathTransport
  | estimatedCriticalRatioIsExactAndUniversal
  | sampledTwoDimensionalRangeCoversArbitrarilyWeakDisorder
  | finiteBarRecursionProvesInfiniteVolumeLocalization
  | fittedCriticalDisorderAndExponentsAreExact
  | transmissionDecayDerivesLandauerConversion
  | finiteDataProveOneParameterScalingMicroscopically
deriving DecidableEq, Repr

/-- Source-valued localization data; no field contains a desired route proof. -/
structure PhysicalSourceLocalizationReadout where
  source : PhysicalLocalizationSource
  derivation : PhysicalLocalizationSourceDerivation
  branch : PhysicalLocalizationSourceBranch
  model :
    ResolventDecayLocalizationModel
      PhysicalLocalizationDescription PhysicalLocalizationSystem
        PhysicalPropagationKernel PhysicalLocalizationDescriptor
          PhysicalLocalizationRegime
  selectedDimensionValue : Nat
  siteDensityValue : Real
  disorderWidthValue : Real
  centralDisorderEnergyDensityValue : Real
  outsideDisorderEnergyValue : Real
  outsideDisorderEnergyDensityValue : Real
  selectedSiteEnergyValue : Real
  couplingMagnitudeValue : Real
  couplingMagnitudeSquaredValue : Real
  laplaceScaleValue : Real
  locatorValue : Real
  imaginarySelfEnergyValue : Real
  typicalLocatorValue : Real
  rareResonanceWeightValue : Real
  lowerCutoffMeanValue : Real
  higherCutoffMeanValue : Real
  largeLocatorValue : Real
  heavyTailThreeHalvesPowerValue : Real
  gammaHalfValue : Real
  heavyTailSuppressionCoefficientValue : Real
  heavyTailDensityValue : Real
  interactionDecayExponentValue : Real
  coherentReturnContributionValue : Real
  nonrepeatingPathContributionValue : Real
  highOrderPathRatioValue : Real
  boundaryTransportRateValue : Real
  externalBathCouplingValue : Real
  recursionPreviousPreviousValue : Real
  recursionPreviousValue : Real
  recursionSliceCoefficientValue : Real
  recursionNextValue : Real
  numericalRelativeErrorValue : Real
  minimumSampledDisorderValue : Real
  maximumSampledDisorderValue : Real
  selectedSampledDisorderValue : Real
  unsampledWeakerDisorderValue : Real
  sampledWidthCount : Nat
  admissibleWidthCount : Nat
  barLengthValue : Real
  transverseWidthValue : Real
  finiteBarLocalizationLengthValue : Real
  infiniteLocalizationLengthValue : Real
  transmissionExponentValue : Real
  transmissionValue : Real
  scalingVariableValue : Real
  oneDimensionalBetaValue : Real
  logarithmicScalingDerivativeValue : Real
  selectedBetaValue : Real
  criticalDisorderEstimateValue : Real
  criticalDisorderUncertaintyValue : Real
  conductivityExponentEstimateValue : Real
  localizationExponentEstimateValue : Real
  criticalExponentUncertaintyValue : Real
  randomSiteEnergiesRetained : Bool
  singleSiteInitialStateRetained : Bool
  locatorMeanDiverges : Bool
  rareResonancesRetained : Bool
  coherentReturnsSeparated : Bool
  nonrepeatingPathStatisticsRetained : Bool
  criticalRatioOnlyEstimated : Bool
  inverseCubeExponentialDiffusionEstablished : Bool
  isolatedModelNoDiffusionEstablished : Bool
  openSystemTransportDetermined : Bool
  finiteBarRecursionStabilized : Bool
  finiteNumericalErrorRetained : Bool
  exactInfiniteVolumeExtrapolationEstablished : Bool
  periodicTransverseBoundariesRetained : Bool
  twoDimensionalRangeQualified : Bool
  threeDimensionalBranchesSeparated : Bool
  criticalFitUncertaintyRetained : Bool
  landauerConversionAssumed : Bool
  dominantChannelAssumptionRetained : Bool
  microscopicOneParameterScalingDerived : Bool

def PhysicalAndersonRandomLatticeLocatorAt
    (readout : PhysicalSourceLocalizationReadout) : Prop :=
  readout.source = .anderson1958 ∧
    readout.derivation = .probabilisticLocatorAndNonrepeatingPaths ∧
      readout.branch = .andersonRandomLatticeLocator ∧
        readout.model = physicalAndersonLocalizationModel ∧
          0 < readout.disorderWidthValue ∧
            0 < readout.couplingMagnitudeValue ∧
              readout.couplingMagnitudeValue < readout.disorderWidthValue ∧
                0 < readout.laplaceScaleValue ∧
                  readout.couplingMagnitudeSquaredValue =
                      readout.couplingMagnitudeValue ^ 2 ∧
                    readout.locatorValue =
                        readout.couplingMagnitudeSquaredValue /
                          (readout.laplaceScaleValue ^ 2 +
                            readout.selectedSiteEnergyValue ^ 2) ∧
                      readout.imaginarySelfEnergyValue =
                          -readout.laplaceScaleValue * readout.locatorValue ∧
                        readout.randomSiteEnergiesRetained = true ∧
                          readout.singleSiteInitialStateRetained = true

def PhysicalAndersonRareResonanceHeavyTailAt
    (readout : PhysicalSourceLocalizationReadout) : Prop :=
  readout.source = .anderson1958 ∧
    readout.derivation = .probabilisticLocatorAndNonrepeatingPaths ∧
      readout.branch = .andersonHeavyTailTypicalValue ∧
        readout.model = physicalAndersonLocalizationModel ∧
          0 < readout.siteDensityValue ∧
            0 < readout.disorderWidthValue ∧
              readout.centralDisorderEnergyDensityValue =
                  readout.disorderWidthValue⁻¹ ∧
                0 < readout.couplingMagnitudeValue ∧
                  0 < readout.largeLocatorValue ∧
                    0 < readout.heavyTailThreeHalvesPowerValue ∧
                      readout.heavyTailThreeHalvesPowerValue ^ 2 =
                          readout.largeLocatorValue ^ 3 ∧
                        0 < readout.typicalLocatorValue ∧
                          0 < readout.rareResonanceWeightValue ∧
                            readout.lowerCutoffMeanValue <
                                readout.higherCutoffMeanValue ∧
                              readout.gammaHalfValue = Real.sqrt Real.pi ∧
                                readout.heavyTailSuppressionCoefficientValue =
                                    (2 * readout.siteDensityValue *
                                      readout.gammaHalfValue *
                                        readout.couplingMagnitudeValue /
                                          readout.disorderWidthValue) ^ 2 ∧
                                  readout.heavyTailDensityValue =
                                      readout.siteDensityValue *
                                          readout.couplingMagnitudeValue /
                                        (readout.disorderWidthValue *
                                          readout.heavyTailThreeHalvesPowerValue) *
                                        Real.exp
                                          (-readout.heavyTailSuppressionCoefficientValue /
                                            readout.largeLocatorValue) ∧
                                    readout.rareResonancesRetained = true ∧
                                      readout.locatorMeanDiverges = true

def PhysicalAndersonHighOrderPathConvergenceAt
    (readout : PhysicalSourceLocalizationReadout) : Prop :=
  readout.source = .anderson1958 ∧
    readout.derivation = .probabilisticLocatorAndNonrepeatingPaths ∧
      readout.branch = .andersonCoherentReturnAndHighOrderPaths ∧
        readout.model = physicalAndersonLocalizationModel ∧
          0 < readout.disorderWidthValue ∧
            readout.centralDisorderEnergyDensityValue =
                readout.disorderWidthValue⁻¹ ∧
              readout.disorderWidthValue / 2 ≤
                  |readout.outsideDisorderEnergyValue| ∧
                readout.outsideDisorderEnergyDensityValue = 0 ∧
                  3 < readout.interactionDecayExponentValue ∧
                    0 < readout.coherentReturnContributionValue ∧
                      0 < readout.nonrepeatingPathContributionValue ∧
                        readout.coherentReturnContributionValue ≠
                            readout.nonrepeatingPathContributionValue ∧
                          0 < readout.highOrderPathRatioValue ∧
                            readout.highOrderPathRatioValue < 1 ∧
                              readout.coherentReturnsSeparated = true ∧
                                readout.nonrepeatingPathStatisticsRetained = true ∧
                                  readout.criticalRatioOnlyEstimated = true

def PhysicalAndersonInverseCubeBoundaryAt
    (readout : PhysicalSourceLocalizationReadout) : Prop :=
  readout.source = .anderson1958 ∧
    readout.derivation = .probabilisticLocatorAndNonrepeatingPaths ∧
      readout.branch = .andersonInverseCubeBoundary ∧
        readout.model = physicalAndersonLocalizationModel ∧
          readout.interactionDecayExponentValue = 3 ∧
            0 < readout.boundaryTransportRateValue ∧
              readout.inverseCubeExponentialDiffusionEstablished = false

def PhysicalAndersonIsolatedNoDiffusionAt
    (readout : PhysicalSourceLocalizationReadout) : Prop :=
  readout.source = .anderson1958 ∧
    readout.derivation = .probabilisticLocatorAndNonrepeatingPaths ∧
      readout.branch = .andersonIsolatedNoDiffusion ∧
        readout.model = physicalAndersonLocalizationModel ∧
          readout.externalBathCouplingValue = 0 ∧
            readout.isolatedModelNoDiffusionEstablished = true ∧
              readout.openSystemTransportDetermined = false

def PhysicalMacKinnonKramerStabilizedRecursionAt
    (readout : PhysicalSourceLocalizationReadout) : Prop :=
  readout.source = .macKinnonKramer1981 ∧
    readout.derivation = .stabilizedFiniteBarResolventAndScaling ∧
      readout.branch = .macKinnonKramerStabilizedRecursion ∧
        readout.model = finiteBarLocalizationControlModel ∧
          0 < readout.transverseWidthValue ∧
            readout.transverseWidthValue < readout.barLengthValue ∧
              readout.recursionNextValue =
                  readout.recursionSliceCoefficientValue *
                      readout.recursionPreviousValue -
                    readout.recursionPreviousPreviousValue ∧
                0 < readout.numericalRelativeErrorValue ∧
                  readout.numericalRelativeErrorValue < 1 ∧
                    readout.periodicTransverseBoundariesRetained = true ∧
                      readout.finiteBarRecursionStabilized = true ∧
                        readout.finiteNumericalErrorRetained = true ∧
                          readout.exactInfiniteVolumeExtrapolationEstablished =
                            false

def PhysicalMacKinnonKramerSampledTwoDimensionalLocalizationAt
    (readout : PhysicalSourceLocalizationReadout) : Prop :=
  readout.source = .macKinnonKramer1981 ∧
    readout.derivation = .stabilizedFiniteBarResolventAndScaling ∧
      readout.branch = .macKinnonKramerSampledTwoDimensionalBranch ∧
        readout.model = finiteBarLocalizationControlModel ∧
          readout.selectedDimensionValue = 2 ∧
            readout.minimumSampledDisorderValue = 4 ∧
              readout.maximumSampledDisorderValue = 15 ∧
                readout.minimumSampledDisorderValue <
                    readout.selectedSampledDisorderValue ∧
                  readout.selectedSampledDisorderValue <
                      readout.maximumSampledDisorderValue ∧
                    0 < readout.unsampledWeakerDisorderValue ∧
                      readout.unsampledWeakerDisorderValue <
                          readout.minimumSampledDisorderValue ∧
                        readout.sampledWidthCount = 6 ∧
                          readout.sampledWidthCount <
                              readout.admissibleWidthCount ∧
                            readout.twoDimensionalRangeQualified = true ∧
                              readout.exactInfiniteVolumeExtrapolationEstablished =
                                false

def PhysicalMacKinnonKramerThreeDimensionalCriticalFitAt
    (readout : PhysicalSourceLocalizationReadout) : Prop :=
  readout.source = .macKinnonKramer1981 ∧
    readout.derivation = .stabilizedFiniteBarResolventAndScaling ∧
      readout.branch = .macKinnonKramerUncertainThreeDimensionalTransition ∧
        readout.model = finiteBarLocalizationControlModel ∧
          readout.selectedDimensionValue = 3 ∧
            readout.minimumSampledDisorderValue = 10 ∧
              readout.maximumSampledDisorderValue = 28 ∧
                readout.criticalDisorderEstimateValue = 16 ∧
                  readout.criticalDisorderUncertaintyValue = 1 / 2 ∧
                    readout.conductivityExponentEstimateValue = 6 / 5 ∧
                      readout.localizationExponentEstimateValue = 6 / 5 ∧
                        readout.criticalExponentUncertaintyValue = 3 / 10 ∧
                          readout.threeDimensionalBranchesSeparated = true ∧
                            readout.criticalFitUncertaintyRetained = true

def PhysicalMacKinnonKramerConditionalTransportAt
    (readout : PhysicalSourceLocalizationReadout) : Prop :=
  readout.source = .macKinnonKramer1981 ∧
    readout.derivation = .stabilizedFiniteBarResolventAndScaling ∧
      readout.branch = .macKinnonKramerConditionalTransportReconstruction ∧
        readout.model = finiteBarLocalizationControlModel ∧
          0 < readout.finiteBarLocalizationLengthValue ∧
            0 < readout.infiniteLocalizationLengthValue ∧
              readout.transmissionExponentValue =
                  -2 * readout.barLengthValue /
                    readout.finiteBarLocalizationLengthValue ∧
                readout.transmissionValue =
                    Real.exp readout.transmissionExponentValue ∧
                  readout.scalingVariableValue =
                      readout.infiniteLocalizationLengthValue /
                        readout.transverseWidthValue ∧
                    readout.selectedBetaValue =
                        readout.oneDimensionalBetaValue *
                          readout.logarithmicScalingDerivativeValue ∧
                      readout.landauerConversionAssumed = true ∧
                        readout.dominantChannelAssumptionRetained = true ∧
                          readout.microscopicOneParameterScalingDerived = false

def physicalAndersonRandomLocatorReadout :
    PhysicalSourceLocalizationReadout where
  source := .anderson1958
  derivation := .probabilisticLocatorAndNonrepeatingPaths
  branch := .andersonRandomLatticeLocator
  model := physicalAndersonLocalizationModel
  selectedDimensionValue := 3
  siteDensityValue := 1
  disorderWidthValue := 2
  centralDisorderEnergyDensityValue := 1 / 2
  outsideDisorderEnergyValue := 2
  outsideDisorderEnergyDensityValue := 0
  selectedSiteEnergyValue := 0
  couplingMagnitudeValue := 1
  couplingMagnitudeSquaredValue := 1
  laplaceScaleValue := 1
  locatorValue := 1
  imaginarySelfEnergyValue := -1
  typicalLocatorValue := 1
  rareResonanceWeightValue := 1 / 10
  lowerCutoffMeanValue := 2
  higherCutoffMeanValue := 3
  largeLocatorValue := 4
  heavyTailThreeHalvesPowerValue := 8
  gammaHalfValue := Real.sqrt Real.pi
  heavyTailSuppressionCoefficientValue := Real.pi
  heavyTailDensityValue := Real.exp (-(Real.pi / 4)) / 16
  interactionDecayExponentValue := 4
  coherentReturnContributionValue := 1
  nonrepeatingPathContributionValue := 1 / 2
  highOrderPathRatioValue := 1 / 2
  boundaryTransportRateValue := 1 / 10
  externalBathCouplingValue := 0
  recursionPreviousPreviousValue := 1
  recursionPreviousValue := 2
  recursionSliceCoefficientValue := 3
  recursionNextValue := 5
  numericalRelativeErrorValue := 1 / 100
  minimumSampledDisorderValue := 4
  maximumSampledDisorderValue := 15
  selectedSampledDisorderValue := 8
  unsampledWeakerDisorderValue := 1
  sampledWidthCount := 6
  admissibleWidthCount := 7
  barLengthValue := 8
  transverseWidthValue := 4
  finiteBarLocalizationLengthValue := 4
  infiniteLocalizationLengthValue := 2
  transmissionExponentValue := -4
  transmissionValue := Real.exp (-4)
  scalingVariableValue := 1 / 2
  oneDimensionalBetaValue := -1
  logarithmicScalingDerivativeValue := 1 / 2
  selectedBetaValue := -(1 / 2 : Real)
  criticalDisorderEstimateValue := 16
  criticalDisorderUncertaintyValue := 1 / 2
  conductivityExponentEstimateValue := 6 / 5
  localizationExponentEstimateValue := 6 / 5
  criticalExponentUncertaintyValue := 3 / 10
  randomSiteEnergiesRetained := true
  singleSiteInitialStateRetained := true
  locatorMeanDiverges := true
  rareResonancesRetained := true
  coherentReturnsSeparated := true
  nonrepeatingPathStatisticsRetained := true
  criticalRatioOnlyEstimated := true
  inverseCubeExponentialDiffusionEstablished := false
  isolatedModelNoDiffusionEstablished := true
  openSystemTransportDetermined := false
  finiteBarRecursionStabilized := true
  finiteNumericalErrorRetained := true
  exactInfiniteVolumeExtrapolationEstablished := false
  periodicTransverseBoundariesRetained := true
  twoDimensionalRangeQualified := true
  threeDimensionalBranchesSeparated := true
  criticalFitUncertaintyRetained := true
  landauerConversionAssumed := true
  dominantChannelAssumptionRetained := true
  microscopicOneParameterScalingDerived := false

def physicalAndersonHeavyTailReadout :=
  { physicalAndersonRandomLocatorReadout with
    branch := .andersonHeavyTailTypicalValue }

def physicalAndersonHighOrderReadout :=
  { physicalAndersonRandomLocatorReadout with
    branch := .andersonCoherentReturnAndHighOrderPaths }

def physicalAndersonInverseCubeReadout :=
  { physicalAndersonRandomLocatorReadout with
    branch := .andersonInverseCubeBoundary
    interactionDecayExponentValue := 3 }

def physicalAndersonIsolatedNoDiffusionReadout :=
  { physicalAndersonRandomLocatorReadout with
    branch := .andersonIsolatedNoDiffusion }

def physicalMacKinnonKramerRecursionReadout :=
  { physicalAndersonRandomLocatorReadout with
    source := .macKinnonKramer1981
    derivation := .stabilizedFiniteBarResolventAndScaling
    branch := .macKinnonKramerStabilizedRecursion
    model := finiteBarLocalizationControlModel
    selectedDimensionValue := 2 }

def physicalMacKinnonKramerTwoDimensionalReadout :=
  { physicalMacKinnonKramerRecursionReadout with
    branch := .macKinnonKramerSampledTwoDimensionalBranch }

def physicalMacKinnonKramerThreeDimensionalReadout :=
  { physicalMacKinnonKramerRecursionReadout with
    branch := .macKinnonKramerUncertainThreeDimensionalTransition
    selectedDimensionValue := 3
    minimumSampledDisorderValue := 10
    maximumSampledDisorderValue := 28 }

def physicalMacKinnonKramerTransportReadout :=
  { physicalMacKinnonKramerRecursionReadout with
    branch := .macKinnonKramerConditionalTransportReconstruction }

def physicalAndersonRandomEnergiesErasedControl :=
  { physicalAndersonRandomLocatorReadout with
    randomSiteEnergiesRetained := false }

def physicalAndersonLocatorEquationErasedControl :=
  { physicalAndersonRandomLocatorReadout with locatorValue := 2 }

def physicalAndersonImaginarySignReversedControl :=
  { physicalAndersonRandomLocatorReadout with
    imaginarySelfEnergyValue := 1 }

def physicalAndersonRareResonancesErasedControl :=
  { physicalAndersonHeavyTailReadout with
    rareResonancesRetained := false }

def physicalAndersonMeanDeclaredFiniteControl :=
  { physicalAndersonHeavyTailReadout with locatorMeanDiverges := false }

def physicalAndersonGammaHalfErasedControl :=
  { physicalAndersonHeavyTailReadout with gammaHalfValue := 1 }

def physicalAndersonHeavyTailSuppressionErasedControl :=
  { physicalAndersonHeavyTailReadout with
    heavyTailSuppressionCoefficientValue := 1 }

def physicalAndersonHeavyTailDensityErasedControl :=
  { physicalAndersonHeavyTailReadout with heavyTailDensityValue := 0 }

def physicalAndersonCoherentReturnsErasedControl :=
  { physicalAndersonHighOrderReadout with
    coherentReturnsSeparated := false }

def physicalAndersonNonrepeatingPathsErasedControl :=
  { physicalAndersonHighOrderReadout with
    nonrepeatingPathStatisticsRetained := false }

def physicalAndersonDisorderBoxHeightErasedControl :=
  { physicalAndersonHighOrderReadout with
    centralDisorderEnergyDensityValue := 1 }

def physicalAndersonDisorderBoxSupportErasedControl :=
  { physicalAndersonHighOrderReadout with
    outsideDisorderEnergyDensityValue := 1 / 2 }

def physicalAndersonShortRangeThresholdConflatedControl :=
  { physicalAndersonHighOrderReadout with
    interactionDecayExponentValue := 3 }

def physicalAndersonCriticalEstimatePromotedControl :=
  { physicalAndersonHighOrderReadout with
    criticalRatioOnlyEstimated := false }

def physicalAndersonInverseCubeDeclaredExponentialControl :=
  { physicalAndersonInverseCubeReadout with
    inverseCubeExponentialDiffusionEstablished := true }

def physicalAndersonBathTransportClaimedControl :=
  { physicalAndersonIsolatedNoDiffusionReadout with
    openSystemTransportDetermined := true }

def physicalMacKinnonKramerRecursionSignErasedControl :=
  { physicalMacKinnonKramerRecursionReadout with recursionNextValue := 7 }

def physicalMacKinnonKramerStabilizationErasedControl :=
  { physicalMacKinnonKramerRecursionReadout with
    finiteBarRecursionStabilized := false }

def physicalMacKinnonKramerErrorPromotedExactControl :=
  { physicalMacKinnonKramerRecursionReadout with
    numericalRelativeErrorValue := 0 }

def physicalMacKinnonKramerInfiniteVolumeClaimedControl :=
  { physicalMacKinnonKramerRecursionReadout with
    exactInfiniteVolumeExtrapolationEstablished := true }

def physicalMacKinnonKramerWeakDisorderCoveredControl :=
  { physicalMacKinnonKramerTwoDimensionalReadout with
    unsampledWeakerDisorderValue := 5 }

def physicalMacKinnonKramerWidthSampleExhaustedControl :=
  { physicalMacKinnonKramerTwoDimensionalReadout with
    admissibleWidthCount := 6 }

def physicalMacKinnonKramerCriticalUncertaintyErasedControl :=
  { physicalMacKinnonKramerThreeDimensionalReadout with
    criticalDisorderUncertaintyValue := 0 }

def physicalMacKinnonKramerExponentUncertaintyErasedControl :=
  { physicalMacKinnonKramerThreeDimensionalReadout with
    criticalExponentUncertaintyValue := 0 }

def physicalMacKinnonKramerCriticalFitPromotedControl :=
  { physicalMacKinnonKramerThreeDimensionalReadout with
    criticalFitUncertaintyRetained := false }

def physicalMacKinnonKramerTransmissionErasedControl :=
  { physicalMacKinnonKramerTransportReadout with transmissionValue := 0 }

def physicalMacKinnonKramerLandauerBridgeErasedControl :=
  { physicalMacKinnonKramerTransportReadout with
    landauerConversionAssumed := false }

def physicalMacKinnonKramerDominantChannelErasedControl :=
  { physicalMacKinnonKramerTransportReadout with
    dominantChannelAssumptionRetained := false }

def physicalMacKinnonKramerScalingPromotedProofControl :=
  { physicalMacKinnonKramerTransportReadout with
    microscopicOneParameterScalingDerived := true }

def physicalLocalizationPossibility :
    PossibilityStatusContext
      PhysicalLocalizationScopeClaim PhysicalLocalizationSource where
  consideredPossibleAt
    | .andersonInverseCubeTransportPossibility, .anderson1958 => True
    | .fittedCriticalDisorderAndExponentsAreExact,
        .macKinnonKramer1981 => True
    | _, _ => False

def physicalLocalizationEstablishment :
    EstablishmentStatusContext
      PhysicalLocalizationScopeClaim PhysicalLocalizationSource where
  establishedAt
    | .andersonTypicalStateLocalization, .anderson1958 => True
    | .andersonRareResonanceDivergentMean, .anderson1958 => True
    | .andersonQualifiedShortRangeNoDiffusion, .anderson1958 => True
    | .macKinnonKramerSampledTwoDimensionalLocalization,
        .macKinnonKramer1981 => True
    | .macKinnonKramerUncertainThreeDimensionalFit,
        .macKinnonKramer1981 => True
    | .macKinnonKramerConditionalLandauerReconstruction,
        .macKinnonKramer1981 => True
    | _, _ => False

theorem physical_anderson_random_locator_retains_self_energy_sign :
    PhysicalAndersonRandomLatticeLocatorAt
        physicalAndersonRandomLocatorReadout ∧
      physicalAndersonRandomLocatorReadout.imaginarySelfEnergyValue < 0 := by
  norm_num [PhysicalAndersonRandomLatticeLocatorAt,
    physicalAndersonRandomLocatorReadout]

theorem physical_anderson_rare_resonance_tail_distinguishes_typical_and_mean :
    PhysicalAndersonRareResonanceHeavyTailAt physicalAndersonHeavyTailReadout ∧
      0 < physicalAndersonHeavyTailReadout.heavyTailDensityValue ∧
        physicalAndersonHeavyTailReadout.typicalLocatorValue <
          physicalAndersonHeavyTailReadout.higherCutoffMeanValue := by
  constructor
  · norm_num [PhysicalAndersonRareResonanceHeavyTailAt,
      physicalAndersonHeavyTailReadout, physicalAndersonRandomLocatorReadout,
      Real.sq_sqrt (le_of_lt Real.pi_pos)]
    ring_nf
  constructor
  · exact div_pos (Real.exp_pos _) (by norm_num)
  · norm_num [physicalAndersonHeavyTailReadout,
      physicalAndersonRandomLocatorReadout]

theorem physical_anderson_short_range_paths_and_inverse_cube_boundary_are_distinct :
    PhysicalAndersonHighOrderPathConvergenceAt physicalAndersonHighOrderReadout ∧
      PhysicalAndersonInverseCubeBoundaryAt physicalAndersonInverseCubeReadout ∧
        physicalAndersonInverseCubeReadout.interactionDecayExponentValue <
          physicalAndersonHighOrderReadout.interactionDecayExponentValue := by
  norm_num [PhysicalAndersonHighOrderPathConvergenceAt,
    PhysicalAndersonInverseCubeBoundaryAt, physicalAndersonHighOrderReadout,
    physicalAndersonInverseCubeReadout, physicalAndersonRandomLocatorReadout]

theorem physical_anderson_isolated_no_diffusion_does_not_determine_bath_transport :
    PhysicalAndersonIsolatedNoDiffusionAt
        physicalAndersonIsolatedNoDiffusionReadout ∧
      physicalAndersonIsolatedNoDiffusionReadout.openSystemTransportDetermined =
        false := by
  norm_num [PhysicalAndersonIsolatedNoDiffusionAt,
    physicalAndersonIsolatedNoDiffusionReadout,
    physicalAndersonRandomLocatorReadout]

theorem physical_mackinnon_kramer_finite_recursion_is_stabilized_not_exact_extrapolation :
    PhysicalMacKinnonKramerStabilizedRecursionAt
        physicalMacKinnonKramerRecursionReadout ∧
      physicalMacKinnonKramerRecursionReadout.recursionNextValue = 5 ∧
        physicalMacKinnonKramerRecursionReadout.numericalRelativeErrorValue =
          1 / 100 := by
  norm_num [PhysicalMacKinnonKramerStabilizedRecursionAt,
    physicalMacKinnonKramerRecursionReadout,
    physicalAndersonRandomLocatorReadout]
  rfl

theorem physical_mackinnon_kramer_two_dimensional_localization_has_unsampled_disorder :
    PhysicalMacKinnonKramerSampledTwoDimensionalLocalizationAt
        physicalMacKinnonKramerTwoDimensionalReadout ∧
      physicalMacKinnonKramerTwoDimensionalReadout.unsampledWeakerDisorderValue <
        physicalMacKinnonKramerTwoDimensionalReadout.minimumSampledDisorderValue := by
  norm_num [PhysicalMacKinnonKramerSampledTwoDimensionalLocalizationAt,
    physicalMacKinnonKramerTwoDimensionalReadout,
    physicalMacKinnonKramerRecursionReadout,
    physicalAndersonRandomLocatorReadout]

theorem physical_mackinnon_kramer_three_dimensional_critical_fit_retains_error_bars :
    PhysicalMacKinnonKramerThreeDimensionalCriticalFitAt
        physicalMacKinnonKramerThreeDimensionalReadout ∧
      0 < physicalMacKinnonKramerThreeDimensionalReadout.criticalDisorderUncertaintyValue ∧
        0 < physicalMacKinnonKramerThreeDimensionalReadout.criticalExponentUncertaintyValue := by
  norm_num [PhysicalMacKinnonKramerThreeDimensionalCriticalFitAt,
    physicalMacKinnonKramerThreeDimensionalReadout,
    physicalMacKinnonKramerRecursionReadout,
    physicalAndersonRandomLocatorReadout]

theorem physical_mackinnon_kramer_transport_requires_landauer_and_channel_assumptions :
    PhysicalMacKinnonKramerConditionalTransportAt
        physicalMacKinnonKramerTransportReadout ∧
      0 < physicalMacKinnonKramerTransportReadout.transmissionValue ∧
        physicalMacKinnonKramerTransportReadout.selectedBetaValue =
          -(1 / 2 : Real) := by
  constructor
  · norm_num [PhysicalMacKinnonKramerConditionalTransportAt,
      physicalMacKinnonKramerTransportReadout,
      physicalMacKinnonKramerRecursionReadout,
      physicalAndersonRandomLocatorReadout]
  constructor
  · exact Real.exp_pos _
  · norm_num [physicalMacKinnonKramerTransportReadout,
      physicalMacKinnonKramerRecursionReadout,
      physicalAndersonRandomLocatorReadout]

theorem anderson_random_energies_locator_formula_and_imaginary_sign_are_independent :
    PhysicalAndersonRandomLatticeLocatorAt physicalAndersonRandomLocatorReadout ∧
      ¬PhysicalAndersonRandomLatticeLocatorAt
          physicalAndersonRandomEnergiesErasedControl ∧
        ¬PhysicalAndersonRandomLatticeLocatorAt
            physicalAndersonLocatorEquationErasedControl ∧
          ¬PhysicalAndersonRandomLatticeLocatorAt
            physicalAndersonImaginarySignReversedControl := by
  norm_num [PhysicalAndersonRandomLatticeLocatorAt,
    physicalAndersonRandomEnergiesErasedControl,
    physicalAndersonLocatorEquationErasedControl,
    physicalAndersonImaginarySignReversedControl,
    physicalAndersonRandomLocatorReadout]

theorem anderson_rare_resonances_heavy_tail_and_divergent_mean_are_independent :
    PhysicalAndersonRareResonanceHeavyTailAt physicalAndersonHeavyTailReadout ∧
      ¬PhysicalAndersonRareResonanceHeavyTailAt
          physicalAndersonRareResonancesErasedControl ∧
        ¬PhysicalAndersonRareResonanceHeavyTailAt
            physicalAndersonMeanDeclaredFiniteControl ∧
          ¬PhysicalAndersonRareResonanceHeavyTailAt
            physicalAndersonHeavyTailDensityErasedControl := by
  refine ⟨physical_anderson_rare_resonance_tail_distinguishes_typical_and_mean.1,
    ?_, ?_, ?_⟩
  · norm_num [PhysicalAndersonRareResonanceHeavyTailAt,
      physicalAndersonRareResonancesErasedControl,
      physicalAndersonHeavyTailReadout, physicalAndersonRandomLocatorReadout]
  · norm_num [PhysicalAndersonRareResonanceHeavyTailAt,
      physicalAndersonMeanDeclaredFiniteControl,
      physicalAndersonHeavyTailReadout, physicalAndersonRandomLocatorReadout]
  · intro retained
    have positive : 0 < Real.exp (-(Real.pi / 4)) / 16 :=
      div_pos (Real.exp_pos _) (by norm_num)
    rcases retained with
      ⟨_source, _derivation, _branch, _model, _density, _width,
        _centralDensity, _coupling, _largeLocator, _powerPositive,
        _powerRelation, _typical, _rareWeight, _cutoffOrder, _gamma,
        _suppression, zero, _rare, _mean⟩
    norm_num [physicalAndersonHeavyTailDensityErasedControl,
      physicalAndersonHeavyTailReadout,
      physicalAndersonRandomLocatorReadout] at zero

theorem anderson_gamma_half_and_heavy_tail_suppression_are_independent :
    PhysicalAndersonRareResonanceHeavyTailAt physicalAndersonHeavyTailReadout ∧
      ¬PhysicalAndersonRareResonanceHeavyTailAt
          physicalAndersonGammaHalfErasedControl ∧
        ¬PhysicalAndersonRareResonanceHeavyTailAt
            physicalAndersonHeavyTailSuppressionErasedControl := by
  refine ⟨physical_anderson_rare_resonance_tail_distinguishes_typical_and_mean.1,
    ?_, ?_⟩
  · intro retained
    rcases retained with
      ⟨_source, _derivation, _branch, _model, _density, _width,
        _centralDensity, _coupling, _largeLocator, _powerPositive,
        _powerRelation, _typical, _rareWeight, _cutoffOrder, gamma, _rest⟩
    have equality : (1 : Real) = Real.sqrt Real.pi := gamma
    have piEqualsOne : Real.pi = (1 : Real) := by
      calc
        Real.pi = (Real.sqrt Real.pi) ^ 2 :=
          (Real.sq_sqrt (le_of_lt Real.pi_pos)).symm
        _ = 1 := by rw [← equality]; norm_num
    exact (ne_of_gt (lt_trans (by norm_num) Real.pi_gt_three)) piEqualsOne
  · intro retained
    rcases retained with
      ⟨_source, _derivation, _branch, _model, _density, _width,
        _centralDensity, _coupling, _largeLocator, _powerPositive,
        _powerRelation, _typical, _rareWeight, _cutoffOrder, _gamma,
        suppression, _rest⟩
    have piEqualsOne : Real.pi = (1 : Real) := by
      have simplified := suppression
      norm_num [physicalAndersonHeavyTailSuppressionErasedControl,
        physicalAndersonHeavyTailReadout, physicalAndersonRandomLocatorReadout,
        Real.sq_sqrt (le_of_lt Real.pi_pos)] at simplified
      exact simplified.symm
    exact (ne_of_gt (lt_trans (by norm_num) Real.pi_gt_three)) piEqualsOne

theorem anderson_disorder_box_height_and_finite_support_are_independent :
    PhysicalAndersonHighOrderPathConvergenceAt physicalAndersonHighOrderReadout ∧
      ¬PhysicalAndersonHighOrderPathConvergenceAt
          physicalAndersonDisorderBoxHeightErasedControl ∧
        ¬PhysicalAndersonHighOrderPathConvergenceAt
            physicalAndersonDisorderBoxSupportErasedControl := by
  refine ⟨physical_anderson_short_range_paths_and_inverse_cube_boundary_are_distinct.1,
    ?_, ?_⟩
  · norm_num [PhysicalAndersonHighOrderPathConvergenceAt,
      physicalAndersonDisorderBoxHeightErasedControl,
      physicalAndersonHighOrderReadout, physicalAndersonRandomLocatorReadout]
  · norm_num [PhysicalAndersonHighOrderPathConvergenceAt,
      physicalAndersonDisorderBoxSupportErasedControl,
      physicalAndersonHighOrderReadout, physicalAndersonRandomLocatorReadout]

theorem anderson_return_path_short_range_and_estimate_scope_are_independent :
    PhysicalAndersonHighOrderPathConvergenceAt physicalAndersonHighOrderReadout ∧
      ¬PhysicalAndersonHighOrderPathConvergenceAt
          physicalAndersonCoherentReturnsErasedControl ∧
        ¬PhysicalAndersonHighOrderPathConvergenceAt
            physicalAndersonNonrepeatingPathsErasedControl ∧
          ¬PhysicalAndersonHighOrderPathConvergenceAt
              physicalAndersonShortRangeThresholdConflatedControl ∧
            ¬PhysicalAndersonHighOrderPathConvergenceAt
              physicalAndersonCriticalEstimatePromotedControl := by
  norm_num [PhysicalAndersonHighOrderPathConvergenceAt,
    physicalAndersonCoherentReturnsErasedControl,
    physicalAndersonNonrepeatingPathsErasedControl,
    physicalAndersonShortRangeThresholdConflatedControl,
    physicalAndersonCriticalEstimatePromotedControl,
    physicalAndersonHighOrderReadout, physicalAndersonRandomLocatorReadout]

theorem anderson_inverse_cube_transport_and_external_bath_scope_are_independent :
    PhysicalAndersonInverseCubeBoundaryAt physicalAndersonInverseCubeReadout ∧
      ¬PhysicalAndersonInverseCubeBoundaryAt
          physicalAndersonInverseCubeDeclaredExponentialControl ∧
        PhysicalAndersonIsolatedNoDiffusionAt
            physicalAndersonIsolatedNoDiffusionReadout ∧
          ¬PhysicalAndersonIsolatedNoDiffusionAt
            physicalAndersonBathTransportClaimedControl := by
  norm_num [PhysicalAndersonInverseCubeBoundaryAt,
    PhysicalAndersonIsolatedNoDiffusionAt,
    physicalAndersonInverseCubeDeclaredExponentialControl,
    physicalAndersonBathTransportClaimedControl,
    physicalAndersonInverseCubeReadout,
    physicalAndersonIsolatedNoDiffusionReadout,
    physicalAndersonRandomLocatorReadout]

theorem mackinnon_kramer_recursion_stabilization_error_and_extrapolation_are_independent :
    PhysicalMacKinnonKramerStabilizedRecursionAt
        physicalMacKinnonKramerRecursionReadout ∧
      ¬PhysicalMacKinnonKramerStabilizedRecursionAt
          physicalMacKinnonKramerRecursionSignErasedControl ∧
        ¬PhysicalMacKinnonKramerStabilizedRecursionAt
            physicalMacKinnonKramerStabilizationErasedControl ∧
          ¬PhysicalMacKinnonKramerStabilizedRecursionAt
              physicalMacKinnonKramerErrorPromotedExactControl ∧
            ¬PhysicalMacKinnonKramerStabilizedRecursionAt
              physicalMacKinnonKramerInfiniteVolumeClaimedControl := by
  norm_num [PhysicalMacKinnonKramerStabilizedRecursionAt,
    physicalMacKinnonKramerRecursionSignErasedControl,
    physicalMacKinnonKramerStabilizationErasedControl,
    physicalMacKinnonKramerErrorPromotedExactControl,
    physicalMacKinnonKramerInfiniteVolumeClaimedControl,
    physicalMacKinnonKramerRecursionReadout,
    physicalAndersonRandomLocatorReadout]
  constructor
  · rfl
  · exact (by norm_num : (7 : Real) ≠ 5)

theorem mackinnon_kramer_dimension_ranges_weak_disorder_and_width_scope_are_independent :
    PhysicalMacKinnonKramerSampledTwoDimensionalLocalizationAt
        physicalMacKinnonKramerTwoDimensionalReadout ∧
      ¬PhysicalMacKinnonKramerSampledTwoDimensionalLocalizationAt
          physicalMacKinnonKramerWeakDisorderCoveredControl ∧
        ¬PhysicalMacKinnonKramerSampledTwoDimensionalLocalizationAt
          physicalMacKinnonKramerWidthSampleExhaustedControl := by
  norm_num [PhysicalMacKinnonKramerSampledTwoDimensionalLocalizationAt,
    physicalMacKinnonKramerWeakDisorderCoveredControl,
    physicalMacKinnonKramerWidthSampleExhaustedControl,
    physicalMacKinnonKramerTwoDimensionalReadout,
    physicalMacKinnonKramerRecursionReadout,
    physicalAndersonRandomLocatorReadout]

theorem mackinnon_kramer_transition_disorder_and_exponent_uncertainties_are_independent :
    PhysicalMacKinnonKramerThreeDimensionalCriticalFitAt
        physicalMacKinnonKramerThreeDimensionalReadout ∧
      ¬PhysicalMacKinnonKramerThreeDimensionalCriticalFitAt
          physicalMacKinnonKramerCriticalUncertaintyErasedControl ∧
        ¬PhysicalMacKinnonKramerThreeDimensionalCriticalFitAt
            physicalMacKinnonKramerExponentUncertaintyErasedControl ∧
          ¬PhysicalMacKinnonKramerThreeDimensionalCriticalFitAt
            physicalMacKinnonKramerCriticalFitPromotedControl := by
  norm_num [PhysicalMacKinnonKramerThreeDimensionalCriticalFitAt,
    physicalMacKinnonKramerCriticalUncertaintyErasedControl,
    physicalMacKinnonKramerExponentUncertaintyErasedControl,
    physicalMacKinnonKramerCriticalFitPromotedControl,
    physicalMacKinnonKramerThreeDimensionalReadout,
    physicalMacKinnonKramerRecursionReadout,
    physicalAndersonRandomLocatorReadout]

theorem mackinnon_kramer_transmission_landauer_channel_and_scaling_assumptions_are_independent :
    PhysicalMacKinnonKramerConditionalTransportAt
        physicalMacKinnonKramerTransportReadout ∧
      ¬PhysicalMacKinnonKramerConditionalTransportAt
          physicalMacKinnonKramerTransmissionErasedControl ∧
        ¬PhysicalMacKinnonKramerConditionalTransportAt
            physicalMacKinnonKramerLandauerBridgeErasedControl ∧
          ¬PhysicalMacKinnonKramerConditionalTransportAt
              physicalMacKinnonKramerDominantChannelErasedControl ∧
            ¬PhysicalMacKinnonKramerConditionalTransportAt
              physicalMacKinnonKramerScalingPromotedProofControl := by
  refine
    ⟨physical_mackinnon_kramer_transport_requires_landauer_and_channel_assumptions.1,
      ?_, ?_, ?_, ?_⟩
  · intro retained
    have zero := retained.2.2.2.2.2.2.2.1
    norm_num [physicalMacKinnonKramerTransmissionErasedControl,
      physicalMacKinnonKramerTransportReadout,
      physicalMacKinnonKramerRecursionReadout,
      physicalAndersonRandomLocatorReadout] at zero
    exact (Real.exp_ne_zero _) zero.symm
  · norm_num [PhysicalMacKinnonKramerConditionalTransportAt,
      physicalMacKinnonKramerLandauerBridgeErasedControl,
      physicalMacKinnonKramerTransportReadout,
      physicalMacKinnonKramerRecursionReadout,
      physicalAndersonRandomLocatorReadout]
  · norm_num [PhysicalMacKinnonKramerConditionalTransportAt,
      physicalMacKinnonKramerDominantChannelErasedControl,
      physicalMacKinnonKramerTransportReadout,
      physicalMacKinnonKramerRecursionReadout,
      physicalAndersonRandomLocatorReadout]
  · norm_num [PhysicalMacKinnonKramerConditionalTransportAt,
      physicalMacKinnonKramerScalingPromotedProofControl,
      physicalMacKinnonKramerTransportReadout,
      physicalMacKinnonKramerRecursionReadout,
      physicalAndersonRandomLocatorReadout]

theorem localization_source_overclaims_remain_epistemically_unestablished :
    ¬physicalLocalizationEstablishment.establishedAt
        .allStatesLocalizeAtEveryEnergy .anderson1958 ∧
      ¬physicalLocalizationEstablishment.establishedAt
          .finiteTypicalLocatorImpliesFiniteMean .anderson1958 ∧
        ¬physicalLocalizationEstablishment.establishedAt
            .isolatedNoDiffusionDeterminesBathTransport .anderson1958 ∧
          ¬physicalLocalizationEstablishment.establishedAt
              .estimatedCriticalRatioIsExactAndUniversal .anderson1958 ∧
            ¬physicalLocalizationEstablishment.establishedAt
                .sampledTwoDimensionalRangeCoversArbitrarilyWeakDisorder
                  .macKinnonKramer1981 ∧
              ¬physicalLocalizationEstablishment.establishedAt
                  .finiteBarRecursionProvesInfiniteVolumeLocalization
                    .macKinnonKramer1981 ∧
                ¬physicalLocalizationEstablishment.establishedAt
                    .fittedCriticalDisorderAndExponentsAreExact
                      .macKinnonKramer1981 ∧
                  ¬physicalLocalizationEstablishment.establishedAt
                      .transmissionDecayDerivesLandauerConversion
                        .macKinnonKramer1981 ∧
                    ¬physicalLocalizationEstablishment.establishedAt
                        .finiteDataProveOneParameterScalingMicroscopically
                          .macKinnonKramer1981 ∧
                      physicalLocalizationPossibility.TentativeAt
                        physicalLocalizationEstablishment
                          .fittedCriticalDisorderAndExponentsAreExact
                            .macKinnonKramer1981 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalLocalizationPossibility, physicalLocalizationEstablishment]

theorem
    localization_sources_distinguish_locator_resonances_finite_bars_critical_fits_and_scope :
    PhysicalAndersonRandomLatticeLocatorAt
        physicalAndersonRandomLocatorReadout ∧
      PhysicalAndersonRareResonanceHeavyTailAt
          physicalAndersonHeavyTailReadout ∧
        PhysicalAndersonHighOrderPathConvergenceAt
            physicalAndersonHighOrderReadout ∧
          PhysicalAndersonInverseCubeBoundaryAt
              physicalAndersonInverseCubeReadout ∧
            PhysicalAndersonIsolatedNoDiffusionAt
                physicalAndersonIsolatedNoDiffusionReadout ∧
              PhysicalMacKinnonKramerStabilizedRecursionAt
                  physicalMacKinnonKramerRecursionReadout ∧
                PhysicalMacKinnonKramerSampledTwoDimensionalLocalizationAt
                    physicalMacKinnonKramerTwoDimensionalReadout ∧
                  PhysicalMacKinnonKramerThreeDimensionalCriticalFitAt
                      physicalMacKinnonKramerThreeDimensionalReadout ∧
                    PhysicalMacKinnonKramerConditionalTransportAt
                        physicalMacKinnonKramerTransportReadout ∧
                      ¬physicalLocalizationEstablishment.establishedAt
                        .finiteBarRecursionProvesInfiniteVolumeLocalization
                          .macKinnonKramer1981 := by
  exact
    ⟨physical_anderson_random_locator_retains_self_energy_sign.1,
      physical_anderson_rare_resonance_tail_distinguishes_typical_and_mean.1,
      physical_anderson_short_range_paths_and_inverse_cube_boundary_are_distinct.1,
      physical_anderson_short_range_paths_and_inverse_cube_boundary_are_distinct.2.1,
      physical_anderson_isolated_no_diffusion_does_not_determine_bath_transport.1,
      physical_mackinnon_kramer_finite_recursion_is_stabilized_not_exact_extrapolation.1,
      physical_mackinnon_kramer_two_dimensional_localization_has_unsampled_disorder.1,
      physical_mackinnon_kramer_three_dimensional_critical_fit_retains_error_bars.1,
      physical_mackinnon_kramer_transport_requires_landauer_and_channel_assumptions.1,
      localization_source_overclaims_remain_epistemically_unestablished.2.2.2.2.2.1⟩

end

end Countermodels

end ResolventDecayLocalizationContext

end PhysicsLogic.Framework
