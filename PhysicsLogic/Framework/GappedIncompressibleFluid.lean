import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Gapped Incompressible Quantum Fluids

Laughlin 1983 and Haldane 1983 independently use the same narrow physical
inference. In a declared regime, a selected state describes a quantum fluid.
A paper-local spectral calculation or explicit paper assumption establishes
that its excitation spectrum is gapped. A separate physical interpretation
identifies the gapped fluid as incompressible and says that low-energy
dissipation is suppressed in the selected regime.

The context owns one selected description, fluid, and regime. Its unique
selected model retains those indices and all five proposition-valued relation
families used by this route. Laughlin's calculated gap and Haldane's assumed
parent-fluid gap therefore share a neutral logical shape without erasing their
distinct paper-local meanings.

The module does not define a Landau level, Hall conductance, Jastrow state,
hierarchy state, quasiparticle, fractional charge, mobility gap, disorder,
or topological order. It also does not infer a Hall plateau from
incompressibility.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe uDescription uFluid uRegime uTheory uWorld uDerivation

/--
Proof-free data selected by one gapped-fluid argument. Besides the three
physical indices, the model retains every proposition-valued relation family
used by the shared route.
-/
structure GappedFluidModel
    (Description : Type uDescription)
    (Fluid : Type uFluid)
    (Regime : Type uRegime) where
  description : Description
  fluid : Fluid
  regime : Regime
  validAt : Description → Regime → Prop
  quantumFluidState : Description → Fluid → Regime → Prop
  excitationSpectrumGapped : Description → Fluid → Regime → Prop
  incompressibleQuantumFluid : Fluid → Regime → Prop
  lowEnergyDissipationSuppressed : Fluid → Regime → Prop

/--
The selected description and fluid constrained by one complete gap-to-fluid
route. Satisfaction will require the route, not merely a predicate named
`gapped`.
-/
structure GappedFluidRouteConstraint
    (Description : Type uDescription) (Fluid : Type uFluid) where
  description : Description
  fluid : Fluid

/-!
The source-sensitive constraint retains the ordinary selected-fluid
constraint together with one typed paper-local derivation and an independent
proposition saying whether that derivation obtains. It stores no gap,
incompressibility, or dissipation proof.
-/
structure GappedFluidDerivationConstraint
    (Description : Type uDescription)
    (Fluid : Type uFluid)
    (Derivation : Type uDerivation) where
  fluidConstraint : GappedFluidRouteConstraint Description Fluid
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The scoped fluid phenomenon explained by the completed route. -/
structure IncompressibleLowDissipationFluidPhenomenon
    (Fluid : Type uFluid) where
  fluid : Fluid

/-- The theory using the selected fluid model is kept distinct from it. -/
structure GappedFluidTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Fluid : Type uFluid)
    (Regime : Type uRegime) where
  theory : Theory
  model : GappedFluidModel Description Fluid Regime

/-- The represented physical fluid is kept distinct from model and theory. -/
structure GappedFluidWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Fluid : Type uFluid)
    (Regime : Type uRegime) where
  world : World
  model : GappedFluidModel Description Fluid Regime

/-- Exact claims retained by the shared inference. -/
inductive GappedIncompressibleFluidClaim where
  | selectedGappedFluidSemantics
  | selectedFluidSetup
  | gapEstablishment
  | excitationGap
  | gapInterpretation
  | incompressibleFluid
  | lowEnergyDissipationSuppressed
  | routeApplicable
  | nonvacuousGappedIncompressibleFluid
  | establishedGappedFluid
deriving DecidableEq, Repr

/--
Paper-local interpretation of one selected gapped-fluid model.

Theory use, representation, and the meanings of all shared claims remain
explicit proposition-valued bridges.
-/
structure GappedIncompressibleFluidInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Fluid : Type uFluid)
    (Regime : Type uRegime) where
  theoryUsesGappedFluidModel :
    Theory → GappedFluidModel Description Fluid Regime → Prop
  gappedFluidModelRepresentsWorld :
    GappedFluidModel Description Fluid Regime → World → Prop
  theoryClaim :
    Theory → GappedFluidModel Description Fluid Regime →
      GappedIncompressibleFluidClaim → Prop
  physicalClaim :
    World → GappedFluidModel Description Fluid Regime →
      GappedIncompressibleFluidClaim → Prop

structure GappedIncompressibleFluidContext
    (Description : Type uDescription)
    (Fluid : Type uFluid)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedFluid : Fluid
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  quantumFluidState :
    Description → Fluid → Regime → Prop
  excitationSpectrumGapped :
    Description → Fluid → Regime → Prop
  incompressibleQuantumFluid :
    Fluid → Regime → Prop
  lowEnergyDissipationSuppressed :
    Fluid → Regime → Prop

namespace GappedFluidModel

variable
  {Description : Type uDescription}
  {Fluid : Type uFluid}
  {Regime : Type uRegime}

def GappedFluidSetup
    (model : GappedFluidModel Description Fluid Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.quantumFluidState model.description model.fluid model.regime

/--
Paper-local spectral output. Haldane supplies this as an explicit physical
assumption for a candidate parent fluid; Laughlin obtains it from his
compression and finite-excitation-energy calculation.
-/
def GapEstablishment
    (model : GappedFluidModel Description Fluid Regime) : Prop :=
  model.GappedFluidSetup →
    model.excitationSpectrumGapped
      model.description model.fluid model.regime

/--
The physical interpretation step is separate from the gap statement. This
prevents a bare predicate called `gapped` from definitionally containing
incompressibility or transport behavior.
-/
def GapInterpretation
    (model : GappedFluidModel Description Fluid Regime) : Prop :=
  model.GappedFluidSetup →
    model.excitationSpectrumGapped
        model.description model.fluid model.regime →
      model.incompressibleQuantumFluid model.fluid model.regime ∧
        model.lowEnergyDissipationSuppressed model.fluid model.regime

/-- The typed route constraint selected by this model. -/
def selectedGappedFluidRouteConstraint
    (model : GappedFluidModel Description Fluid Regime) :
    GappedFluidRouteConstraint Description Fluid where
  description := model.description
  fluid := model.fluid

/-- The selected fluid constraint with one paper-local derivation. -/
def selectedGappedFluidDerivationConstraint
    (model : GappedFluidModel Description Fluid Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    GappedFluidDerivationConstraint Description Fluid Derivation where
  fluidConstraint := model.selectedGappedFluidRouteConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected incompressible, low-dissipation fluid phenomenon. -/
def selectedIncompressibleLowDissipationPhenomenon
    (model : GappedFluidModel Description Fluid Regime) :
    IncompressibleLowDissipationFluidPhenomenon Fluid where
  fluid := model.fluid

/--
The model-native stopping point of the shared route. The selected valid
quantum-fluid setup, excitation gap, incompressibility, and suppressed
low-energy dissipation hold together directly instead of only behind the
implication-valued gap and interpretation clauses.
-/
def NonvacuousGappedIncompressibleFluidAt
    (model : GappedFluidModel Description Fluid Regime) : Prop :=
  model.GappedFluidSetup ∧
    model.excitationSpectrumGapped
        model.description model.fluid model.regime ∧
      model.incompressibleQuantumFluid model.fluid model.regime ∧
        model.lowEnergyDissipationSuppressed model.fluid model.regime

def TechnicalRouteApplicable
    (model : GappedFluidModel Description Fluid Regime) : Prop :=
  model.GappedFluidSetup ∧
    model.GapEstablishment ∧
      model.GapInterpretation

end GappedFluidModel

namespace GappedIncompressibleFluidContext

variable
  {Description : Type uDescription}
  {Fluid : Type uFluid}
  {Regime : Type uRegime}
  (context :
    GappedIncompressibleFluidContext Description Fluid Regime)

def modelAt
    (description : Description) (fluid : Fluid) (regime : Regime) :
    GappedFluidModel Description Fluid Regime :=
  {
    description := description
    fluid := fluid
    regime := regime
    validAt := context.validity.validAt
    quantumFluidState := context.quantumFluidState
    excitationSpectrumGapped := context.excitationSpectrumGapped
    incompressibleQuantumFluid := context.incompressibleQuantumFluid
    lowEnergyDissipationSuppressed :=
      context.lowEnergyDissipationSuppressed
  }

/-- The unique description, fluid, and regime selected by one paper route. -/
def selectedModel :
    GappedFluidModel Description Fluid Regime :=
  context.modelAt
    context.selectedDescription context.selectedFluid context.selectedRegime

/--
The selected model retains the context's complete route-defining semantics at
the three physical indices owned by that context.
-/
def SelectedGappedFluidSemanticsAt
    (model : GappedFluidModel Description Fluid Regime) : Prop :=
  model = context.selectedModel

def GappedFluidSetupAt
    (_context :
      GappedIncompressibleFluidContext Description Fluid Regime)
    (model : GappedFluidModel Description Fluid Regime) : Prop :=
  model.GappedFluidSetup

/--
The pre-gap content of a selected fluid model: exact paper-local semantics and
a valid description of the selected quantum fluid in its declared regime.
Gap establishment, incompressibility, and dissipation suppression are not
included.
-/
def SelectedGappedFluidModelSetupAt
    (model : GappedFluidModel Description Fluid Regime) : Prop :=
  context.SelectedGappedFluidSemanticsAt model ∧
    context.GappedFluidSetupAt model

def GapEstablishmentAt
    (_context :
      GappedIncompressibleFluidContext Description Fluid Regime)
    (model : GappedFluidModel Description Fluid Regime) : Prop :=
  model.GapEstablishment

def GapInterpretationAt
    (_context :
      GappedIncompressibleFluidContext Description Fluid Regime)
    (model : GappedFluidModel Description Fluid Regime) : Prop :=
  model.GapInterpretation

def GappedIncompressibleFluidRouteApplicableAt
    (model : GappedFluidModel Description Fluid Regime) : Prop :=
  context.SelectedGappedFluidSemanticsAt model ∧
    model.TechnicalRouteApplicable

def EstablishedGappedIncompressibleFluidAt
    (model : GappedFluidModel Description Fluid Regime) : Prop :=
  context.SelectedGappedFluidSemanticsAt model ∧
    model.NonvacuousGappedIncompressibleFluidAt

/--
Structural-explanation semantics for the complete selected gap-to-fluid
route. A candidate satisfies the typed constraint only when it is the exact
selected model and both gap establishment and the paper-local physical
interpretation are applicable.
-/
def toStructuralExplanationContext
    (model : GappedFluidModel Description Fluid Regime) :
    StructuralExplanationContext
      (GappedFluidModel Description Fluid Regime)
      (GappedFluidRouteConstraint Description Fluid)
      (IncompressibleLowDissipationFluidPhenomenon Fluid)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedGappedFluidRouteConstraint ∧
        regime = model.regime ∧
          context.GappedIncompressibleFluidRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedIncompressibleLowDissipationPhenomenon ∧
        regime = model.regime ∧
          candidate.incompressibleQuantumFluid phenomenon.fluid regime ∧
            candidate.lowEnergyDissipationSuppressed phenomenon.fluid regime

/--
The complete selected gap-to-fluid route structurally explains its scoped
incompressible, low-dissipation phenomenon.
-/
def DirectStructuralGappedFluidExplanationAt
    (model : GappedFluidModel Description Fluid Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedIncompressibleLowDissipationPhenomenon model.regime

/-!
Source-sensitive structural semantics. The selected fluid model, technical
route, and explained phenomenon agree with the ordinary projection, while
constraint satisfaction additionally requires one independently realized
paper-local derivation. This prevents Laughlin's calculated compression gap
from being identified with Haldane's assumed parent-fluid gap.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : GappedFluidModel Description Fluid Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (GappedFluidModel Description Fluid Regime)
      (GappedFluidDerivationConstraint Description Fluid Derivation)
      (IncompressibleLowDissipationFluidPhenomenon Fluid)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedGappedFluidDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.GappedIncompressibleFluidRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedIncompressibleLowDissipationPhenomenon ∧
        regime = model.regime ∧
          candidate.incompressibleQuantumFluid phenomenon.fluid regime ∧
            candidate.lowEnergyDissipationSuppressed phenomenon.fluid regime

/-- A source-sensitive explanation of the selected gapped-fluid phenomenon. -/
def DirectSourceStructuralGappedFluidExplanationAt
    (model : GappedFluidModel Description Fluid Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedIncompressibleLowDissipationPhenomenon model.regime

theorem established_gapped_fluid_iff_selected_nonvacuous_semantics
    (model : GappedFluidModel Description Fluid Regime) :
    context.EstablishedGappedIncompressibleFluidAt model ↔
      context.SelectedGappedFluidSemanticsAt model ∧
        model.NonvacuousGappedIncompressibleFluidAt :=
  Iff.rfl

def gappedFluidTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : GappedFluidModel Description Fluid Regime) :
    GappedFluidTheory Theory Description Fluid Regime :=
  ⟨theory, model⟩

def gappedFluidWorldAt
    {World : Type uWorld}
    (world : World)
    (model : GappedFluidModel Description Fluid Regime) :
    GappedFluidWorld World Description Fluid Regime :=
  ⟨world, model⟩

def SharedClaimHoldsAt
    (model : GappedFluidModel Description Fluid Regime) :
    GappedIncompressibleFluidClaim → Prop
  | .selectedGappedFluidSemantics =>
      context.SelectedGappedFluidSemanticsAt model
  | .selectedFluidSetup =>
      context.GappedFluidSetupAt model
  | .gapEstablishment =>
      context.GapEstablishmentAt model
  | .excitationGap =>
      model.excitationSpectrumGapped
        model.description model.fluid model.regime
  | .gapInterpretation =>
      context.GapInterpretationAt model
  | .incompressibleFluid =>
      model.incompressibleQuantumFluid model.fluid model.regime
  | .lowEnergyDissipationSuppressed =>
      model.lowEnergyDissipationSuppressed model.fluid model.regime
  | .routeApplicable =>
      context.GappedIncompressibleFluidRouteApplicableAt model
  | .nonvacuousGappedIncompressibleFluid =>
      model.NonvacuousGappedIncompressibleFluidAt
  | .establishedGappedFluid =>
      context.EstablishedGappedIncompressibleFluidAt model

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GappedIncompressibleFluidInterpretation
        Theory World Description Fluid Regime) :
    TheoryModelContext
      (GappedFluidWorld World Description Fluid Regime)
      (GappedFluidTheory Theory Description Fluid Regime)
      (GappedFluidModel Description Fluid Regime)
      GappedIncompressibleFluidClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedGappedFluidModelSetupAt model ∧
        interpretation.theoryUsesGappedFluidModel theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedGappedFluidModelSetupAt model ∧
        interpretation.gappedFluidModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ :=
    context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesGappedFluidModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim
        theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.gappedFluidModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GappedIncompressibleFluidInterpretation
        Theory World Description Fluid Regime)
    (theory : Theory) (world : World)
    (model : GappedFluidModel Description Fluid Regime) : Prop :=
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory
        model (gappedFluidTheoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (gappedFluidWorldAt world model) ())

def TheoryModelGroundedGappedIncompressibleFluidAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GappedIncompressibleFluidInterpretation
        Theory World Description Fluid Regime)
    (theory : Theory) (world : World)
    (model : GappedFluidModel Description Fluid Regime) : Prop :=
  context.EstablishedGappedIncompressibleFluidAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_gap_and_interpretation_make_route_applicable
    (model : GappedFluidModel Description Fluid Regime)
    (selected : context.SelectedGappedFluidSemanticsAt model)
    (setup : context.GappedFluidSetupAt model)
    (gap : context.GapEstablishmentAt model)
    (interpretation : context.GapInterpretationAt model) :
    context.GappedIncompressibleFluidRouteApplicableAt model :=
  ⟨selected, setup, gap, interpretation⟩

theorem applicable_route_establishes_gapped_incompressible_fluid
    (model : GappedFluidModel Description Fluid Regime)
    (applicable :
      context.GappedIncompressibleFluidRouteApplicableAt model) :
    context.EstablishedGappedIncompressibleFluidAt model := by
  rcases applicable with ⟨selected, setup, gapCalculation, bridge⟩
  have gap := gapCalculation setup
  have outputs := bridge setup gap
  exact ⟨selected, setup, gap, outputs.1, outputs.2⟩

/--
Only the complete selected route, including its physical interpretation,
realizes the structural explanation of the fluid phenomenon.
-/
theorem applicable_route_realizes_structural_gapped_fluid_explanation
    (model : GappedFluidModel Description Fluid Regime)
    (applicable :
      context.GappedIncompressibleFluidRouteApplicableAt model) :
    context.DirectStructuralGappedFluidExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedGappedFluidRouteConstraint
        model.selectedIncompressibleLowDissipationPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_gapped_incompressible_fluid
        candidate candidateRoute
    exact ⟨rfl, rfl, rfl, established.2.2.2.1, established.2.2.2.2⟩

/-!
A realized paper-local derivation and complete applicable route yield the
source-sensitive structural explanation directly. No established shared
gapped-fluid endpoint or ordinary explanation is consumed.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_gapped_fluid_explanation
    {model : GappedFluidModel Description Fluid Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.GappedIncompressibleFluidRouteApplicableAt model) :
    context.DirectSourceStructuralGappedFluidExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedGappedFluidDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedIncompressibleLowDissipationPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, _source, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_gapped_incompressible_fluid
        candidate candidateRoute
    exact ⟨rfl, rfl, rfl, established.2.2.2.1, established.2.2.2.2⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_gapped_fluid_explanation_exposes_derivation
    {model : GappedFluidModel Description Fluid Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralGappedFluidExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/-- Source-sensitive explanation entails the ordinary route explanation. -/
theorem source_structural_gapped_fluid_explanation_entails_ordinary_explanation
    {model : GappedFluidModel Description Fluid Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralGappedFluidExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralGappedFluidExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context.applicable_route_realizes_structural_gapped_fluid_explanation
      model satisfied.2.2.2.2

/-- Structural explanation entails the selected physical fluid outputs. -/
theorem structural_gapped_fluid_explanation_entails_fluid_phenomenon
    {model : GappedFluidModel Description Fluid Regime}
    (explanation : context.DirectStructuralGappedFluidExplanationAt model) :
    model.incompressibleQuantumFluid model.fluid model.regime ∧
      model.lowEnergyDissipationSuppressed model.fluid model.regime := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedIncompressibleLowDissipationPhenomenon model.regime
          explanation
  exact obtains.2.2.2

theorem established_gapped_fluid_exhibits_nonvacuous_gapped_incompressible_fluid
    (model : GappedFluidModel Description Fluid Regime)
    (established :
      context.EstablishedGappedIncompressibleFluidAt model) :
    model.NonvacuousGappedIncompressibleFluidAt :=
  established.2

theorem established_gapped_fluid_exposes_selected_semantics
    (model : GappedFluidModel Description Fluid Regime)
    (established :
      context.EstablishedGappedIncompressibleFluidAt model) :
    context.SelectedGappedFluidSemanticsAt model :=
  established.1

theorem established_gapped_fluid_exposes_complete_route
    (model : GappedFluidModel Description Fluid Regime)
    (established :
      context.EstablishedGappedIncompressibleFluidAt model) :
    context.GappedIncompressibleFluidRouteApplicableAt model := by
  exact
    ⟨established.1, established.2.1,
      (fun _setup => established.2.2.1),
      (fun _setup _gap =>
        ⟨established.2.2.2.1, established.2.2.2.2⟩)⟩

/-- An established gapped-fluid result reconstructs its structural route. -/
theorem established_gapped_fluid_realizes_structural_explanation
    (model : GappedFluidModel Description Fluid Regime)
    (established :
      context.EstablishedGappedIncompressibleFluidAt model) :
    context.DirectStructuralGappedFluidExplanationAt model :=
  context.applicable_route_realizes_structural_gapped_fluid_explanation
    model
      (context.established_gapped_fluid_exposes_complete_route
        model established)

theorem established_gapped_fluid_exposes_setup
    (model : GappedFluidModel Description Fluid Regime)
    (established :
      context.EstablishedGappedIncompressibleFluidAt model) :
    context.GappedFluidSetupAt model :=
  established.2.1

theorem established_gapped_fluid_exposes_gap_and_interpretation
    (model : GappedFluidModel Description Fluid Regime)
    (established :
      context.EstablishedGappedIncompressibleFluidAt model) :
    model.excitationSpectrumGapped
        model.description model.fluid model.regime ∧
      context.GapInterpretationAt model :=
  ⟨established.2.2.1,
    fun _setup _gap =>
      ⟨established.2.2.2.1, established.2.2.2.2⟩⟩

theorem established_gapped_fluid_exposes_physical_outputs
    (model : GappedFluidModel Description Fluid Regime)
    (established :
      context.EstablishedGappedIncompressibleFluidAt model) :
    model.incompressibleQuantumFluid model.fluid model.regime ∧
      model.lowEnergyDissipationSuppressed model.fluid model.regime :=
  ⟨established.2.2.2.1, established.2.2.2.2⟩

theorem established_gapped_fluid_realizes_every_shared_claim
    (model : GappedFluidModel Description Fluid Regime)
    (established :
      context.EstablishedGappedIncompressibleFluidAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  have route :=
    context.established_gapped_fluid_exposes_complete_route
      model established
  intro claim
  cases claim with
  | selectedGappedFluidSemantics => exact established.1
  | selectedFluidSetup => exact established.2.1
  | gapEstablishment => exact route.2.2.1
  | excitationGap => exact established.2.2.1
  | gapInterpretation => exact route.2.2.2
  | incompressibleFluid => exact established.2.2.2.1
  | lowEnergyDissipationSuppressed => exact established.2.2.2.2
  | routeApplicable => exact route
  | nonvacuousGappedIncompressibleFluid =>
      exact established.2
  | establishedGappedFluid => exact established

/--
Ground an exact selected fluid model from its pre-gap physical setup,
paper-local theory use and world representation, and explicit claim-transfer
bridges. The gap calculation or assumption, its physical interpretation,
incompressibility, and dissipation suppression remain in the technical route.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GappedIncompressibleFluidInterpretation
        Theory World Description Fluid Regime)
    (theory : Theory) (world : World)
    (model : GappedFluidModel Description Fluid Regime)
    (setup : context.SelectedGappedFluidModelSetupAt model)
    (theoryUses :
      interpretation.theoryUsesGappedFluidModel theory model)
    (represents :
      interpretation.gappedFluidModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (gappedFluidTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (gappedFluidWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUses⟩
    · intro claim modelClaim
      exact ⟨theoryUses, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, setup, represents⟩
    · intro claim modelClaim
      exact ⟨represents, physicalTransfer claim modelClaim⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      GappedIncompressibleFluidInterpretation
        Theory World Description Fluid Regime}
    {theory : Theory} {world : World}
    {model : GappedFluidModel Description Fluid Regime}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedGappedFluidModelSetupAt model :=
  grounding.1.1.2.1

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GappedIncompressibleFluidInterpretation
        Theory World Description Fluid Regime)
    (theory : Theory) (world : World)
    (model : GappedFluidModel Description Fluid Regime)
    (established :
      context.EstablishedGappedIncompressibleFluidAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedGappedIncompressibleFluidAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_gapped_fluid_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      GappedIncompressibleFluidInterpretation
        Theory World Description Fluid Regime}
    {theory : Theory} {world : World}
    {model : GappedFluidModel Description Fluid Regime}
    (grounded :
      context.TheoryModelGroundedGappedIncompressibleFluidAt
        interpretation theory world model) :
    context.GappedIncompressibleFluidRouteApplicableAt model :=
  context.established_gapped_fluid_exposes_complete_route
    model grounded.1

theorem grounded_gapped_fluid_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      GappedIncompressibleFluidInterpretation
        Theory World Description Fluid Regime}
    {theory : Theory} {world : World}
    {model : GappedFluidModel Description Fluid Regime}
    (grounded :
      context.TheoryModelGroundedGappedIncompressibleFluidAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_gapped_fluid_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GappedIncompressibleFluidInterpretation
        Theory World Description Fluid Regime)
    (theory : Theory) (world : World)
    (model : GappedFluidModel Description Fluid Regime)
    (grounded :
      context.TheoryModelGroundedGappedIncompressibleFluidAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (gappedFluidTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (gappedFluidWorldAt world model) claim () := by
  intro claim
  have modelClaims :=
    context.established_gapped_fluid_realizes_every_shared_claim
      model grounded.1
  exact
    ⟨grounded.2.1.2 claim (modelClaims claim),
      grounded.2.2.2 claim (modelClaims claim)⟩

namespace Countermodels

inductive TestDescription where
  | selected
  | other
deriving DecidableEq

inductive TestFluid where
  | selected
deriving DecidableEq

inductive TestRegime where
  | selected
  | other
deriving DecidableEq

def setupWithoutGap :
    GappedIncompressibleFluidContext
      TestDescription TestFluid TestRegime where
  selectedDescription := .selected
  selectedFluid := .selected
  selectedRegime := .selected
  validity :=
    { validAt := fun description regime =>
        description = .selected ∧ regime = .selected }
  quantumFluidState := fun description _ regime =>
    description = .selected ∧ regime = .selected
  excitationSpectrumGapped := fun _ _ _ => False
  incompressibleQuantumFluid := fun _ _ => False
  lowEnergyDissipationSuppressed := fun _ _ => False

def setupWithoutGapModel :
    GappedFluidModel TestDescription TestFluid TestRegime :=
  setupWithoutGap.selectedModel

theorem a_quantum_fluid_setup_does_not_supply_an_excitation_gap :
    setupWithoutGap.GappedFluidSetupAt setupWithoutGapModel ∧
      ¬setupWithoutGapModel.excitationSpectrumGapped
        setupWithoutGapModel.description setupWithoutGapModel.fluid
          setupWithoutGapModel.regime := by
  exact ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, id⟩

structure ReducedGapInterpretationReadout where
  excitationGap : Nat
  compressionResponse : Nat
  dissipativeResponse : Nat

def unbridgedGappedFluidReadout : ReducedGapInterpretationReadout where
  excitationGap := 1
  compressionResponse := 1
  dissipativeResponse := 1

def gapWithoutInterpretation :
    GappedIncompressibleFluidContext
      TestDescription TestFluid TestRegime where
  selectedDescription := .selected
  selectedFluid := .selected
  selectedRegime := .selected
  validity :=
    { validAt := fun _ _ => True }
  quantumFluidState := fun _ _ _ => True
  excitationSpectrumGapped := fun _ _ _ =>
    0 < unbridgedGappedFluidReadout.excitationGap
  incompressibleQuantumFluid := fun _ _ =>
    unbridgedGappedFluidReadout.compressionResponse = 0
  lowEnergyDissipationSuppressed := fun _ _ =>
    unbridgedGappedFluidReadout.dissipativeResponse = 0

def gapWithoutInterpretationModel :
    GappedFluidModel TestDescription TestFluid TestRegime :=
  gapWithoutInterpretation.selectedModel

theorem an_excitation_gap_does_not_definitionally_supply_fluid_interpretation :
    gapWithoutInterpretationModel.excitationSpectrumGapped
        gapWithoutInterpretationModel.description
          gapWithoutInterpretationModel.fluid
            gapWithoutInterpretationModel.regime ∧
      ¬gapWithoutInterpretationModel.incompressibleQuantumFluid
        gapWithoutInterpretationModel.fluid
          gapWithoutInterpretationModel.regime ∧
      ¬gapWithoutInterpretationModel.lowEnergyDissipationSuppressed
        gapWithoutInterpretationModel.fluid
          gapWithoutInterpretationModel.regime := by
  refine ⟨?_, ?_, ?_⟩
  · change 0 < (1 : Nat)
    decide
  · intro incompressible
    have impossible : (1 : Nat) = 0 := incompressible
    exact Nat.noConfusion impossible
  · intro suppressed
    have impossible : (1 : Nat) = 0 := suppressed
    exact Nat.noConfusion impossible

/--
A valid selected quantum-fluid setup and established excitation gap do not
structurally explain incompressibility or suppressed dissipation without the
paper-local physical interpretation bridge.
-/
theorem excitation_gap_without_physical_interpretation_does_not_structurally_explain_fluid_outputs :
    gapWithoutInterpretation.GappedFluidSetupAt
        gapWithoutInterpretationModel ∧
      gapWithoutInterpretation.GapEstablishmentAt
          gapWithoutInterpretationModel ∧
        ¬gapWithoutInterpretation.GapInterpretationAt
            gapWithoutInterpretationModel ∧
          ¬gapWithoutInterpretation.DirectStructuralGappedFluidExplanationAt
            gapWithoutInterpretationModel := by
  have setup :
      gapWithoutInterpretation.GappedFluidSetupAt
        gapWithoutInterpretationModel :=
    ⟨trivial, trivial⟩
  have gap :
      gapWithoutInterpretation.GapEstablishmentAt
        gapWithoutInterpretationModel :=
    fun _setup => by
      change 0 < (1 : Nat)
      decide
  have noInterpretation :
      ¬gapWithoutInterpretation.GapInterpretationAt
        gapWithoutInterpretationModel := by
    intro interpretation
    have positiveGap :
        gapWithoutInterpretationModel.excitationSpectrumGapped
          gapWithoutInterpretationModel.description
            gapWithoutInterpretationModel.fluid
              gapWithoutInterpretationModel.regime := by
      change 0 < (1 : Nat)
      decide
    have impossible : (1 : Nat) = 0 :=
      (interpretation setup positiveGap).1
    exact Nat.noConfusion impossible
  refine ⟨setup, gap, noInterpretation, ?_⟩
  intro explanation
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (gapWithoutInterpretation.toStructuralExplanationContext
        gapWithoutInterpretationModel)
      gapWithoutInterpretationModel
      gapWithoutInterpretationModel.selectedIncompressibleLowDissipationPhenomenon
      gapWithoutInterpretationModel.regime explanation
  have impossible : (1 : Nat) = 0 := obtains.2.2.2.1
  exact Nat.noConfusion impossible

def outputsWithoutDissipation :
    GappedIncompressibleFluidContext
      TestDescription TestFluid TestRegime where
  selectedDescription := .selected
  selectedFluid := .selected
  selectedRegime := .selected
  validity :=
    { validAt := fun _ _ => True }
  quantumFluidState := fun _ _ _ => True
  excitationSpectrumGapped := fun _ _ _ => True
  incompressibleQuantumFluid := fun _ _ => True
  lowEnergyDissipationSuppressed := fun _ _ => False

def outputsWithoutDissipationModel :
    GappedFluidModel TestDescription TestFluid TestRegime :=
  outputsWithoutDissipation.selectedModel

theorem incompressibility_does_not_by_itself_supply_dissipation_suppression :
    outputsWithoutDissipationModel.incompressibleQuantumFluid
        outputsWithoutDissipationModel.fluid
          outputsWithoutDissipationModel.regime ∧
      ¬outputsWithoutDissipationModel.lowEnergyDissipationSuppressed
        outputsWithoutDissipationModel.fluid
          outputsWithoutDissipationModel.regime := by
  exact ⟨trivial, id⟩

def falseSetup :
    GappedIncompressibleFluidContext
      TestDescription TestFluid TestRegime where
  selectedDescription := .selected
  selectedFluid := .selected
  selectedRegime := .selected
  validity :=
    { validAt := fun _ _ => False }
  quantumFluidState := fun _ _ _ => False
  excitationSpectrumGapped := fun _ _ _ => False
  incompressibleQuantumFluid := fun _ _ => False
  lowEnergyDissipationSuppressed := fun _ _ => False

def falseSetupModel :
    GappedFluidModel TestDescription TestFluid TestRegime :=
  falseSetup.selectedModel

theorem implication_valued_gap_and_interpretation_without_setup_are_not_applicable :
    falseSetup.GapEstablishmentAt falseSetupModel ∧
      falseSetup.GapInterpretationAt falseSetupModel ∧
      ¬falseSetup.GappedIncompressibleFluidRouteApplicableAt
        falseSetupModel := by
  constructor
  · intro setup
    exact False.elim setup.1
  constructor
  · intro setup
    exact False.elim setup.1
  · intro applicable
    exact applicable.2.1.1

theorem implication_valued_gap_and_interpretation_without_setup_are_not_directly_nonvacuous :
    falseSetup.GapEstablishmentAt falseSetupModel ∧
      falseSetup.GapInterpretationAt falseSetupModel ∧
        ¬falseSetupModel.NonvacuousGappedIncompressibleFluidAt := by
  refine
    ⟨implication_valued_gap_and_interpretation_without_setup_are_not_applicable.1,
      implication_valued_gap_and_interpretation_without_setup_are_not_applicable.2.1,
      ?_⟩
  intro direct
  exact direct.1.1

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def establishedContext :
    GappedIncompressibleFluidContext
      TestDescription TestFluid TestRegime where
  selectedDescription := .selected
  selectedFluid := .selected
  selectedRegime := .selected
  validity :=
    { validAt := fun _ _ => True }
  quantumFluidState := fun _ _ _ => True
  excitationSpectrumGapped := fun _ _ _ => True
  incompressibleQuantumFluid := fun _ _ => True
  lowEnergyDissipationSuppressed := fun _ _ => True

def establishedModel :
    GappedFluidModel TestDescription TestFluid TestRegime :=
  establishedContext.selectedModel

/-!
The complete selected route, established gapped-fluid endpoint, ordinary
structural explanation, and physical phenomenon do not determine whether a
paper-local derivation obtained.
-/
theorem
    completed_gapped_fluid_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    establishedContext.GappedIncompressibleFluidRouteApplicableAt
        establishedModel ∧
      establishedContext.EstablishedGappedIncompressibleFluidAt
          establishedModel ∧
        establishedContext.DirectStructuralGappedFluidExplanationAt
            establishedModel ∧
          (establishedModel.incompressibleQuantumFluid
              establishedModel.fluid establishedModel.regime ∧
            establishedModel.lowEnergyDissipationSuppressed
              establishedModel.fluid establishedModel.regime) ∧
            ¬establishedContext.DirectSourceStructuralGappedFluidExplanationAt
              establishedModel () (fun _ : Unit => False) := by
  have applicable :
      establishedContext.GappedIncompressibleFluidRouteApplicableAt
        establishedModel :=
    establishedContext
      |>.setup_gap_and_interpretation_make_route_applicable
        establishedModel rfl ⟨trivial, trivial⟩
          (fun _ => trivial)
          (fun _ _ => ⟨trivial, trivial⟩)
  have established :=
    establishedContext
      |>.applicable_route_establishes_gapped_incompressible_fluid
        establishedModel applicable
  have ordinary :=
    establishedContext
      |>.applicable_route_realizes_structural_gapped_fluid_explanation
        establishedModel applicable
  have phenomenon :=
    establishedContext
      |>.structural_gapped_fluid_explanation_entails_fluid_phenomenon
        ordinary
  refine ⟨applicable, established, ordinary, phenomenon, ?_⟩
  intro sourced
  exact
    establishedContext
      |>.source_structural_gapped_fluid_explanation_exposes_derivation sourced

def rejectingInterpretation :
    GappedIncompressibleFluidInterpretation
      TestTheory TestWorld TestDescription TestFluid TestRegime where
  theoryUsesGappedFluidModel := fun _ _ => False
  gappedFluidModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_gapped_fluid_does_not_supply_theory_model_grounding :
    establishedContext.EstablishedGappedIncompressibleFluidAt
        establishedModel ∧
      ¬establishedContext.TheoryModelGroundingAt
        rejectingInterpretation .selected .selected establishedModel := by
  constructor
  · exact
      establishedContext
        |>.applicable_route_establishes_gapped_incompressible_fluid
          establishedModel
          (establishedContext
            |>.setup_gap_and_interpretation_make_route_applicable
              establishedModel rfl ⟨trivial, trivial⟩
                (fun _ => trivial)
                (fun _ _ => ⟨trivial, trivial⟩))
  · intro grounding
    exact grounding.1.1.2.2

def declaringInterpretation :
    GappedIncompressibleFluidInterpretation
      TestTheory TestWorld TestDescription TestFluid TestRegime where
  theoryUsesGappedFluidModel := fun _ _ => True
  gappedFluidModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem exact_selection_without_fluid_setup_cannot_ground_model :
    falseSetup.SelectedGappedFluidSemanticsAt falseSetupModel ∧
      ¬falseSetup.TheoryModelGroundingAt
        declaringInterpretation .selected .selected falseSetupModel := by
  constructor
  · rfl
  · intro grounding
    exact
      (falseSetup
        |>.theory_model_grounding_exposes_selected_setup grounding).2.1

def declaredGroundingWithoutGappedFluidRoute :
    setupWithoutGap.TheoryModelGroundingAt
      declaringInterpretation .selected .selected
        setupWithoutGapModel := by
  apply
    setupWithoutGap.theory_model_inputs_establish_grounding
      declaringInterpretation .selected .selected setupWithoutGapModel
  · exact ⟨rfl, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_gapped_fluid_route :
    setupWithoutGap.TheoryModelGroundingAt
        declaringInterpretation .selected .selected
          setupWithoutGapModel ∧
      ¬setupWithoutGap.GappedIncompressibleFluidRouteApplicableAt
        setupWithoutGapModel := by
  refine ⟨declaredGroundingWithoutGappedFluidRoute, ?_⟩
  intro route
  exact route.2.2.1 route.2.1

theorem inhabited_gapped_fluid_setup_can_be_grounded_without_gap_outputs :
    setupWithoutGap.SelectedGappedFluidModelSetupAt setupWithoutGapModel ∧
      setupWithoutGap.TheoryModelGroundingAt
          declaringInterpretation .selected .selected setupWithoutGapModel ∧
        ¬setupWithoutGap.GappedIncompressibleFluidRouteApplicableAt
            setupWithoutGapModel ∧
          ¬setupWithoutGapModel.NonvacuousGappedIncompressibleFluidAt := by
  refine
    ⟨⟨rfl, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩,
      declaredGroundingWithoutGappedFluidRoute,
      theory_model_grounding_does_not_supply_gapped_fluid_route.2, ?_⟩
  intro direct
  exact direct.2.1

theorem theory_and_world_claims_do_not_reconstruct_the_missing_fluid_route :
    (∀ claim,
        (falseSetup.toTheoryModelContext declaringInterpretation).theoryEntails
          (gappedFluidTheoryAt .selected falseSetupModel) claim ()) ∧
      (∀ claim,
        (falseSetup.toTheoryModelContext declaringInterpretation).trueIn
          (gappedFluidWorldAt .selected falseSetupModel) claim ()) ∧
      ¬falseSetup.GappedIncompressibleFluidRouteApplicableAt
        falseSetupModel := by
  refine ⟨?_, ?_, ?_⟩
  · intro claim
    exact ⟨trivial, trivial⟩
  · intro claim
    exact ⟨trivial, trivial⟩
  · intro route
    exact route.2.1.1

/--
A finite witness of the Laughlin-Haldane shared route: a valid selected
description represents a quantum fluid with a gapped excitation spectrum,
interpreted as incompressible with suppressed low-energy dissipation.
-/
def selectedSemanticsContext :
    GappedIncompressibleFluidContext Bool Bool Bool where
  selectedDescription := false
  selectedFluid := false
  selectedRegime := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  quantumFluidState := fun description fluid regime =>
    description = false ∧ fluid = false ∧ regime = false
  excitationSpectrumGapped := fun description fluid regime =>
    description = false ∧ fluid = false ∧ regime = false
  incompressibleQuantumFluid := fun fluid regime =>
    fluid = false ∧ regime = false
  lowEnergyDissipationSuppressed := fun fluid regime =>
    fluid = false ∧ regime = false

def selectedSemanticsModel : GappedFluidModel Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedDescriptionModel : GappedFluidModel Bool Bool Bool :=
  { selectedSemanticsModel with description := true }

def changedFluidModel : GappedFluidModel Bool Bool Bool :=
  { selectedSemanticsModel with fluid := true }

def changedRegimeModel : GappedFluidModel Bool Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedValidityModel : GappedFluidModel Bool Bool Bool :=
  { selectedSemanticsModel with validAt := fun _ _ => False }

def changedQuantumFluidStateModel : GappedFluidModel Bool Bool Bool :=
  { selectedSemanticsModel with quantumFluidState := fun _ _ _ => False }

def changedExcitationGapModel : GappedFluidModel Bool Bool Bool :=
  { selectedSemanticsModel with
      excitationSpectrumGapped := fun _ _ _ => False }

def changedIncompressibilityModel : GappedFluidModel Bool Bool Bool :=
  { selectedSemanticsModel with
      incompressibleQuantumFluid := fun _ _ => False }

def changedDissipationModel : GappedFluidModel Bool Bool Bool :=
  { selectedSemanticsModel with
      lowEnergyDissipationSuppressed := fun _ _ => False }

theorem selected_semantics_model_has_nonvacuous_gapped_fluid_route :
    selectedSemanticsContext.EstablishedGappedIncompressibleFluidAt
        selectedSemanticsModel ∧
      selectedSemanticsModel.excitationSpectrumGapped
          selectedSemanticsModel.description selectedSemanticsModel.fluid
          selectedSemanticsModel.regime ∧
      selectedSemanticsModel.incompressibleQuantumFluid
          selectedSemanticsModel.fluid selectedSemanticsModel.regime ∧
      selectedSemanticsModel.lowEnergyDissipationSuppressed
        selectedSemanticsModel.fluid selectedSemanticsModel.regime := by
  simp [
    GappedIncompressibleFluidContext.EstablishedGappedIncompressibleFluidAt,
    GappedIncompressibleFluidContext.SelectedGappedFluidSemanticsAt,
    GappedFluidModel.NonvacuousGappedIncompressibleFluidAt,
    GappedFluidModel.GappedFluidSetup,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem all_three_selected_gapped_fluid_indices_are_semantically_active :
    selectedSemanticsContext.GappedFluidSetupAt selectedSemanticsModel ∧
      (¬selectedSemanticsContext.GappedFluidSetupAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.GappedFluidSetupAt changedFluidModel) ∧
      ¬selectedSemanticsContext.GappedFluidSetupAt changedRegimeModel := by
  simp [GappedIncompressibleFluidContext.GappedFluidSetupAt,
    GappedFluidModel.GappedFluidSetup,
    changedDescriptionModel, changedFluidModel, changedRegimeModel,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem all_five_gapped_fluid_relations_change_route_used_semantics :
    (selectedSemanticsModel.validAt selectedSemanticsModel.description
        selectedSemanticsModel.regime ∧
      ¬changedValidityModel.validAt changedValidityModel.description
        changedValidityModel.regime) ∧
    (selectedSemanticsModel.quantumFluidState selectedSemanticsModel.description
        selectedSemanticsModel.fluid selectedSemanticsModel.regime ∧
      ¬changedQuantumFluidStateModel.quantumFluidState
        changedQuantumFluidStateModel.description
        changedQuantumFluidStateModel.fluid
        changedQuantumFluidStateModel.regime) ∧
    (selectedSemanticsModel.excitationSpectrumGapped
        selectedSemanticsModel.description selectedSemanticsModel.fluid
        selectedSemanticsModel.regime ∧
      ¬changedExcitationGapModel.excitationSpectrumGapped
        changedExcitationGapModel.description changedExcitationGapModel.fluid
        changedExcitationGapModel.regime) ∧
    (selectedSemanticsModel.incompressibleQuantumFluid
        selectedSemanticsModel.fluid selectedSemanticsModel.regime ∧
      ¬changedIncompressibilityModel.incompressibleQuantumFluid
        changedIncompressibilityModel.fluid
        changedIncompressibilityModel.regime) ∧
    (selectedSemanticsModel.lowEnergyDissipationSuppressed
        selectedSemanticsModel.fluid selectedSemanticsModel.regime ∧
      ¬changedDissipationModel.lowEnergyDissipationSuppressed
        changedDissipationModel.fluid changedDissipationModel.regime) := by
  simp [changedValidityModel, changedQuantumFluidStateModel,
    changedExcitationGapModel, changedIncompressibilityModel,
    changedDissipationModel, selectedSemanticsModel,
    selectedSemanticsContext, selectedModel, modelAt]

theorem selected_gapped_fluid_indices_are_distinct :
    selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedFluidModel) ∧
      ¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.description) equal
    simp [changedDescriptionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.fluid) equal
    simp [changedFluidModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_gapped_fluid_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedValidityModel) ∧
      (¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedQuantumFluidStateModel) ∧
      (¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedExcitationGapModel) ∧
      (¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedIncompressibilityModel) ∧
      ¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedDissipationModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg (fun model => model.validAt false false) selected
    simp [changedValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.quantumFluidState false false false)
        selected
    simp [changedQuantumFluidStateModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.excitationSpectrumGapped false false false)
        selected
    simp [changedExcitationGapModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.incompressibleQuantumFluid false false)
        selected
    simp [changedIncompressibilityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.lowEnergyDissipationSuppressed false false)
        selected
    simp [changedDissipationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse

theorem selected_gapped_fluid_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedFluidModel) ∧
      ¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedRegimeModel) ∧
    ((¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedValidityModel) ∧
      (¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedQuantumFluidStateModel) ∧
      (¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedExcitationGapModel) ∧
      (¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedIncompressibilityModel) ∧
      ¬selectedSemanticsContext.SelectedGappedFluidSemanticsAt
        changedDissipationModel) :=
  ⟨selected_gapped_fluid_indices_are_distinct,
    selected_gapped_fluid_relations_are_not_semantically_inert⟩

inductive DirectGappedFluidIndex where
  | description
  | fluid
  | regime
deriving DecidableEq, Repr

inductive DirectGappedFluidRelation where
  | validity
  | quantumFluidState
  | excitationGap
  | incompressibility
  | dissipationSuppression
deriving DecidableEq, Repr

def modelWithChangedDirectGappedFluidIndex
    (index : DirectGappedFluidIndex) :
    GappedFluidModel Bool Bool Bool :=
  match index with
  | .description => changedDescriptionModel
  | .fluid => changedFluidModel
  | .regime => changedRegimeModel

def modelWithChangedDirectGappedFluidRelation
    (relation : DirectGappedFluidRelation) :
    GappedFluidModel Bool Bool Bool :=
  match relation with
  | .validity => changedValidityModel
  | .quantumFluidState => changedQuantumFluidStateModel
  | .excitationGap => changedExcitationGapModel
  | .incompressibility => changedIncompressibilityModel
  | .dissipationSuppression => changedDissipationModel

theorem selected_semantics_model_exhibits_nonvacuous_gapped_incompressible_fluid :
    selectedSemanticsModel.NonvacuousGappedIncompressibleFluidAt := by
  simp [GappedFluidModel.NonvacuousGappedIncompressibleFluidAt,
    GappedFluidModel.GappedFluidSetup, selectedSemanticsModel,
    selectedSemanticsContext, selectedModel, modelAt]

theorem every_selected_gapped_fluid_index_directly_changes_nonvacuous_fluid :
    ∀ index : DirectGappedFluidIndex,
      selectedSemanticsModel.NonvacuousGappedIncompressibleFluidAt ∧
        ¬(modelWithChangedDirectGappedFluidIndex index
          |>.NonvacuousGappedIncompressibleFluidAt) := by
  intro index
  constructor
  · exact
      selected_semantics_model_exhibits_nonvacuous_gapped_incompressible_fluid
  · cases index <;>
      simp [GappedFluidModel.NonvacuousGappedIncompressibleFluidAt,
        GappedFluidModel.GappedFluidSetup,
        modelWithChangedDirectGappedFluidIndex, changedDescriptionModel,
        changedFluidModel, changedRegimeModel, selectedSemanticsModel,
        selectedSemanticsContext, selectedModel, modelAt]

theorem every_gapped_fluid_relation_directly_changes_nonvacuous_fluid :
    ∀ relation : DirectGappedFluidRelation,
      selectedSemanticsModel.NonvacuousGappedIncompressibleFluidAt ∧
        ¬(modelWithChangedDirectGappedFluidRelation relation
          |>.NonvacuousGappedIncompressibleFluidAt) := by
  intro relation
  constructor
  · exact
      selected_semantics_model_exhibits_nonvacuous_gapped_incompressible_fluid
  · cases relation <;>
      simp [GappedFluidModel.NonvacuousGappedIncompressibleFluidAt,
        GappedFluidModel.GappedFluidSetup,
        modelWithChangedDirectGappedFluidRelation, changedValidityModel,
        changedQuantumFluidStateModel, changedExcitationGapModel,
        changedIncompressibilityModel, changedDissipationModel,
        selectedSemanticsModel, selectedSemanticsContext, selectedModel,
        modelAt]

theorem all_eight_gapped_fluid_model_components_directly_change_nonvacuous_fluid :
    selectedSemanticsModel.NonvacuousGappedIncompressibleFluidAt ∧
      (∀ index : DirectGappedFluidIndex,
        ¬(modelWithChangedDirectGappedFluidIndex index
          |>.NonvacuousGappedIncompressibleFluidAt)) ∧
        ∀ relation : DirectGappedFluidRelation,
          ¬(modelWithChangedDirectGappedFluidRelation relation
            |>.NonvacuousGappedIncompressibleFluidAt) := by
  constructor
  · exact
      selected_semantics_model_exhibits_nonvacuous_gapped_incompressible_fluid
  constructor
  · intro index
    exact
      (every_selected_gapped_fluid_index_directly_changes_nonvacuous_fluid
        index).2
  · intro relation
    exact
      (every_gapped_fluid_relation_directly_changes_nonvacuous_fluid
        relation).2

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalGappedFluidSource where
  | laughlin1983PlanarVariationalFluid
  | haldane1983SphericalHierarchy
deriving DecidableEq, Repr

inductive PhysicalGappedFluidGeometry where
  | planarConfinedDroplet
  | sphericalDiracMonopole
deriving DecidableEq, Repr

inductive PhysicalGappedFluidGapRoute where
  | variationalQuasiparticleEnergy
  | assumedParentExcitationGap
deriving DecidableEq, Repr

inductive PhysicalGappedFluidHierarchyBranch where
  | parentOnly
  | quasiholeCondensation
  | quasiparticleCondensation
deriving DecidableEq, Repr

inductive PhysicalGappedFluidSourceBridge where
  | laughlinOddJastrowZerosRetainLowestLandauFermiStatistics
  | laughlinPlasmaCouplingAndScreeningProduceLocalizedFractionalCharge
  | laughlinIndependentFluxCountingConfirmsFractionalCharge
  | laughlinFiniteExcitationInjectionControlsCompression
  | laughlinLocalizedBandAndGaugeBridgeAreAdditionalPlateauInputs
  | laughlinFiniteParticleOverlapDoesNotProveExactCoulombGroundState
  | haldaneDiracFluxAndSphereShiftDistinguishFiniteAndInfiniteFilling
  | haldaneHardCoreExactnessDoesNotExtendToGenericInteractions
  | haldaneParentGapIsAssumedRatherThanDerivedFromGeometry
  | haldaneBosonicEvenHierarchyProducesDistinctHoleAndParticleBranches
  | haldaneFormalHierarchyDoesNotDecideInteractionDependentExistence
deriving DecidableEq, Repr

inductive PhysicalGappedFluidInterpretiveClaim where
  | selectedIncompressibleLowDissipationFluidIsEstablished
  | finiteOverlapEstablishesExactThermodynamicCoulombGroundState
  | plasmaAnalogyIdentifiesClassicalAndQuantumDynamics
  | incompressibilityAloneEstablishesHallPlateau
  | fractionalChargeAloneEstablishesHallPlateauWidth
  | finiteSphereFillingEqualsThermodynamicFilling
  | sphericalHomogeneityDerivesAParentExcitationGap
  | hardCoreExactnessProvesGenericCoulombExactness
  | hierarchyCandidateProvesChildFluidExistence
  | oddDenominatorHierarchyExhaustsAllQuantumHallStates
deriving DecidableEq, Repr

structure PhysicalGappedFluidReadout where
  source : PhysicalGappedFluidSource
  geometry : PhysicalGappedFluidGeometry
  gapRoute : PhysicalGappedFluidGapRoute
  hierarchyBranch : PhysicalGappedFluidHierarchyBranch
  particleNumber : Nat
  jastrowExponent : Nat
  parentFluxQuanta : Nat
  childFluxQuanta : Nat
  hierarchyEvenDenominator : Nat
  lowestLandauLevelDegeneracy : Nat
  fillingFactor : ℚ
  finiteFillingFactor : ℚ
  thermodynamicFillingFactor : ℚ
  hierarchyChildFiniteFillingFactor : ℚ
  hierarchyChildThermodynamicFillingFactor : ℚ
  monopoleStrength : ℚ
  sphereRadius : ℚ
  radialMagneticField : ℚ
  electronChargeMagnitude : ℚ
  quasiholeCharge : ℚ
  quasiparticleCharge : ℚ
  plasmaCoupling : ℚ
  smallSystemOverlap : ℚ
  variationalCoulombEnergy : ℚ
  chargeDensityWaveEnergy : ℚ
  quasiholeCreationEnergy : ℚ
  quasiparticleCreationEnergy : ℚ
  pairCreationGap : ℚ
  lowEnergyProbe : ℚ
  hierarchyInteractionEnergy : ℚ
  hallConductanceInQuanta : ℚ
  lowestLandauLevelProjected : Bool
  fermionicState : Bool
  jastrowPairZerosEstablished : Bool
  neutralizingBackgroundPresent : Bool
  planarConfiningPotentialRequired : Bool
  homogeneousWithoutBoundary : Bool
  sphericalDiracFluxQuantized : Bool
  sphereToPlaneThermodynamicLimitSpecified : Bool
  variationalGroundStateCandidate : Bool
  smallSystemEvidenceOnly : Bool
  plasmaAnalogyEstablished : Bool
  plasmaFluidScreeningEstablished : Bool
  plasmaChargeScreeningEstablished : Bool
  fluxOrbitalChargeCountingEstablished : Bool
  fixedFieldChargeCountingEstablished : Bool
  quasiholeCreationEnergyEstablished : Bool
  quasiparticleCreationEnergyEstablished : Bool
  compressionRequiresExcitationInjection : Bool
  gapCalculatedFromExcitations : Bool
  parentGapAssumed : Bool
  gapToIncompressibilityBridge : Bool
  lowEnergyDissipationSuppressed : Bool
  impurityLocalizationEstablished : Bool
  fermiLevelInLocalizedExcitationBand : Bool
  chargeToHallConductanceGaugeBridge : Bool
  hallPlateauEstablished : Bool
  exactHardCoreParentGroundState : Bool
  genericInteractionExactGroundStateEstablished : Bool
  thermodynamicCoulombGapEstablished : Bool
  bosonicExcitationCondensation : Bool
  hierarchyCandidateConstructed : Bool
  childGapEstablished : Bool
  interactionSpecificChildExistenceEstablished : Bool
  allOddDenominatorStatesExhausted : Bool

def physicalLaughlin1983PlanarFluidReadout : PhysicalGappedFluidReadout where
  source := .laughlin1983PlanarVariationalFluid
  geometry := .planarConfinedDroplet
  gapRoute := .variationalQuasiparticleEnergy
  hierarchyBranch := .parentOnly
  particleNumber := 3
  jastrowExponent := 3
  parentFluxQuanta := 0
  childFluxQuanta := 0
  hierarchyEvenDenominator := 0
  lowestLandauLevelDegeneracy := 0
  fillingFactor := 1 / 3
  finiteFillingFactor := 1 / 3
  thermodynamicFillingFactor := 1 / 3
  hierarchyChildFiniteFillingFactor := 0
  hierarchyChildThermodynamicFillingFactor := 0
  monopoleStrength := 0
  sphereRadius := 0
  radialMagneticField := 0
  electronChargeMagnitude := 1
  quasiholeCharge := 1 / 3
  quasiparticleCharge := -1 / 3
  plasmaCoupling := 6
  smallSystemOverlap := 99946 / 100000
  variationalCoulombEnergy := -4156 / 10000
  chargeDensityWaveEnergy := -389 / 1000
  quasiholeCreationEnergy := 22 / 1000
  quasiparticleCreationEnergy := 25 / 1000
  pairCreationGap := 47 / 1000
  lowEnergyProbe := 1 / 100
  hierarchyInteractionEnergy := 0
  hallConductanceInQuanta := 1 / 3
  lowestLandauLevelProjected := true
  fermionicState := true
  jastrowPairZerosEstablished := true
  neutralizingBackgroundPresent := true
  planarConfiningPotentialRequired := true
  homogeneousWithoutBoundary := false
  sphericalDiracFluxQuantized := false
  sphereToPlaneThermodynamicLimitSpecified := false
  variationalGroundStateCandidate := true
  smallSystemEvidenceOnly := true
  plasmaAnalogyEstablished := true
  plasmaFluidScreeningEstablished := true
  plasmaChargeScreeningEstablished := true
  fluxOrbitalChargeCountingEstablished := true
  fixedFieldChargeCountingEstablished := false
  quasiholeCreationEnergyEstablished := true
  quasiparticleCreationEnergyEstablished := true
  compressionRequiresExcitationInjection := true
  gapCalculatedFromExcitations := true
  parentGapAssumed := false
  gapToIncompressibilityBridge := true
  lowEnergyDissipationSuppressed := true
  impurityLocalizationEstablished := true
  fermiLevelInLocalizedExcitationBand := true
  chargeToHallConductanceGaugeBridge := true
  hallPlateauEstablished := true
  exactHardCoreParentGroundState := false
  genericInteractionExactGroundStateEstablished := false
  thermodynamicCoulombGapEstablished := false
  bosonicExcitationCondensation := false
  hierarchyCandidateConstructed := false
  childGapEstablished := false
  interactionSpecificChildExistenceEstablished := false
  allOddDenominatorStatesExhausted := false

def physicalHaldane1983SphericalParentReadout : PhysicalGappedFluidReadout where
  source := .haldane1983SphericalHierarchy
  geometry := .sphericalDiracMonopole
  gapRoute := .assumedParentExcitationGap
  hierarchyBranch := .parentOnly
  particleNumber := 8
  jastrowExponent := 3
  parentFluxQuanta := 21
  childFluxQuanta := 0
  hierarchyEvenDenominator := 2
  lowestLandauLevelDegeneracy := 22
  fillingFactor := 1 / 3
  finiteFillingFactor := 8 / 21
  thermodynamicFillingFactor := 1 / 3
  hierarchyChildFiniteFillingFactor := 0
  hierarchyChildThermodynamicFillingFactor := 0
  monopoleStrength := 21 / 2
  sphereRadius := 1
  radialMagneticField := 21 / 2
  electronChargeMagnitude := 1
  quasiholeCharge := 1 / 3
  quasiparticleCharge := -1 / 3
  plasmaCoupling := 0
  smallSystemOverlap := 0
  variationalCoulombEnergy := 0
  chargeDensityWaveEnergy := 0
  quasiholeCreationEnergy := 0
  quasiparticleCreationEnergy := 0
  pairCreationGap := 1 / 20
  lowEnergyProbe := 1 / 100
  hierarchyInteractionEnergy := 1 / 100
  hallConductanceInQuanta := 0
  lowestLandauLevelProjected := true
  fermionicState := true
  jastrowPairZerosEstablished := true
  neutralizingBackgroundPresent := true
  planarConfiningPotentialRequired := false
  homogeneousWithoutBoundary := true
  sphericalDiracFluxQuantized := true
  sphereToPlaneThermodynamicLimitSpecified := true
  variationalGroundStateCandidate := true
  smallSystemEvidenceOnly := false
  plasmaAnalogyEstablished := false
  plasmaFluidScreeningEstablished := false
  plasmaChargeScreeningEstablished := false
  fluxOrbitalChargeCountingEstablished := false
  fixedFieldChargeCountingEstablished := true
  quasiholeCreationEnergyEstablished := false
  quasiparticleCreationEnergyEstablished := false
  compressionRequiresExcitationInjection := false
  gapCalculatedFromExcitations := false
  parentGapAssumed := true
  gapToIncompressibilityBridge := true
  lowEnergyDissipationSuppressed := true
  impurityLocalizationEstablished := false
  fermiLevelInLocalizedExcitationBand := false
  chargeToHallConductanceGaugeBridge := false
  hallPlateauEstablished := false
  exactHardCoreParentGroundState := true
  genericInteractionExactGroundStateEstablished := false
  thermodynamicCoulombGapEstablished := false
  bosonicExcitationCondensation := false
  hierarchyCandidateConstructed := false
  childGapEstablished := false
  interactionSpecificChildExistenceEstablished := false
  allOddDenominatorStatesExhausted := false

def physicalHaldane1983QuasiholeHierarchyReadout : PhysicalGappedFluidReadout :=
  { physicalHaldane1983SphericalParentReadout with
      hierarchyBranch := .quasiholeCondensation
      childFluxQuanta := 26
      hierarchyChildFiniteFillingFactor := 4 / 13
      hierarchyChildThermodynamicFillingFactor := 2 / 7
      bosonicExcitationCondensation := true
      hierarchyCandidateConstructed := true }

def physicalHaldane1983QuasiparticleHierarchyReadout : PhysicalGappedFluidReadout :=
  { physicalHaldane1983SphericalParentReadout with
      hierarchyBranch := .quasiparticleCondensation
      childFluxQuanta := 16
      hierarchyChildFiniteFillingFactor := 1 / 2
      hierarchyChildThermodynamicFillingFactor := 2 / 5
      bosonicExcitationCondensation := true
      hierarchyCandidateConstructed := true }

def PhysicalCommonGappedFluidAt (readout : PhysicalGappedFluidReadout) : Prop :=
  readout.lowestLandauLevelProjected = true ∧
    0 < readout.particleNumber ∧
      0 < readout.jastrowExponent ∧
        readout.jastrowExponent % 2 = 1 ∧
          readout.fermionicState = true ∧
            readout.jastrowPairZerosEstablished = true ∧
              readout.fillingFactor = readout.thermodynamicFillingFactor ∧
                readout.thermodynamicFillingFactor =
                    1 / (readout.jastrowExponent : ℚ) ∧
                  0 < readout.electronChargeMagnitude ∧
                    readout.quasiholeCharge =
                        readout.electronChargeMagnitude /
                          (readout.jastrowExponent : ℚ) ∧
                      readout.quasiparticleCharge =
                          -readout.electronChargeMagnitude /
                            (readout.jastrowExponent : ℚ) ∧
                        0 < readout.pairCreationGap ∧
                          0 ≤ readout.lowEnergyProbe ∧
                            readout.lowEnergyProbe < readout.pairCreationGap ∧
                              readout.gapToIncompressibilityBridge = true ∧
                                readout.lowEnergyDissipationSuppressed = true ∧
                                  ((readout.gapRoute =
                                        .variationalQuasiparticleEnergy ∧
                                      readout.gapCalculatedFromExcitations = true ∧
                                      readout.parentGapAssumed = false) ∨
                                    (readout.gapRoute =
                                        .assumedParentExcitationGap ∧
                                      readout.gapCalculatedFromExcitations = false ∧
                                      readout.parentGapAssumed = true)) ∧
                                    selectedSemanticsModel.NonvacuousGappedIncompressibleFluidAt

def PhysicalLaughlinPlanarFluidAt (readout : PhysicalGappedFluidReadout) : Prop :=
  readout.source = .laughlin1983PlanarVariationalFluid ∧
    readout.geometry = .planarConfinedDroplet ∧
      readout.hierarchyBranch = .parentOnly ∧
        PhysicalCommonGappedFluidAt readout ∧
          readout.planarConfiningPotentialRequired = true ∧
            readout.homogeneousWithoutBoundary = false ∧
              readout.sphericalDiracFluxQuantized = false ∧
                readout.variationalGroundStateCandidate = true ∧
                  readout.smallSystemEvidenceOnly = true ∧
                    99 / 100 < readout.smallSystemOverlap ∧
                      readout.smallSystemOverlap < 1 ∧
                        readout.variationalCoulombEnergy <
                            readout.chargeDensityWaveEnergy ∧
                          readout.plasmaAnalogyEstablished = true ∧
                            readout.plasmaCoupling =
                                2 * (readout.jastrowExponent : ℚ) ∧
                              readout.plasmaFluidScreeningEstablished = true ∧
                                readout.plasmaChargeScreeningEstablished = true ∧
                                  readout.fluxOrbitalChargeCountingEstablished = true ∧
                                    readout.quasiholeCreationEnergyEstablished = true ∧
                                      readout.quasiparticleCreationEnergyEstablished = true ∧
                                        0 < readout.quasiholeCreationEnergy ∧
                                          0 < readout.quasiparticleCreationEnergy ∧
                                            readout.pairCreationGap =
                                                readout.quasiholeCreationEnergy +
                                                  readout.quasiparticleCreationEnergy ∧
                                              readout.compressionRequiresExcitationInjection = true ∧
                                                readout.genericInteractionExactGroundStateEstablished = false ∧
                                                  readout.thermodynamicCoulombGapEstablished = false ∧
                                                    readout.hierarchyCandidateConstructed = false

def PhysicalHaldaneSphericalParentAt (readout : PhysicalGappedFluidReadout) : Prop :=
  readout.source = .haldane1983SphericalHierarchy ∧
    readout.geometry = .sphericalDiracMonopole ∧
      PhysicalCommonGappedFluidAt readout ∧
        0 < readout.sphereRadius ∧
          0 < readout.monopoleStrength ∧
            0 < readout.radialMagneticField ∧
              (readout.parentFluxQuanta : ℚ) = 2 * readout.monopoleStrength ∧
                readout.radialMagneticField =
                    readout.monopoleStrength / readout.sphereRadius ^ 2 ∧
                  readout.parentFluxQuanta =
                      readout.jastrowExponent * (readout.particleNumber - 1) ∧
                    readout.lowestLandauLevelDegeneracy =
                        readout.parentFluxQuanta + 1 ∧
                      readout.finiteFillingFactor =
                          (readout.particleNumber : ℚ) /
                            (readout.parentFluxQuanta : ℚ) ∧
                        readout.finiteFillingFactor ≠
                            readout.thermodynamicFillingFactor ∧
                          readout.planarConfiningPotentialRequired = false ∧
                            readout.homogeneousWithoutBoundary = true ∧
                              readout.sphericalDiracFluxQuantized = true ∧
                                readout.sphereToPlaneThermodynamicLimitSpecified = true ∧
                                  readout.fixedFieldChargeCountingEstablished = true ∧
                                    readout.exactHardCoreParentGroundState = true ∧
                                      readout.genericInteractionExactGroundStateEstablished = false ∧
                                        readout.thermodynamicCoulombGapEstablished = false ∧
                                          readout.interactionSpecificChildExistenceEstablished = false

def PhysicalHaldaneHierarchyCandidateAt
    (readout : PhysicalGappedFluidReadout) : Prop :=
  PhysicalHaldaneSphericalParentAt readout ∧
    0 < readout.hierarchyEvenDenominator ∧
      readout.hierarchyEvenDenominator % 2 = 0 ∧
        readout.particleNumber % readout.hierarchyEvenDenominator = 0 ∧
          readout.bosonicExcitationCondensation = true ∧
            readout.hierarchyCandidateConstructed = true ∧
              0 < readout.hierarchyInteractionEnergy ∧
                readout.hierarchyInteractionEnergy < readout.pairCreationGap ∧
                  readout.hierarchyChildFiniteFillingFactor =
                      (readout.particleNumber : ℚ) /
                        (readout.childFluxQuanta : ℚ) ∧
                    (match readout.hierarchyBranch with
                    | .parentOnly => False
                    | .quasiholeCondensation =>
                        readout.childFluxQuanta =
                            readout.parentFluxQuanta +
                              (readout.particleNumber /
                                readout.hierarchyEvenDenominator + 1) ∧
                          readout.hierarchyChildThermodynamicFillingFactor =
                            1 / ((readout.jastrowExponent : ℚ) +
                              1 / (readout.hierarchyEvenDenominator : ℚ))
                    | .quasiparticleCondensation =>
                        readout.parentFluxQuanta =
                            readout.childFluxQuanta +
                              (readout.particleNumber /
                                readout.hierarchyEvenDenominator + 1) ∧
                          readout.hierarchyChildThermodynamicFillingFactor =
                            1 / ((readout.jastrowExponent : ℚ) -
                              1 / (readout.hierarchyEvenDenominator : ℚ))) ∧
                      readout.childGapEstablished = false ∧
                        readout.interactionSpecificChildExistenceEstablished = false ∧
                          readout.allOddDenominatorStatesExhausted = false

def PhysicalGappedFluidHallPlateauAt
    (readout : PhysicalGappedFluidReadout) : Prop :=
  PhysicalCommonGappedFluidAt readout ∧
    readout.impurityLocalizationEstablished = true ∧
      readout.fermiLevelInLocalizedExcitationBand = true ∧
        readout.chargeToHallConductanceGaugeBridge = true ∧
          readout.hallConductanceInQuanta = readout.fillingFactor ∧
            readout.hallPlateauEstablished = true

def PhysicalSourceGappedFluidAt
    (source : PhysicalGappedFluidSource)
    (readout : PhysicalGappedFluidReadout) : Prop :=
  readout.source = source ∧
    PhysicalCommonGappedFluidAt readout ∧
      ((source = .laughlin1983PlanarVariationalFluid ∧
          PhysicalLaughlinPlanarFluidAt readout) ∨
        (source = .haldane1983SphericalHierarchy ∧
          PhysicalHaldaneSphericalParentAt readout))

def physicalGappedFluidSourceBridges :
    PhysicalGappedFluidSource → List PhysicalGappedFluidSourceBridge
  | .laughlin1983PlanarVariationalFluid =>
      [.laughlinOddJastrowZerosRetainLowestLandauFermiStatistics,
        .laughlinPlasmaCouplingAndScreeningProduceLocalizedFractionalCharge,
        .laughlinIndependentFluxCountingConfirmsFractionalCharge,
        .laughlinFiniteExcitationInjectionControlsCompression,
        .laughlinLocalizedBandAndGaugeBridgeAreAdditionalPlateauInputs,
        .laughlinFiniteParticleOverlapDoesNotProveExactCoulombGroundState]
  | .haldane1983SphericalHierarchy =>
      [.haldaneDiracFluxAndSphereShiftDistinguishFiniteAndInfiniteFilling,
        .haldaneHardCoreExactnessDoesNotExtendToGenericInteractions,
        .haldaneParentGapIsAssumedRatherThanDerivedFromGeometry,
        .haldaneBosonicEvenHierarchyProducesDistinctHoleAndParticleBranches,
        .haldaneFormalHierarchyDoesNotDecideInteractionDependentExistence]

def physicalGappedFluidInterpretationPossibility :
    PossibilityStatusContext
      PhysicalGappedFluidInterpretiveClaim PhysicalGappedFluidSource where
  consideredPossibleAt
    | .finiteOverlapEstablishesExactThermodynamicCoulombGroundState,
        .laughlin1983PlanarVariationalFluid => True
    | .plasmaAnalogyIdentifiesClassicalAndQuantumDynamics,
        .laughlin1983PlanarVariationalFluid => True
    | .incompressibilityAloneEstablishesHallPlateau,
        .laughlin1983PlanarVariationalFluid => True
    | .fractionalChargeAloneEstablishesHallPlateauWidth,
        .laughlin1983PlanarVariationalFluid => True
    | .finiteSphereFillingEqualsThermodynamicFilling,
        .haldane1983SphericalHierarchy => True
    | .sphericalHomogeneityDerivesAParentExcitationGap,
        .haldane1983SphericalHierarchy => True
    | .hardCoreExactnessProvesGenericCoulombExactness,
        .haldane1983SphericalHierarchy => True
    | .hierarchyCandidateProvesChildFluidExistence,
        .haldane1983SphericalHierarchy => True
    | .oddDenominatorHierarchyExhaustsAllQuantumHallStates,
        .haldane1983SphericalHierarchy => True
    | _, _ => False

def physicalGappedFluidInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalGappedFluidInterpretiveClaim PhysicalGappedFluidSource where
  establishedAt claim _ :=
    claim = .selectedIncompressibleLowDissipationFluidIsEstablished

def physicalLaughlinEvenExponentControl :=
  { physicalLaughlin1983PlanarFluidReadout with jastrowExponent := 2 }

def physicalLaughlinWrongPlasmaCouplingControl :=
  { physicalLaughlin1983PlanarFluidReadout with plasmaCoupling := 3 }

def physicalLaughlinUnscreenedPlasmaControl :=
  { physicalLaughlin1983PlanarFluidReadout with
      plasmaFluidScreeningEstablished := false }

def physicalLaughlinMissingIndependentFluxChargeControl :=
  { physicalLaughlin1983PlanarFluidReadout with
      fluxOrbitalChargeCountingEstablished := false }

def physicalLaughlinSameSignExcitationChargeControl :=
  { physicalLaughlin1983PlanarFluidReadout with quasiparticleCharge := 1 / 3 }

def physicalLaughlinZeroQuasiholeCreationEnergyControl :=
  { physicalLaughlin1983PlanarFluidReadout with quasiholeCreationEnergy := 0 }

def physicalLaughlinZeroPairGapControl :=
  { physicalLaughlin1983PlanarFluidReadout with pairCreationGap := 0 }

def physicalLaughlinMissingCompressionInjectionControl :=
  { physicalLaughlin1983PlanarFluidReadout with
      compressionRequiresExcitationInjection := false }

def physicalLaughlinClaimedExactCoulombGroundStateControl :=
  { physicalLaughlin1983PlanarFluidReadout with
      genericInteractionExactGroundStateEstablished := true }

def physicalLaughlinClaimedThermodynamicCoulombGapControl :=
  { physicalLaughlin1983PlanarFluidReadout with
      thermodynamicCoulombGapEstablished := true }

def physicalLaughlinMissingLocalizationControl :=
  { physicalLaughlin1983PlanarFluidReadout with
      impurityLocalizationEstablished := false }

def physicalLaughlinMissingLocalizedFermiBandControl :=
  { physicalLaughlin1983PlanarFluidReadout with
      fermiLevelInLocalizedExcitationBand := false }

def physicalLaughlinMissingConductanceGaugeBridgeControl :=
  { physicalLaughlin1983PlanarFluidReadout with
      chargeToHallConductanceGaugeBridge := false }

def physicalLaughlinWrongHallConductanceControl :=
  { physicalLaughlin1983PlanarFluidReadout with hallConductanceInQuanta := 1 }

def physicalHaldaneWrongMonopoleStrengthControl :=
  { physicalHaldane1983SphericalParentReadout with monopoleStrength := 10 }

def physicalHaldaneWrongFiniteSphereFluxControl :=
  { physicalHaldane1983SphericalParentReadout with parentFluxQuanta := 22 }

def physicalHaldaneThermodynamicFillingSubstitutionControl :=
  { physicalHaldane1983SphericalParentReadout with finiteFillingFactor := 1 / 3 }

def physicalHaldaneWrongLowestLandauDegeneracyControl :=
  { physicalHaldane1983SphericalParentReadout with
      lowestLandauLevelDegeneracy := 21 }

def physicalHaldaneMissingParentGapAssumptionControl :=
  { physicalHaldane1983SphericalParentReadout with parentGapAssumed := false }

def physicalHaldaneClaimedCalculatedParentGapControl :=
  { physicalHaldane1983SphericalParentReadout with
      gapCalculatedFromExcitations := true }

def physicalHaldaneMissingHardCoreExactnessControl :=
  { physicalHaldane1983SphericalParentReadout with
      exactHardCoreParentGroundState := false }

def physicalHaldaneClaimedGenericExactnessControl :=
  { physicalHaldane1983SphericalParentReadout with
      genericInteractionExactGroundStateEstablished := true }

def physicalHaldaneMissingThermodynamicLimitControl :=
  { physicalHaldane1983SphericalParentReadout with
      sphereToPlaneThermodynamicLimitSpecified := false }

def physicalHaldaneOddHierarchyDenominatorControl :=
  { physicalHaldane1983QuasiholeHierarchyReadout with
      hierarchyEvenDenominator := 3 }

def physicalHaldaneMissingBosonicCondensationControl :=
  { physicalHaldane1983QuasiholeHierarchyReadout with
      bosonicExcitationCondensation := false }

def physicalHaldaneWrongHoleHierarchyFluxControl :=
  { physicalHaldane1983QuasiholeHierarchyReadout with childFluxQuanta := 25 }

def physicalHaldaneWrongHoleHierarchyFillingControl :=
  { physicalHaldane1983QuasiholeHierarchyReadout with
      hierarchyChildThermodynamicFillingFactor := 2 / 5 }

def physicalHaldaneWrongParticleHierarchyFluxControl :=
  { physicalHaldane1983QuasiparticleHierarchyReadout with childFluxQuanta := 17 }

def physicalHaldaneWrongParticleHierarchyFillingControl :=
  { physicalHaldane1983QuasiparticleHierarchyReadout with
      hierarchyChildThermodynamicFillingFactor := 2 / 7 }

def physicalHaldaneUncontrolledExcitationInteractionControl :=
  { physicalHaldane1983QuasiholeHierarchyReadout with
      hierarchyInteractionEnergy := 1 / 10 }

def physicalHaldaneClaimedChildGapControl :=
  { physicalHaldane1983QuasiholeHierarchyReadout with childGapEstablished := true }

def physicalHaldaneClaimedChildExistenceControl :=
  { physicalHaldane1983QuasiholeHierarchyReadout with
      interactionSpecificChildExistenceEstablished := true }

def physicalHaldaneClaimedOddDenominatorExhaustionControl :=
  { physicalHaldane1983QuasiholeHierarchyReadout with
      allOddDenominatorStatesExhausted := true }

theorem physical_laughlin_planar_variational_fluid_is_nonvacuous :
    PhysicalSourceGappedFluidAt .laughlin1983PlanarVariationalFluid
        physicalLaughlin1983PlanarFluidReadout ∧
      PhysicalLaughlinPlanarFluidAt physicalLaughlin1983PlanarFluidReadout ∧
        PhysicalGappedFluidHallPlateauAt physicalLaughlin1983PlanarFluidReadout := by
  have common : PhysicalCommonGappedFluidAt
      physicalLaughlin1983PlanarFluidReadout := by
    norm_num [PhysicalCommonGappedFluidAt,
      physicalLaughlin1983PlanarFluidReadout,
      selected_semantics_model_exhibits_nonvacuous_gapped_incompressible_fluid]
  have source : PhysicalLaughlinPlanarFluidAt
      physicalLaughlin1983PlanarFluidReadout := by
    refine ⟨rfl, rfl, rfl, common, ?_⟩
    norm_num [physicalLaughlin1983PlanarFluidReadout]
  refine ⟨⟨rfl, common, Or.inl ⟨rfl, source⟩⟩, source, ?_⟩
  exact ⟨common, by decide, by decide, by decide, by
    norm_num [physicalLaughlin1983PlanarFluidReadout], by decide⟩

theorem physical_haldane_spherical_parent_fluid_is_nonvacuous :
    PhysicalSourceGappedFluidAt .haldane1983SphericalHierarchy
        physicalHaldane1983SphericalParentReadout ∧
      PhysicalHaldaneSphericalParentAt
        physicalHaldane1983SphericalParentReadout := by
  have common : PhysicalCommonGappedFluidAt
      physicalHaldane1983SphericalParentReadout := by
    norm_num [PhysicalCommonGappedFluidAt,
      physicalHaldane1983SphericalParentReadout,
      selected_semantics_model_exhibits_nonvacuous_gapped_incompressible_fluid]
  have source : PhysicalHaldaneSphericalParentAt
      physicalHaldane1983SphericalParentReadout := by
    refine ⟨rfl, rfl, common, ?_⟩
    norm_num [physicalHaldane1983SphericalParentReadout]
  exact ⟨⟨rfl, common, Or.inr ⟨rfl, source⟩⟩, source⟩

theorem physical_haldane_quasihole_hierarchy_candidate_is_nonvacuous :
    PhysicalSourceGappedFluidAt .haldane1983SphericalHierarchy
        physicalHaldane1983QuasiholeHierarchyReadout ∧
      PhysicalHaldaneHierarchyCandidateAt
        physicalHaldane1983QuasiholeHierarchyReadout := by
  have common : PhysicalCommonGappedFluidAt
      physicalHaldane1983QuasiholeHierarchyReadout := by
    norm_num [PhysicalCommonGappedFluidAt,
      physicalHaldane1983QuasiholeHierarchyReadout,
      physicalHaldane1983SphericalParentReadout,
      selected_semantics_model_exhibits_nonvacuous_gapped_incompressible_fluid]
  have parent : PhysicalHaldaneSphericalParentAt
      physicalHaldane1983QuasiholeHierarchyReadout := by
    refine ⟨rfl, rfl, common, ?_⟩
    norm_num [physicalHaldane1983QuasiholeHierarchyReadout,
      physicalHaldane1983SphericalParentReadout]
  have hierarchy : PhysicalHaldaneHierarchyCandidateAt
      physicalHaldane1983QuasiholeHierarchyReadout := by
    refine ⟨parent, ?_⟩
    norm_num [physicalHaldane1983QuasiholeHierarchyReadout,
      physicalHaldane1983SphericalParentReadout]
  exact ⟨⟨rfl, common, Or.inr ⟨rfl, parent⟩⟩, hierarchy⟩

theorem physical_haldane_quasiparticle_hierarchy_candidate_is_nonvacuous :
    PhysicalSourceGappedFluidAt .haldane1983SphericalHierarchy
        physicalHaldane1983QuasiparticleHierarchyReadout ∧
      PhysicalHaldaneHierarchyCandidateAt
        physicalHaldane1983QuasiparticleHierarchyReadout := by
  have common : PhysicalCommonGappedFluidAt
      physicalHaldane1983QuasiparticleHierarchyReadout := by
    norm_num [PhysicalCommonGappedFluidAt,
      physicalHaldane1983QuasiparticleHierarchyReadout,
      physicalHaldane1983SphericalParentReadout,
      selected_semantics_model_exhibits_nonvacuous_gapped_incompressible_fluid]
  have parent : PhysicalHaldaneSphericalParentAt
      physicalHaldane1983QuasiparticleHierarchyReadout := by
    refine ⟨rfl, rfl, common, ?_⟩
    norm_num [physicalHaldane1983QuasiparticleHierarchyReadout,
      physicalHaldane1983SphericalParentReadout]
  have hierarchy : PhysicalHaldaneHierarchyCandidateAt
      physicalHaldane1983QuasiparticleHierarchyReadout := by
    refine ⟨parent, ?_⟩
    norm_num [physicalHaldane1983QuasiparticleHierarchyReadout,
      physicalHaldane1983SphericalParentReadout]
  exact ⟨⟨rfl, common, Or.inr ⟨rfl, parent⟩⟩, hierarchy⟩

theorem planar_plasma_screening_requires_odd_zeros_two_charge_routes_and_positive_gap :
    PhysicalLaughlinPlanarFluidAt physicalLaughlin1983PlanarFluidReadout ∧
      physicalLaughlin1983PlanarFluidReadout.plasmaCoupling = 6 ∧
        physicalLaughlin1983PlanarFluidReadout.quasiholeCharge = 1 / 3 ∧
          physicalLaughlin1983PlanarFluidReadout.quasiparticleCharge = -1 / 3 ∧
            physicalLaughlin1983PlanarFluidReadout.pairCreationGap = 47 / 1000 ∧
              ¬PhysicalLaughlinPlanarFluidAt physicalLaughlinEvenExponentControl ∧
                ¬PhysicalLaughlinPlanarFluidAt physicalLaughlinWrongPlasmaCouplingControl ∧
                  ¬PhysicalLaughlinPlanarFluidAt physicalLaughlinUnscreenedPlasmaControl ∧
                    ¬PhysicalLaughlinPlanarFluidAt
                        physicalLaughlinMissingIndependentFluxChargeControl ∧
                      ¬PhysicalLaughlinPlanarFluidAt
                          physicalLaughlinSameSignExcitationChargeControl ∧
                        ¬PhysicalLaughlinPlanarFluidAt
                            physicalLaughlinZeroQuasiholeCreationEnergyControl ∧
                          ¬PhysicalLaughlinPlanarFluidAt
                              physicalLaughlinZeroPairGapControl ∧
                            ¬PhysicalLaughlinPlanarFluidAt
                              physicalLaughlinMissingCompressionInjectionControl := by
  obtain ⟨_, source, _⟩ := physical_laughlin_planar_variational_fluid_is_nonvacuous
  refine ⟨source, by norm_num [physicalLaughlin1983PlanarFluidReadout],
    by norm_num [physicalLaughlin1983PlanarFluidReadout],
    by norm_num [physicalLaughlin1983PlanarFluidReadout],
    by norm_num [physicalLaughlin1983PlanarFluidReadout], ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalLaughlinPlanarFluidAt, PhysicalCommonGappedFluidAt,
      physicalLaughlinEvenExponentControl,
      physicalLaughlinWrongPlasmaCouplingControl,
      physicalLaughlinUnscreenedPlasmaControl,
      physicalLaughlinMissingIndependentFluxChargeControl,
      physicalLaughlinSameSignExcitationChargeControl,
      physicalLaughlinZeroQuasiholeCreationEnergyControl,
      physicalLaughlinZeroPairGapControl,
      physicalLaughlinMissingCompressionInjectionControl,
      physicalLaughlin1983PlanarFluidReadout]

theorem spherical_monopole_flux_shift_requires_assumed_gap_and_distinguishes_finite_filling :
    PhysicalHaldaneSphericalParentAt physicalHaldane1983SphericalParentReadout ∧
      physicalHaldane1983SphericalParentReadout.parentFluxQuanta = 21 ∧
        physicalHaldane1983SphericalParentReadout.monopoleStrength = 21 / 2 ∧
          physicalHaldane1983SphericalParentReadout.lowestLandauLevelDegeneracy = 22 ∧
            physicalHaldane1983SphericalParentReadout.finiteFillingFactor = 8 / 21 ∧
              physicalHaldane1983SphericalParentReadout.thermodynamicFillingFactor =
                  1 / 3 ∧
                ¬PhysicalHaldaneSphericalParentAt
                    physicalHaldaneWrongMonopoleStrengthControl ∧
                  ¬PhysicalHaldaneSphericalParentAt
                      physicalHaldaneWrongFiniteSphereFluxControl ∧
                    ¬PhysicalHaldaneSphericalParentAt
                        physicalHaldaneThermodynamicFillingSubstitutionControl ∧
                      ¬PhysicalHaldaneSphericalParentAt
                          physicalHaldaneWrongLowestLandauDegeneracyControl ∧
                        ¬PhysicalHaldaneSphericalParentAt
                            physicalHaldaneMissingParentGapAssumptionControl ∧
                          ¬PhysicalHaldaneSphericalParentAt
                              physicalHaldaneClaimedCalculatedParentGapControl ∧
                            ¬PhysicalHaldaneSphericalParentAt
                              physicalHaldaneMissingThermodynamicLimitControl := by
  obtain ⟨_, parent⟩ := physical_haldane_spherical_parent_fluid_is_nonvacuous
  refine ⟨parent, rfl, by norm_num [physicalHaldane1983SphericalParentReadout],
    rfl, by norm_num [physicalHaldane1983SphericalParentReadout],
    by norm_num [physicalHaldane1983SphericalParentReadout], ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHaldaneSphericalParentAt, PhysicalCommonGappedFluidAt,
      physicalHaldaneWrongMonopoleStrengthControl,
      physicalHaldaneWrongFiniteSphereFluxControl,
      physicalHaldaneThermodynamicFillingSubstitutionControl,
      physicalHaldaneWrongLowestLandauDegeneracyControl,
      physicalHaldaneMissingParentGapAssumptionControl,
      physicalHaldaneClaimedCalculatedParentGapControl,
      physicalHaldaneMissingThermodynamicLimitControl,
      physicalHaldane1983SphericalParentReadout]

theorem opposite_hierarchy_branches_require_even_bosonic_condensation_and_finite_flux_shifts :
    PhysicalHaldaneHierarchyCandidateAt
        physicalHaldane1983QuasiholeHierarchyReadout ∧
      PhysicalHaldaneHierarchyCandidateAt
          physicalHaldane1983QuasiparticleHierarchyReadout ∧
        physicalHaldane1983QuasiholeHierarchyReadout.childFluxQuanta = 26 ∧
          physicalHaldane1983QuasiholeHierarchyReadout.hierarchyChildThermodynamicFillingFactor =
              2 / 7 ∧
            physicalHaldane1983QuasiparticleHierarchyReadout.childFluxQuanta = 16 ∧
              physicalHaldane1983QuasiparticleHierarchyReadout.hierarchyChildThermodynamicFillingFactor =
                  2 / 5 ∧
                ¬PhysicalHaldaneHierarchyCandidateAt
                    physicalHaldaneOddHierarchyDenominatorControl ∧
                  ¬PhysicalHaldaneHierarchyCandidateAt
                      physicalHaldaneMissingBosonicCondensationControl ∧
                    ¬PhysicalHaldaneHierarchyCandidateAt
                        physicalHaldaneWrongHoleHierarchyFluxControl ∧
                      ¬PhysicalHaldaneHierarchyCandidateAt
                          physicalHaldaneWrongHoleHierarchyFillingControl ∧
                        ¬PhysicalHaldaneHierarchyCandidateAt
                            physicalHaldaneWrongParticleHierarchyFluxControl ∧
                          ¬PhysicalHaldaneHierarchyCandidateAt
                              physicalHaldaneWrongParticleHierarchyFillingControl ∧
                            ¬PhysicalHaldaneHierarchyCandidateAt
                              physicalHaldaneUncontrolledExcitationInteractionControl := by
  obtain ⟨_, holes⟩ := physical_haldane_quasihole_hierarchy_candidate_is_nonvacuous
  obtain ⟨_, particles⟩ :=
    physical_haldane_quasiparticle_hierarchy_candidate_is_nonvacuous
  refine ⟨holes, particles, rfl, by
    norm_num [physicalHaldane1983QuasiholeHierarchyReadout], rfl, by
    norm_num [physicalHaldane1983QuasiparticleHierarchyReadout], ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHaldaneHierarchyCandidateAt,
      PhysicalHaldaneSphericalParentAt, PhysicalCommonGappedFluidAt,
      physicalHaldaneOddHierarchyDenominatorControl,
      physicalHaldaneMissingBosonicCondensationControl,
      physicalHaldaneWrongHoleHierarchyFluxControl,
      physicalHaldaneWrongHoleHierarchyFillingControl,
      physicalHaldaneWrongParticleHierarchyFluxControl,
      physicalHaldaneWrongParticleHierarchyFillingControl,
      physicalHaldaneUncontrolledExcitationInteractionControl,
      physicalHaldane1983QuasiholeHierarchyReadout,
      physicalHaldane1983QuasiparticleHierarchyReadout,
      physicalHaldane1983SphericalParentReadout]

theorem hall_plateau_requires_localized_excitation_band_and_conductance_bridge :
    PhysicalGappedFluidHallPlateauAt physicalLaughlin1983PlanarFluidReadout ∧
      ¬PhysicalGappedFluidHallPlateauAt physicalHaldane1983SphericalParentReadout ∧
        ¬PhysicalGappedFluidHallPlateauAt physicalLaughlinMissingLocalizationControl ∧
          ¬PhysicalGappedFluidHallPlateauAt
              physicalLaughlinMissingLocalizedFermiBandControl ∧
            ¬PhysicalGappedFluidHallPlateauAt
                physicalLaughlinMissingConductanceGaugeBridgeControl ∧
              ¬PhysicalGappedFluidHallPlateauAt
                physicalLaughlinWrongHallConductanceControl := by
  obtain ⟨_, _, plateau⟩ := physical_laughlin_planar_variational_fluid_is_nonvacuous
  refine ⟨plateau, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalGappedFluidHallPlateauAt,
      physicalHaldane1983SphericalParentReadout,
      physicalLaughlinMissingLocalizationControl,
      physicalLaughlinMissingLocalizedFermiBandControl,
      physicalLaughlinMissingConductanceGaugeBridgeControl,
      physicalLaughlinWrongHallConductanceControl,
      physicalLaughlin1983PlanarFluidReadout]

theorem variational_overlap_hard_core_exactness_and_hierarchy_do_not_prove_coulomb_existence :
    PhysicalLaughlinPlanarFluidAt physicalLaughlin1983PlanarFluidReadout ∧
      PhysicalHaldaneSphericalParentAt physicalHaldane1983SphericalParentReadout ∧
        physicalHaldane1983SphericalParentReadout.exactHardCoreParentGroundState =
            true ∧
          ¬PhysicalLaughlinPlanarFluidAt
              physicalLaughlinClaimedExactCoulombGroundStateControl ∧
            ¬PhysicalLaughlinPlanarFluidAt
                physicalLaughlinClaimedThermodynamicCoulombGapControl ∧
              ¬PhysicalHaldaneSphericalParentAt
                  physicalHaldaneMissingHardCoreExactnessControl ∧
                ¬PhysicalHaldaneSphericalParentAt
                    physicalHaldaneClaimedGenericExactnessControl ∧
                  ¬PhysicalHaldaneHierarchyCandidateAt
                      physicalHaldaneClaimedChildGapControl ∧
                    ¬PhysicalHaldaneHierarchyCandidateAt
                        physicalHaldaneClaimedChildExistenceControl ∧
                      ¬PhysicalHaldaneHierarchyCandidateAt
                        physicalHaldaneClaimedOddDenominatorExhaustionControl := by
  obtain ⟨_, laughlin, _⟩ :=
    physical_laughlin_planar_variational_fluid_is_nonvacuous
  obtain ⟨_, haldane⟩ := physical_haldane_spherical_parent_fluid_is_nonvacuous
  refine ⟨laughlin, haldane, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalLaughlinPlanarFluidAt,
      PhysicalHaldaneSphericalParentAt, PhysicalHaldaneHierarchyCandidateAt,
      physicalLaughlinClaimedExactCoulombGroundStateControl,
      physicalLaughlinClaimedThermodynamicCoulombGapControl,
      physicalHaldaneMissingHardCoreExactnessControl,
      physicalHaldaneClaimedGenericExactnessControl,
      physicalHaldaneClaimedChildGapControl,
      physicalHaldaneClaimedChildExistenceControl,
      physicalHaldaneClaimedOddDenominatorExhaustionControl,
      physicalHaldane1983QuasiholeHierarchyReadout,
      physicalHaldane1983SphericalParentReadout,
      physicalLaughlin1983PlanarFluidReadout]

theorem gapped_fluid_source_overclaims_remain_epistemically_open :
    physicalGappedFluidInterpretationPossibility.TentativeAt
        physicalGappedFluidInterpretationEstablishment
          .finiteOverlapEstablishesExactThermodynamicCoulombGroundState
            .laughlin1983PlanarVariationalFluid ∧
      physicalGappedFluidInterpretationPossibility.TentativeAt
          physicalGappedFluidInterpretationEstablishment
            .incompressibilityAloneEstablishesHallPlateau
              .laughlin1983PlanarVariationalFluid ∧
        physicalGappedFluidInterpretationPossibility.TentativeAt
            physicalGappedFluidInterpretationEstablishment
              .finiteSphereFillingEqualsThermodynamicFilling
                .haldane1983SphericalHierarchy ∧
          physicalGappedFluidInterpretationPossibility.TentativeAt
              physicalGappedFluidInterpretationEstablishment
                .sphericalHomogeneityDerivesAParentExcitationGap
                  .haldane1983SphericalHierarchy ∧
            physicalGappedFluidInterpretationPossibility.TentativeAt
                physicalGappedFluidInterpretationEstablishment
                  .hardCoreExactnessProvesGenericCoulombExactness
                    .haldane1983SphericalHierarchy ∧
              physicalGappedFluidInterpretationPossibility.TentativeAt
                  physicalGappedFluidInterpretationEstablishment
                    .hierarchyCandidateProvesChildFluidExistence
                      .haldane1983SphericalHierarchy ∧
                physicalGappedFluidInterpretationPossibility.TentativeAt
                    physicalGappedFluidInterpretationEstablishment
                      .oddDenominatorHierarchyExhaustsAllQuantumHallStates
                        .haldane1983SphericalHierarchy := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalGappedFluidInterpretationPossibility,
    physicalGappedFluidInterpretationEstablishment]

theorem
    gapped_fluids_distinguish_planar_screening_spherical_monopoles_parent_gaps_hierarchy_and_conditional_plateaus :
    PhysicalSourceGappedFluidAt .laughlin1983PlanarVariationalFluid
        physicalLaughlin1983PlanarFluidReadout ∧
      PhysicalSourceGappedFluidAt .haldane1983SphericalHierarchy
          physicalHaldane1983SphericalParentReadout ∧
        PhysicalHaldaneHierarchyCandidateAt
            physicalHaldane1983QuasiholeHierarchyReadout ∧
          PhysicalHaldaneHierarchyCandidateAt
              physicalHaldane1983QuasiparticleHierarchyReadout ∧
            physicalLaughlin1983PlanarFluidReadout.fillingFactor = 1 / 3 ∧
              physicalHaldane1983SphericalParentReadout.finiteFillingFactor =
                  8 / 21 ∧
                physicalHaldane1983SphericalParentReadout.thermodynamicFillingFactor =
                    1 / 3 ∧
                  physicalHaldane1983QuasiholeHierarchyReadout.hierarchyChildThermodynamicFillingFactor =
                      2 / 7 ∧
                    physicalHaldane1983QuasiparticleHierarchyReadout.hierarchyChildThermodynamicFillingFactor =
                        2 / 5 ∧
                      physicalLaughlin1983PlanarFluidReadout.gapCalculatedFromExcitations =
                          true ∧
                        physicalHaldane1983SphericalParentReadout.parentGapAssumed =
                            true ∧
                          physicalHaldane1983QuasiholeHierarchyReadout.interactionSpecificChildExistenceEstablished =
                              false ∧
                            PhysicalGappedFluidHallPlateauAt
                              physicalLaughlin1983PlanarFluidReadout := by
  obtain ⟨laughlin, _, plateau⟩ :=
    physical_laughlin_planar_variational_fluid_is_nonvacuous
  obtain ⟨haldane, _⟩ := physical_haldane_spherical_parent_fluid_is_nonvacuous
  obtain ⟨_, holeHierarchy⟩ :=
    physical_haldane_quasihole_hierarchy_candidate_is_nonvacuous
  obtain ⟨_, particleHierarchy⟩ :=
    physical_haldane_quasiparticle_hierarchy_candidate_is_nonvacuous
  refine ⟨laughlin, haldane, holeHierarchy, particleHierarchy, ?_, ?_, ?_, ?_,
    ?_, rfl, rfl, rfl, plateau⟩ <;>
    norm_num [physicalLaughlin1983PlanarFluidReadout,
      physicalHaldane1983SphericalParentReadout,
      physicalHaldane1983QuasiholeHierarchyReadout,
      physicalHaldane1983QuasiparticleHierarchyReadout]

end Countermodels

end GappedIncompressibleFluidContext

end PhysicsLogic.Framework
