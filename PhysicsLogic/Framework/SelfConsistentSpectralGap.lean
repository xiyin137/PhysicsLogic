import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum

/-!
# Self-Consistent Spectral Gaps

BCS 1957 and Nambu 1960 independently use the same narrow technical
inference. A paper selects a description that is valid in a declared regime,
states a self-consistency problem, supplies a calculation producing a
nontrivial solution, and separately interprets that solution as a finite gap
in a specified excitation spectrum.

The proof-free shared model retains all five selected physical indices and
all six semantic families consumed by that route. The route itself remains a
conjunction of explicit propositions: exact model selection, setup, a
solution calculation, and a spectral interpretation bridge. No structure
field stores a proof of the nontrivial solution or of a gapped spectrum.
The established result instead records exact selected semantics and the
inhabited setup and outputs directly; the implication-valued route is
reconstructed from those facts.

Source-qualified physical readouts additionally distinguish BCS's
number-projected phonon-mediated variational pairing from Nambu's anomalous
self-energy, gauge-phase representatives, matched Ward vertex, longitudinal
collective cancellation, and Coulomb-shifted plasma branch. The selected
quasiparticle spectrum need not be the complete excitation spectrum.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uRegime uGap uExcitation uSpectrum uTheory uWorld uDerivation

/--
The five selected physical indices constrained by one complete
self-consistency-to-gap route. This proof-free type contains no validity,
solution, spectral-membership, finiteness, or spectrum-gap proposition.
-/
structure SelfConsistentGapStructuralConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Gap : Type uGap)
    (Excitation : Type uExcitation)
    (Spectrum : Type uSpectrum) where
  description : Description
  gap : Gap
  excitation : Excitation
  spectrum : Spectrum
  regime : Regime

/--
The nontrivial solution and finite selected-spectrum gap obtained by the
route. Keeping this type distinct from the constraint prevents a value named
as a gap from explaining itself.
-/
structure SelfConsistentSpectralGapPhenomenon
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Gap : Type uGap)
    (Excitation : Type uExcitation)
    (Spectrum : Type uSpectrum) where
  description : Description
  gap : Gap
  excitation : Excitation
  spectrum : Spectrum
  regime : Regime

/--
Proof-free semantics selected from one self-consistent spectral-gap
calculation. Every field is data, a value, or a proposition-valued relation;
none supplies a setup proof, calculation, bridge, or desired conclusion.
-/
structure SelfConsistentSpectralGapModel
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Gap : Type uGap)
    (Excitation : Type uExcitation)
    (Spectrum : Type uSpectrum) where
  description : Description
  gap : Gap
  excitation : Excitation
  spectrum : Spectrum
  regime : Regime
  validity : ValidityContext Description Regime
  selfConsistencyProblem : Description → Gap → Regime → Prop
  nontrivialSolutionAt : Description → Gap → Regime → Prop
  excitationInSpectrum : Excitation → Spectrum → Prop
  finiteGap : Gap → Prop
  spectrumGappedBy : Spectrum → Gap → Prop

/--
Proof-free source constraint for one paper-local self-consistent gap
derivation. It retains the exact selected model, a typed derivation token, and
its proposition-valued realization relation, but neither a proof that the
derivation obtains nor a spectral-gap output.
-/
structure SelfConsistentSpectralGapSourceConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Gap : Type uGap)
    (Excitation : Type uExcitation)
    (Spectrum : Type uSpectrum)
    (Derivation : Type uDerivation) where
  model :
    SelfConsistentSpectralGapModel
      Description Regime Gap Excitation Spectrum
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

namespace SelfConsistentSpectralGapModel

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {Gap : Type uGap}
  {Excitation : Type uExcitation}
  {Spectrum : Type uSpectrum}

def selectedSelfConsistentGapStructuralConstraint
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) :
    SelfConsistentGapStructuralConstraint
      Description Regime Gap Excitation Spectrum where
  description := model.description
  gap := model.gap
  excitation := model.excitation
  spectrum := model.spectrum
  regime := model.regime

/-- Exact proof-free source constraint selected by a model and derivation. -/
def selectedSelfConsistentSpectralGapSourceConstraint
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    SelfConsistentSpectralGapSourceConstraint
      Description Regime Gap Excitation Spectrum Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedSelfConsistentSpectralGapPhenomenon
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) :
    SelfConsistentSpectralGapPhenomenon
      Description Regime Gap Excitation Spectrum where
  description := model.description
  gap := model.gap
  excitation := model.excitation
  spectrum := model.spectrum
  regime := model.regime

/--
The route's direct physical output, stated without setup or
implication-valued calculation contracts.
-/
def SelectedSelfConsistentSpectralGapPhenomenonAt
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) : Prop :=
  model.nontrivialSolutionAt model.description model.gap model.regime ∧
    model.excitationInSpectrum model.excitation model.spectrum ∧
      model.finiteGap model.gap ∧
        model.spectrumGappedBy model.spectrum model.gap

/--
The complete inhabited gap route stated directly on all five selected indices
and all six retained relation families. The self-consistency problem is posed,
its selected gap is an actual nontrivial solution, and that same gap is finite
and gaps a spectrum containing the selected excitation.
-/
def NonvacuousSelfConsistentSpectralGapAt
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) : Prop :=
  model.validity.validAt model.description model.regime ∧
    model.selfConsistencyProblem model.description model.gap model.regime ∧
      model.nontrivialSolutionAt model.description model.gap model.regime ∧
        model.excitationInSpectrum model.excitation model.spectrum ∧
          model.finiteGap model.gap ∧
            model.spectrumGappedBy model.spectrum model.gap

end SelfConsistentSpectralGapModel

structure SelfConsistentSpectralGapTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Gap : Type uGap)
    (Excitation : Type uExcitation)
    (Spectrum : Type uSpectrum) where
  theory : Theory
  model :
    SelfConsistentSpectralGapModel
      Description Regime Gap Excitation Spectrum

structure SelfConsistentSpectralGapWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Gap : Type uGap)
    (Excitation : Type uExcitation)
    (Spectrum : Type uSpectrum) where
  world : World
  model :
    SelfConsistentSpectralGapModel
      Description Regime Gap Excitation Spectrum

/-- Every proposition retained by the shared calculation route. -/
inductive SelfConsistentSpectralGapClaim where
  | selectedSelfConsistentSpectralGapSemantics
  | gapEquationSetup
  | gapSolutionCalculation
  | spectralGapBridge
  | routeApplicable
  | nontrivialSolution
  | excitationInSpectrum
  | finiteGap
  | spectrumGappedBy
  | establishedSpectralGap
deriving DecidableEq, Repr

/-- Paper-local meanings for theory use, world representation, and claims. -/
structure SelfConsistentSpectralGapInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Gap : Type uGap)
    (Excitation : Type uExcitation)
    (Spectrum : Type uSpectrum) where
  theoryUsesGapModel :
    Theory →
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum →
      Prop
  gapModelRepresentsWorld :
    SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum →
      World → Prop
  theoryClaim :
    Theory →
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum →
      SelfConsistentSpectralGapClaim → Prop
  physicalClaim :
    World →
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum →
      SelfConsistentSpectralGapClaim → Prop

/--
The repeated paper vocabulary together with the five selected physical
indices. A paper adapter fixes these indices before any shared route can be
applied.
-/
structure SelfConsistentSpectralGapContext
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Gap : Type uGap)
    (Excitation : Type uExcitation)
    (Spectrum : Type uSpectrum) where
  selectedDescription : Description
  selectedGap : Gap
  selectedExcitation : Excitation
  selectedSpectrum : Spectrum
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  selfConsistencyProblem : Description → Gap → Regime → Prop
  nontrivialSolutionAt : Description → Gap → Regime → Prop
  excitationInSpectrum : Excitation → Spectrum → Prop
  finiteGap : Gap → Prop
  spectrumGappedBy : Spectrum → Gap → Prop

namespace SelfConsistentSpectralGapContext

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {Gap : Type uGap}
  {Excitation : Type uExcitation}
  {Spectrum : Type uSpectrum}
  (context :
    SelfConsistentSpectralGapContext
      Description Regime Gap Excitation Spectrum)

/-- The exact proof-free model fixed by this context. -/
def calculationModel :
    SelfConsistentSpectralGapModel
      Description Regime Gap Excitation Spectrum where
  description := context.selectedDescription
  gap := context.selectedGap
  excitation := context.selectedExcitation
  spectrum := context.selectedSpectrum
  regime := context.selectedRegime
  validity := context.validity
  selfConsistencyProblem := context.selfConsistencyProblem
  nontrivialSolutionAt := context.nontrivialSolutionAt
  excitationInSpectrum := context.excitationInSpectrum
  finiteGap := context.finiteGap
  spectrumGappedBy := context.spectrumGappedBy

def SelectedSelfConsistentSpectralGapSemanticsAt
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) : Prop :=
  model = context.calculationModel

def GapEquationSetupAt
    (_context :
      SelfConsistentSpectralGapContext
        Description Regime Gap Excitation Spectrum)
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) : Prop :=
  model.validity.validAt model.description model.regime ∧
    model.selfConsistencyProblem model.description model.gap model.regime

/-- Exact selected semantics together with the inhabited pre-calculation setup. -/
def SelectedSelfConsistentSpectralGapSetupAt
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) : Prop :=
  context.SelectedSelfConsistentSpectralGapSemanticsAt model ∧
    context.GapEquationSetupAt model

/-- The imported or deferred calculation producing a nontrivial solution. -/
def GapSolutionCalculationAt
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) : Prop :=
  context.GapEquationSetupAt model →
    model.nontrivialSolutionAt model.description model.gap model.regime

/-- The separate physical interpretation of the calculated solution. -/
def SpectralGapBridgeAt
    (_context :
      SelfConsistentSpectralGapContext
        Description Regime Gap Excitation Spectrum)
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) : Prop :=
  model.nontrivialSolutionAt model.description model.gap model.regime →
    model.excitationInSpectrum model.excitation model.spectrum ∧
      model.finiteGap model.gap ∧
        model.spectrumGappedBy model.spectrum model.gap

def GapRouteApplicableAt
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) : Prop :=
  context.SelectedSelfConsistentSpectralGapSemanticsAt model ∧
    context.GapEquationSetupAt model ∧
      context.GapSolutionCalculationAt model ∧
        context.SpectralGapBridgeAt model

/-!
The structural projection is route-bounded. Satisfaction requires the exact
context-selected model, the inhabited gap-equation setup, the paper-local
solution calculation, and the paper-local spectral interpretation. The
phenomenon is scoped to the selected excitation and spectrum; no statement
about every excitation or every spectrum is built into the projection.
-/
def toStructuralExplanationContext
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) :
    StructuralExplanationContext
      (SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum)
      (SelfConsistentGapStructuralConstraint
        Description Regime Gap Excitation Spectrum)
      (SelfConsistentSpectralGapPhenomenon
        Description Regime Gap Excitation Spectrum)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedSelfConsistentGapStructuralConstraint ∧
        regime = model.regime ∧
          context.GapRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedSelfConsistentSpectralGapPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedSelfConsistentSpectralGapPhenomenonAt

/-!
The source-sensitive projection additionally requires one realized typed
paper derivation. The selected gap route and phenomenon remain exactly those
of the ordinary structural projection.
-/
def toSourceStructuralExplanationContext
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum)
      (SelfConsistentSpectralGapSourceConstraint
        Description Regime Gap Excitation Spectrum Derivation)
      (SelfConsistentSpectralGapPhenomenon
        Description Regime Gap Excitation Spectrum)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedSelfConsistentSpectralGapSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedSelfConsistentGapStructuralConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
The complete selected self-consistency route structurally explains the
nontrivial finite gap in its selected excitation spectrum.
-/
def RouteStructuralSelfConsistentSpectralGapExplanationAt
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedSelfConsistentSpectralGapPhenomenon model.regime

/-- Source-sensitive explanation by one typed paper-local gap derivation. -/
def SourceStructuralSelfConsistentSpectralGapExplanationAt
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedSelfConsistentSpectralGapPhenomenon model.regime

def EstablishedSelfConsistentSpectralGapAt
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) : Prop :=
  context.SelectedSelfConsistentSpectralGapSemanticsAt model ∧
    model.NonvacuousSelfConsistentSpectralGapAt

def ClaimHoldsAt
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) :
    SelfConsistentSpectralGapClaim → Prop
  | .selectedSelfConsistentSpectralGapSemantics =>
      context.SelectedSelfConsistentSpectralGapSemanticsAt model
  | .gapEquationSetup => context.GapEquationSetupAt model
  | .gapSolutionCalculation => context.GapSolutionCalculationAt model
  | .spectralGapBridge => context.SpectralGapBridgeAt model
  | .routeApplicable => context.GapRouteApplicableAt model
  | .nontrivialSolution =>
      model.nontrivialSolutionAt model.description model.gap model.regime
  | .excitationInSpectrum =>
      model.excitationInSpectrum model.excitation model.spectrum
  | .finiteGap => model.finiteGap model.gap
  | .spectrumGappedBy =>
      model.spectrumGappedBy model.spectrum model.gap
  | .establishedSpectralGap =>
      context.EstablishedSelfConsistentSpectralGapAt model

def selfConsistentSpectralGapTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) :
    SelfConsistentSpectralGapTheory
      Theory Description Regime Gap Excitation Spectrum :=
  ⟨theory, model⟩

def selfConsistentSpectralGapWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) :
    SelfConsistentSpectralGapWorld
      World Description Regime Gap Excitation Spectrum :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SelfConsistentSpectralGapInterpretation
        Theory World Description Regime Gap Excitation Spectrum) :
    TheoryModelContext
      (SelfConsistentSpectralGapWorld
        World Description Regime Gap Excitation Spectrum)
      (SelfConsistentSpectralGapTheory
        Theory Description Regime Gap Excitation Spectrum)
      (SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum)
      SelfConsistentSpectralGapClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedSelfConsistentSpectralGapSetupAt model ∧
        interpretation.theoryUsesGapModel theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedSelfConsistentSpectralGapSetupAt model ∧
        interpretation.gapModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedSelfConsistentSpectralGapSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesGapModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.gapModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SelfConsistentSpectralGapInterpretation
        Theory World Description Regime Gap Excitation Spectrum)
    (theory : Theory)
    (world : World)
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (selfConsistentSpectralGapTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (selfConsistentSpectralGapWorldAt world model) ()

def TheoryModelGroundedSelfConsistentSpectralGapAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SelfConsistentSpectralGapInterpretation
        Theory World Description Regime Gap Excitation Spectrum)
    (theory : Theory)
    (world : World)
    (model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum) : Prop :=
  context.EstablishedSelfConsistentSpectralGapAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculation_and_bridge_make_gap_route_applicable
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (selected :
      context.SelectedSelfConsistentSpectralGapSemanticsAt model)
    (setup : context.GapEquationSetupAt model)
    (calculation : context.GapSolutionCalculationAt model)
    (bridge : context.SpectralGapBridgeAt model) :
    context.GapRouteApplicableAt model :=
  ⟨selected, setup, calculation, bridge⟩

/--
The source-ordered route first obtains the nontrivial solution and then uses
the separate spectral interpretation. It does not consume the output-led
established or nonvacuous endpoint.
-/
theorem applicable_route_establishes_selected_self_consistent_spectral_gap_phenomenon
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (applicable : context.GapRouteApplicableAt model) :
    model.SelectedSelfConsistentSpectralGapPhenomenonAt := by
  have solution := applicable.2.2.1 applicable.2.1
  have spectral := applicable.2.2.2 solution
  exact ⟨solution, spectral.1, spectral.2.1, spectral.2.2⟩

/--
The exact self-consistency calculation and interpretation form a satisfied
constraint that necessitates the selected finite spectral-gap phenomenon.
-/
theorem applicable_route_realizes_structural_self_consistent_spectral_gap_explanation
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (applicable : context.GapRouteApplicableAt model) :
    context.RouteStructuralSelfConsistentSpectralGapExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedSelfConsistentGapStructuralConstraint
        model.selectedSelfConsistentSpectralGapPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_establishes_selected_self_consistent_spectral_gap_phenomenon
            candidateRoute⟩

/--
A realized paper derivation and the raw applicable route explain the selected
spectral-gap phenomenon without consuming an established or nonvacuous
endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_self_consistent_spectral_gap_explanation
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.GapRouteApplicableAt model) :
    context.SourceStructuralSelfConsistentSpectralGapExplanationAt model
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedSelfConsistentSpectralGapSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedSelfConsistentSpectralGapPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized, ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨candidateEq, _constraintEq, _regimeEq, _sourceRealized,
        ordinarySatisfaction⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_establishes_selected_self_consistent_spectral_gap_phenomenon
            ordinarySatisfaction.2.2.2⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_self_consistent_spectral_gap_explanation_exposes_derivation
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralSelfConsistentSpectralGapExplanationAt model
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary self-
consistent spectral-gap explanation.
-/
theorem
    source_structural_self_consistent_spectral_gap_explanation_entails_ordinary_explanation
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralSelfConsistentSpectralGapExplanationAt model
        sourceDerivation derivationObtains) :
    context.RouteStructuralSelfConsistentSpectralGapExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies := satisfied.2.2.2.2
  exact
    context
      |>.applicable_route_realizes_structural_self_consistent_spectral_gap_explanation
        ordinarySatisfies.2.2.2

/-- Structural explanation entails the exact selected gap phenomenon. -/
theorem structural_self_consistent_spectral_gap_explanation_entails_phenomenon
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (explanation :
      context.RouteStructuralSelfConsistentSpectralGapExplanationAt model) :
    model.SelectedSelfConsistentSpectralGapPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedSelfConsistentSpectralGapPhenomenon model.regime
          explanation
  exact obtains.2.2.2

/-- Source-sensitive explanation entails the selected gap phenomenon. -/
theorem
    source_structural_self_consistent_spectral_gap_explanation_entails_phenomenon
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralSelfConsistentSpectralGapExplanationAt model
        sourceDerivation derivationObtains) :
    model.SelectedSelfConsistentSpectralGapPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedSelfConsistentSpectralGapPhenomenon model.regime
        explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_self_consistent_spectral_gap
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (applicable : context.GapRouteApplicableAt model) :
    context.EstablishedSelfConsistentSpectralGapAt model := by
  have solution := applicable.2.2.1 applicable.2.1
  have spectral := applicable.2.2.2 solution
  exact
    ⟨applicable.1, applicable.2.1.1, applicable.2.1.2, solution,
      spectral.1, spectral.2.1, spectral.2.2⟩

theorem established_gap_iff_selected_nonvacuous
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum} :
    context.EstablishedSelfConsistentSpectralGapAt model ↔
      context.SelectedSelfConsistentSpectralGapSemanticsAt model ∧
        model.NonvacuousSelfConsistentSpectralGapAt :=
  Iff.rfl

/-- An established result exhibits every retained relation at one model. -/
theorem established_gap_exhibits_nonvacuous_self_consistent_spectral_route
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (established : context.EstablishedSelfConsistentSpectralGapAt model) :
    model.NonvacuousSelfConsistentSpectralGapAt :=
  established.2

theorem established_gap_realizes_every_selected_shared_claim
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (established : context.EstablishedSelfConsistentSpectralGapAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedSelfConsistentSpectralGapSemantics => exact established.1
  | gapEquationSetup => exact ⟨established.2.1, established.2.2.1⟩
  | gapSolutionCalculation => exact fun _setup => established.2.2.2.1
  | spectralGapBridge => exact fun _solution => established.2.2.2.2
  | routeApplicable =>
      exact
        ⟨established.1, ⟨established.2.1, established.2.2.1⟩,
          (fun _setup => established.2.2.2.1),
          (fun _solution => established.2.2.2.2)⟩
  | nontrivialSolution => exact established.2.2.2.1
  | excitationInSpectrum => exact established.2.2.2.2.1
  | finiteGap => exact established.2.2.2.2.2.1
  | spectrumGappedBy => exact established.2.2.2.2.2.2
  | establishedSpectralGap => exact established

/--
Ground an exact selected model from pre-calculation setup, paper-local theory
use and world representation, and conditional claim-transfer bridges. The
solution calculation and spectral interpretation are not grounding premises.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SelfConsistentSpectralGapInterpretation
        Theory World Description Regime Gap Excitation Spectrum)
    {theory : Theory}
    {world : World}
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (selectedSetup :
      context.SelectedSelfConsistentSpectralGapSetupAt model)
    (theoryUses : interpretation.theoryUsesGapModel theory model)
    (represents : interpretation.gapModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (selfConsistentSpectralGapTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (selfConsistentSpectralGapWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SelfConsistentSpectralGapInterpretation
        Theory World Description Regime Gap Excitation Spectrum}
    {theory : Theory}
    {world : World}
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedSelfConsistentSpectralGapSetupAt model :=
  grounding.1.1.2.1

theorem established_gap_and_grounding_establish_theory_model_grounded_gap
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SelfConsistentSpectralGapInterpretation
        Theory World Description Regime Gap Excitation Spectrum}
    {theory : Theory}
    {world : World}
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (established : context.EstablishedSelfConsistentSpectralGapAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedSelfConsistentSpectralGapAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem established_gap_exposes_selected_semantics
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (established : context.EstablishedSelfConsistentSpectralGapAt model) :
    context.SelectedSelfConsistentSpectralGapSemanticsAt model :=
  established.1

theorem established_gap_exposes_regime_validity
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (established : context.EstablishedSelfConsistentSpectralGapAt model) :
    model.validity.validAt model.description model.regime :=
  established.2.1

theorem established_gap_exposes_complete_setup
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (established : context.EstablishedSelfConsistentSpectralGapAt model) :
    context.GapEquationSetupAt model :=
  ⟨established.2.1, established.2.2.1⟩

theorem established_gap_exposes_calculation_and_interpretation
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (established : context.EstablishedSelfConsistentSpectralGapAt model) :
    context.GapSolutionCalculationAt model ∧
      context.SpectralGapBridgeAt model :=
  ⟨(fun _setup => established.2.2.2.1),
    (fun _solution => established.2.2.2.2)⟩

theorem established_gap_exposes_nontrivial_solution
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (established : context.EstablishedSelfConsistentSpectralGapAt model) :
    model.nontrivialSolutionAt model.description model.gap model.regime :=
  established.2.2.2.1

theorem established_gap_exposes_spectral_content
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (established : context.EstablishedSelfConsistentSpectralGapAt model) :
    model.excitationInSpectrum model.excitation model.spectrum ∧
      model.finiteGap model.gap ∧
        model.spectrumGappedBy model.spectrum model.gap :=
  established.2.2.2.2

theorem established_gap_exposes_complete_route
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (established : context.EstablishedSelfConsistentSpectralGapAt model) :
    context.GapRouteApplicableAt model :=
  ⟨established.1, ⟨established.2.1, established.2.2.1⟩,
    (fun _setup => established.2.2.2.1),
    (fun _solution => established.2.2.2.2)⟩

theorem grounded_gap_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SelfConsistentSpectralGapInterpretation
        Theory World Description Regime Gap Excitation Spectrum}
    {theory : Theory}
    {world : World}
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (grounded :
      context.TheoryModelGroundedSelfConsistentSpectralGapAt
        interpretation theory world model) :
    context.GapRouteApplicableAt model :=
  context.established_gap_exposes_complete_route grounded.1

theorem grounded_gap_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SelfConsistentSpectralGapInterpretation
        Theory World Description Regime Gap Excitation Spectrum}
    {theory : Theory}
    {world : World}
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (grounded :
      context.TheoryModelGroundedSelfConsistentSpectralGapAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_gap_transfers_every_selected_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SelfConsistentSpectralGapInterpretation
        Theory World Description Regime Gap Excitation Spectrum}
    {theory : Theory}
    {world : World}
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (grounded :
      context.TheoryModelGroundedSelfConsistentSpectralGapAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (selfConsistentSpectralGapTheoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (selfConsistentSpectralGapWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails model claim () :=
    ⟨context.established_gap_exposes_selected_semantics grounded.1,
      context.established_gap_realizes_every_selected_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (selfConsistentSpectralGapTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (selfConsistentSpectralGapWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

theorem grounded_gap_transfers_all_spectral_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SelfConsistentSpectralGapInterpretation
        Theory World Description Regime Gap Excitation Spectrum}
    {theory : Theory}
    {world : World}
    {model :
      SelfConsistentSpectralGapModel
        Description Regime Gap Excitation Spectrum}
    (grounded :
      context.TheoryModelGroundedSelfConsistentSpectralGapAt
        interpretation theory world model) :
    ((context.toTheoryModelContext interpretation
        |>.theoryEntails
          (selfConsistentSpectralGapTheoryAt theory model)
            .excitationInSpectrum ()) ∧
      (context.toTheoryModelContext interpretation
        |>.trueIn
          (selfConsistentSpectralGapWorldAt world model)
            .excitationInSpectrum ())) ∧
    ((context.toTheoryModelContext interpretation
        |>.theoryEntails
          (selfConsistentSpectralGapTheoryAt theory model)
            .finiteGap ()) ∧
      (context.toTheoryModelContext interpretation
        |>.trueIn
          (selfConsistentSpectralGapWorldAt world model)
            .finiteGap ())) ∧
    ((context.toTheoryModelContext interpretation
        |>.theoryEntails
          (selfConsistentSpectralGapTheoryAt theory model)
            .spectrumGappedBy ()) ∧
      (context.toTheoryModelContext interpretation
        |>.trueIn
          (selfConsistentSpectralGapWorldAt world model)
            .spectrumGappedBy ())) := by
  exact
    ⟨context.grounded_gap_transfers_every_selected_claim_to_theory_and_world
        grounded .excitationInSpectrum,
      context.grounded_gap_transfers_every_selected_claim_to_theory_and_world
        grounded .finiteGap,
      context.grounded_gap_transfers_every_selected_claim_to_theory_and_world
        grounded .spectrumGappedBy⟩

namespace Countermodels

def setupWithoutSolution :
    SelfConsistentSpectralGapContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedGap := ()
  selectedExcitation := ()
  selectedSpectrum := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  selfConsistencyProblem := fun _ _ _ => True
  nontrivialSolutionAt := fun _ _ _ => False
  excitationInSpectrum := fun _ _ => True
  finiteGap := fun _ => True
  spectrumGappedBy := fun _ _ => True

def setupWithoutSolutionModel := setupWithoutSolution.calculationModel

theorem self_consistency_setup_does_not_supply_nontrivial_solution :
    setupWithoutSolution.GapEquationSetupAt setupWithoutSolutionModel ∧
      ¬setupWithoutSolution.GapSolutionCalculationAt
        setupWithoutSolutionModel := by
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  intro calculation
  exact calculation ⟨trivial, trivial⟩

def solutionWithoutSpectralInterpretation :
    SelfConsistentSpectralGapContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedGap := ()
  selectedExcitation := ()
  selectedSpectrum := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  selfConsistencyProblem := fun _ _ _ => True
  nontrivialSolutionAt := fun _ _ _ => (1 : Nat) ≠ 0
  excitationInSpectrum := fun _ _ => False
  finiteGap := fun _ => True
  spectrumGappedBy := fun _ _ => False

def solutionWithoutSpectralInterpretationModel :=
  solutionWithoutSpectralInterpretation.calculationModel

theorem nontrivial_solution_does_not_identify_a_gapped_spectrum :
    solutionWithoutSpectralInterpretationModel.nontrivialSolutionAt
        () () () ∧
      ¬solutionWithoutSpectralInterpretation.SpectralGapBridgeAt
        solutionWithoutSpectralInterpretationModel := by
  refine ⟨?_, ?_⟩
  · change (1 : Nat) ≠ 0
    decide
  intro bridge
  apply (bridge ?_).1
  change (1 : Nat) ≠ 0
  decide

def finiteGapWithoutSelfConsistency :
    SelfConsistentSpectralGapContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedGap := ()
  selectedExcitation := ()
  selectedSpectrum := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  selfConsistencyProblem := fun _ _ _ => False
  nontrivialSolutionAt := fun _ _ _ => False
  excitationInSpectrum := fun _ _ => True
  finiteGap := fun _ => True
  spectrumGappedBy := fun _ _ => True

def finiteGapWithoutSelfConsistencyModel :=
  finiteGapWithoutSelfConsistency.calculationModel

theorem finite_gap_label_does_not_establish_self_consistent_origin :
    finiteGapWithoutSelfConsistencyModel.finiteGap () ∧
      finiteGapWithoutSelfConsistencyModel.spectrumGappedBy () () ∧
      ¬finiteGapWithoutSelfConsistency.GapEquationSetupAt
        finiteGapWithoutSelfConsistencyModel := by
  exact ⟨trivial, trivial, fun setup => setup.1⟩

def spectrumMembershipWithoutGap :
    SelfConsistentSpectralGapContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedGap := ()
  selectedExcitation := ()
  selectedSpectrum := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  selfConsistencyProblem := fun _ _ _ => True
  nontrivialSolutionAt := fun _ _ _ => True
  excitationInSpectrum := fun _ _ => True
  finiteGap := fun _ => False
  spectrumGappedBy := fun _ _ => False

def spectrumMembershipWithoutGapModel :=
  spectrumMembershipWithoutGap.calculationModel

theorem excitation_membership_does_not_establish_finite_gap :
    spectrumMembershipWithoutGapModel.excitationInSpectrum () () ∧
      ¬spectrumMembershipWithoutGapModel.finiteGap () ∧
      ¬spectrumMembershipWithoutGapModel.spectrumGappedBy () () :=
  ⟨trivial, id, id⟩

def vacuousCalculationAndBridgeWithoutSetup :
    SelfConsistentSpectralGapContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedGap := ()
  selectedExcitation := ()
  selectedSpectrum := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  selfConsistencyProblem := fun _ _ _ => False
  nontrivialSolutionAt := fun _ _ _ => False
  excitationInSpectrum := fun _ _ => False
  finiteGap := fun _ => False
  spectrumGappedBy := fun _ _ => False

def vacuousCalculationAndBridgeWithoutSetupModel :=
  vacuousCalculationAndBridgeWithoutSetup.calculationModel

theorem implication_valued_calculation_and_bridge_without_setup_are_not_applicable :
    vacuousCalculationAndBridgeWithoutSetup.GapSolutionCalculationAt
        vacuousCalculationAndBridgeWithoutSetupModel ∧
      vacuousCalculationAndBridgeWithoutSetup.SpectralGapBridgeAt
        vacuousCalculationAndBridgeWithoutSetupModel ∧
      ¬vacuousCalculationAndBridgeWithoutSetup.GapEquationSetupAt
        vacuousCalculationAndBridgeWithoutSetupModel ∧
      ¬vacuousCalculationAndBridgeWithoutSetup.GapRouteApplicableAt
        vacuousCalculationAndBridgeWithoutSetupModel ∧
      ¬(vacuousCalculationAndBridgeWithoutSetup
        |>.EstablishedSelfConsistentSpectralGapAt
          vacuousCalculationAndBridgeWithoutSetupModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro solution
    exact False.elim solution
  · intro setup
    exact setup.1
  · intro applicable
    exact applicable.2.1.1
  · intro established
    exact established.2.1

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def completeGapRoute :
    SelfConsistentSpectralGapContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedGap := ()
  selectedExcitation := ()
  selectedSpectrum := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  selfConsistencyProblem := fun _ _ _ => True
  nontrivialSolutionAt := fun _ _ _ => True
  excitationInSpectrum := fun _ _ => True
  finiteGap := fun _ => True
  spectrumGappedBy := fun _ _ => True

def completeGapModel := completeGapRoute.calculationModel

def completeGapApplicableRoute :
    completeGapRoute.GapRouteApplicableAt completeGapModel :=
  completeGapRoute
    |>.setup_calculation_and_bridge_make_gap_route_applicable
      rfl ⟨trivial, trivial⟩ (fun _ => trivial)
        (fun _ => ⟨trivial, trivial, trivial⟩)

def completeGapResult :
    completeGapRoute.EstablishedSelfConsistentSpectralGapAt
      completeGapModel :=
  completeGapRoute
    |>.applicable_route_establishes_self_consistent_spectral_gap
      completeGapApplicableRoute

/--
A complete selected gap route, ordinary structural explanation, and all
terminal outputs do not manufacture a paper-local derivation. Thus the BCS
variational route and Nambu anomalous-self-energy route remain distinct.
-/
theorem
    complete_gap_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completeGapRoute.EstablishedSelfConsistentSpectralGapAt
        completeGapModel ∧
      completeGapRoute.GapRouteApplicableAt completeGapModel ∧
        completeGapRoute.RouteStructuralSelfConsistentSpectralGapExplanationAt
            completeGapModel ∧
          ((completeGapRoute.toSourceStructuralExplanationContext
              completeGapModel () (fun _ : Unit => False))
            |>.phenomenonObtains completeGapModel
              completeGapModel.selectedSelfConsistentSpectralGapPhenomenon
                completeGapModel.regime) ∧
            ¬(completeGapRoute
              |>.SourceStructuralSelfConsistentSpectralGapExplanationAt
                completeGapModel () (fun _ : Unit => False)) := by
  have ordinary :
      completeGapRoute.RouteStructuralSelfConsistentSpectralGapExplanationAt
        completeGapModel :=
    completeGapRoute
      |>.applicable_route_realizes_structural_self_consistent_spectral_gap_explanation
        completeGapApplicableRoute
  have phenomenon :
      (completeGapRoute.toSourceStructuralExplanationContext
          completeGapModel () (fun _ : Unit => False))
        |>.phenomenonObtains completeGapModel
          completeGapModel.selectedSelfConsistentSpectralGapPhenomenon
            completeGapModel.regime :=
    ⟨rfl, rfl, rfl,
      completeGapRoute
        |>.applicable_route_establishes_selected_self_consistent_spectral_gap_phenomenon
          completeGapApplicableRoute⟩
  refine
    ⟨completeGapResult, completeGapApplicableRoute, ordinary, phenomenon,
      ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

def theoryRejectsFiniteGap :
    SelfConsistentSpectralGapInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit where
  theoryUsesGapModel := fun _ _ => True
  gapModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim => claim ≠ .finiteGap
  physicalClaim := fun _ _ _ => True

theorem established_technical_gap_does_not_supply_theory_model_grounding :
    completeGapRoute.EstablishedSelfConsistentSpectralGapAt
        completeGapModel ∧
      ¬completeGapRoute.TheoryModelGroundingAt
        theoryRejectsFiniteGap .selected .selected completeGapModel := by
  refine ⟨completeGapResult, ?_⟩
  intro grounding
  have theoryConclusion :=
    grounding.1.2 SelfConsistentSpectralGapClaim.finiteGap
      ⟨rfl, completeGapResult.2.2.2.2.2.1⟩
  exact theoryConclusion.2 rfl

def allGapClaimsDeclaredTrue :
    SelfConsistentSpectralGapInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit where
  theoryUsesGapModel := fun _ _ => True
  gapModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredGroundingWithoutGapSolution :
    setupWithoutSolution.TheoryModelGroundingAt
      allGapClaimsDeclaredTrue .selected .selected
        setupWithoutSolutionModel := by
  apply
    setupWithoutSolution
      |>.theory_model_inputs_establish_grounding
        allGapClaimsDeclaredTrue
  · exact ⟨rfl, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem a_false_self_consistent_gap_setup_cannot_be_theory_model_grounded :
    ¬vacuousCalculationAndBridgeWithoutSetup.TheoryModelGroundingAt
      allGapClaimsDeclaredTrue .selected .selected
        vacuousCalculationAndBridgeWithoutSetupModel := by
  intro grounding
  exact grounding.1.1.2.1.2.1

theorem theory_model_grounding_does_not_supply_self_consistent_gap_route :
    setupWithoutSolution.TheoryModelGroundingAt
        allGapClaimsDeclaredTrue .selected .selected
          setupWithoutSolutionModel ∧
      ¬setupWithoutSolution.GapRouteApplicableAt
        setupWithoutSolutionModel :=
  ⟨declaredGroundingWithoutGapSolution,
    fun route =>
      self_consistency_setup_does_not_supply_nontrivial_solution.2
        route.2.2.1⟩

theorem theory_and_world_spectral_claims_do_not_reconstruct_self_consistent_route :
    let semantics :=
      setupWithoutSolution.toTheoryModelContext allGapClaimsDeclaredTrue
    let theory :=
      selfConsistentSpectralGapTheoryAt
        TestTheory.selected setupWithoutSolutionModel
    let world :=
      selfConsistentSpectralGapWorldAt
        TestWorld.selected setupWithoutSolutionModel
    (∀ claim, semantics.theoryEntails theory claim ()) ∧
      (∀ claim, semantics.trueIn world claim ()) ∧
        ¬setupWithoutSolution.GapRouteApplicableAt
          setupWithoutSolutionModel := by
  dsimp
  exact
    ⟨(fun _ => ⟨trivial, trivial⟩),
      (fun _ => ⟨trivial, trivial⟩),
      fun route =>
        self_consistency_setup_does_not_supply_nontrivial_solution.2
          route.2.2.1⟩

def physicalGapWithoutSelfConsistency :
    SelfConsistentSpectralGapContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedGap := ()
  selectedExcitation := ()
  selectedSpectrum := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  selfConsistencyProblem := fun _ _ _ => False
  nontrivialSolutionAt := fun _ _ _ => False
  excitationInSpectrum := fun _ _ => False
  finiteGap := fun _ => False
  spectrumGappedBy := fun _ _ => False

def physicalGapModel := physicalGapWithoutSelfConsistency.calculationModel

def physicalGapInterpretation :
    SelfConsistentSpectralGapInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit where
  theoryUsesGapModel := fun _ _ => False
  gapModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem physical_spectral_gap_truth_does_not_reconstruct_self_consistent_route :
    let semantics :=
      physicalGapWithoutSelfConsistency.toTheoryModelContext
        physicalGapInterpretation
    let world :=
      selfConsistentSpectralGapWorldAt TestWorld.selected physicalGapModel
    semantics.trueIn world .excitationInSpectrum () ∧
      semantics.trueIn world .finiteGap () ∧
      semantics.trueIn world .spectrumGappedBy () ∧
      ¬physicalGapWithoutSelfConsistency.GapRouteApplicableAt
        physicalGapModel := by
  exact
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      ⟨trivial, trivial⟩, fun route => route.2.1.1⟩

theorem all_selected_physical_spectral_claims_do_not_reconstruct_self_consistent_route :
    let semantics :=
      physicalGapWithoutSelfConsistency.toTheoryModelContext
        physicalGapInterpretation
    let world :=
      selfConsistentSpectralGapWorldAt TestWorld.selected physicalGapModel
    (∀ claim, semantics.trueIn world claim ()) ∧
      ¬physicalGapWithoutSelfConsistency.GapRouteApplicableAt
        physicalGapModel := by
  exact
    ⟨(fun _ => ⟨trivial, trivial⟩),
      fun route => route.2.1.1⟩

def selectedSemanticsContext :
    SelfConsistentSpectralGapContext Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedGap := false
  selectedExcitation := false
  selectedSpectrum := false
  selectedRegime := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  selfConsistencyProblem := fun description gap regime =>
    description = false ∧ gap = false ∧ regime = false
  nontrivialSolutionAt := fun description gap regime =>
    description = false ∧ gap = false ∧ regime = false
  excitationInSpectrum := fun excitation spectrum =>
    excitation = false ∧ spectrum = false
  finiteGap := fun gap => gap = false
  spectrumGappedBy := fun spectrum gap =>
    spectrum = false ∧ gap = false

def selectedSemanticsModel := selectedSemanticsContext.calculationModel

def changedDescriptionModel :=
  { selectedSemanticsModel with description := true }

def changedGapModel :=
  { selectedSemanticsModel with gap := true }

def changedExcitationModel :=
  { selectedSemanticsModel with excitation := true }

def changedSpectrumModel :=
  { selectedSemanticsModel with spectrum := true }

def changedRegimeModel :=
  { selectedSemanticsModel with regime := true }

def changedValidityModel :=
  { selectedSemanticsModel with
      validity := { validAt := fun _ _ => False } }

def changedSelfConsistencyProblemModel :=
  { selectedSemanticsModel with
      selfConsistencyProblem := fun _ _ _ => False }

def changedNontrivialSolutionModel :=
  { selectedSemanticsModel with
      nontrivialSolutionAt := fun _ _ _ => False }

def changedExcitationMembershipModel :=
  { selectedSemanticsModel with
      excitationInSpectrum := fun _ _ => False }

def changedFiniteGapModel :=
  { selectedSemanticsModel with finiteGap := fun _ => False }

def changedSpectrumGapModel :=
  { selectedSemanticsModel with spectrumGappedBy := fun _ _ => False }

theorem selected_semantics_model_realizes_nonvacuous_self_consistent_gap_route :
    selectedSemanticsContext.SelectedSelfConsistentSpectralGapSemanticsAt
        selectedSemanticsModel ∧
      selectedSemanticsModel.NonvacuousSelfConsistentSpectralGapAt := by
  constructor
  · rfl
  · simp [SelfConsistentSpectralGapModel.NonvacuousSelfConsistentSpectralGapAt,
      selectedSemanticsModel, selectedSemanticsContext, calculationModel]

inductive SelectedSelfConsistentSpectralGapIndex where
  | description
  | gap
  | excitation
  | spectrum
  | regime
deriving DecidableEq, Repr

def mutateSelectedSelfConsistentSpectralGapIndex :
    SelectedSelfConsistentSpectralGapIndex →
      SelfConsistentSpectralGapModel Bool Bool Bool Bool Bool
  | .description => changedDescriptionModel
  | .gap => changedGapModel
  | .excitation => changedExcitationModel
  | .spectrum => changedSpectrumModel
  | .regime => changedRegimeModel

inductive SelfConsistentSpectralGapRelationComponent where
  | validity
  | selfConsistencyProblem
  | nontrivialSolution
  | excitationMembership
  | finiteGap
  | spectrumGap
deriving DecidableEq, Repr

def mutateSelfConsistentSpectralGapRelation :
    SelfConsistentSpectralGapRelationComponent →
      SelfConsistentSpectralGapModel Bool Bool Bool Bool Bool
  | .validity => changedValidityModel
  | .selfConsistencyProblem => changedSelfConsistencyProblemModel
  | .nontrivialSolution => changedNontrivialSolutionModel
  | .excitationMembership => changedExcitationMembershipModel
  | .finiteGap => changedFiniteGapModel
  | .spectrumGap => changedSpectrumGapModel

theorem all_five_selected_gap_indices_change_route_used_semantics
    (index : SelectedSelfConsistentSpectralGapIndex) :
    selectedSemanticsModel.NonvacuousSelfConsistentSpectralGapAt ∧
      ¬((mutateSelectedSelfConsistentSpectralGapIndex index)
        |>.NonvacuousSelfConsistentSpectralGapAt) := by
  refine
    ⟨selected_semantics_model_realizes_nonvacuous_self_consistent_gap_route.2,
      ?_⟩
  cases index <;>
    simp [mutateSelectedSelfConsistentSpectralGapIndex,
      changedDescriptionModel, changedGapModel, changedExcitationModel,
      changedSpectrumModel, changedRegimeModel,
      SelfConsistentSpectralGapModel.NonvacuousSelfConsistentSpectralGapAt,
      selectedSemanticsModel, selectedSemanticsContext, calculationModel]

theorem all_six_self_consistent_gap_relation_families_change_route_used_semantics
    (component : SelfConsistentSpectralGapRelationComponent) :
    selectedSemanticsModel.NonvacuousSelfConsistentSpectralGapAt ∧
      ¬((mutateSelfConsistentSpectralGapRelation component)
        |>.NonvacuousSelfConsistentSpectralGapAt) := by
  refine
    ⟨selected_semantics_model_realizes_nonvacuous_self_consistent_gap_route.2,
      ?_⟩
  cases component <;>
    simp [mutateSelfConsistentSpectralGapRelation, changedValidityModel,
      changedSelfConsistencyProblemModel, changedNontrivialSolutionModel,
      changedExcitationMembershipModel, changedFiniteGapModel,
      changedSpectrumGapModel,
      SelfConsistentSpectralGapModel.NonvacuousSelfConsistentSpectralGapAt,
      selectedSemanticsModel, selectedSemanticsContext, calculationModel]

theorem selected_self_consistent_gap_indices_and_relations_are_not_semantically_inert :
    selectedSemanticsContext.SelectedSelfConsistentSpectralGapSemanticsAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.SelectedSelfConsistentSpectralGapSemanticsAt
        changedDescriptionModel ∧
      ¬selectedSemanticsContext.SelectedSelfConsistentSpectralGapSemanticsAt
        changedGapModel ∧
      ¬selectedSemanticsContext.SelectedSelfConsistentSpectralGapSemanticsAt
        changedExcitationModel ∧
      ¬selectedSemanticsContext.SelectedSelfConsistentSpectralGapSemanticsAt
        changedSpectrumModel ∧
      ¬selectedSemanticsContext.SelectedSelfConsistentSpectralGapSemanticsAt
        changedRegimeModel ∧
      ¬selectedSemanticsContext.SelectedSelfConsistentSpectralGapSemanticsAt
        changedValidityModel ∧
      ¬selectedSemanticsContext.SelectedSelfConsistentSpectralGapSemanticsAt
        changedSelfConsistencyProblemModel ∧
      ¬selectedSemanticsContext.SelectedSelfConsistentSpectralGapSemanticsAt
        changedNontrivialSolutionModel ∧
      ¬selectedSemanticsContext.SelectedSelfConsistentSpectralGapSemanticsAt
        changedExcitationMembershipModel ∧
      ¬selectedSemanticsContext.SelectedSelfConsistentSpectralGapSemanticsAt
        changedFiniteGapModel ∧
      ¬selectedSemanticsContext.SelectedSelfConsistentSpectralGapSemanticsAt
        changedSpectrumGapModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.description) selected
    cases changed
  · intro selected
    have changed := congrArg (fun model => model.gap) selected
    cases changed
  · intro selected
    have changed := congrArg (fun model => model.excitation) selected
    cases changed
  · intro selected
    have changed := congrArg (fun model => model.spectrum) selected
    cases changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    cases changed
  · intro selected
    have changed :=
      congrArg (fun model => model.validity.validAt false false) selected
    simp [changedValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.selfConsistencyProblem false false false)
        selected
    simp [changedSelfConsistencyProblemModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.nontrivialSolutionAt false false false)
        selected
    simp [changedNontrivialSolutionModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.excitationInSpectrum false false) selected
    simp [changedExcitationMembershipModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed := congrArg (fun model => model.finiteGap false) selected
    simp [changedFiniteGapModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.spectrumGappedBy false false) selected
    simp [changedSpectrumGapModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed

def gapOutputsWithoutSelfConsistentSetup :
    SelfConsistentSpectralGapContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedGap := ()
  selectedExcitation := ()
  selectedSpectrum := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  selfConsistencyProblem := fun _ _ _ => False
  nontrivialSolutionAt := fun _ _ _ => True
  excitationInSpectrum := fun _ _ => True
  finiteGap := fun _ => True
  spectrumGappedBy := fun _ _ => True

def gapOutputsWithoutSelfConsistentSetupModel :=
  gapOutputsWithoutSelfConsistentSetup.calculationModel

/--
Terminal solution and selected-spectrum gap predicates may all be declared
when the selected description is invalid and no self-consistency problem is
posed. The phenomenon then obtains, but no route or structural explanation
does.
-/
theorem gap_outputs_without_self_consistent_route_do_not_realize_structural_explanation :
    (gapOutputsWithoutSelfConsistentSetup.toStructuralExplanationContext
      gapOutputsWithoutSelfConsistentSetupModel).phenomenonObtains
        gapOutputsWithoutSelfConsistentSetupModel
          (gapOutputsWithoutSelfConsistentSetupModel
            |>.selectedSelfConsistentSpectralGapPhenomenon)
        gapOutputsWithoutSelfConsistentSetupModel.regime ∧
      ¬gapOutputsWithoutSelfConsistentSetup.GapRouteApplicableAt
          gapOutputsWithoutSelfConsistentSetupModel ∧
        ¬(gapOutputsWithoutSelfConsistentSetup
          |>.RouteStructuralSelfConsistentSpectralGapExplanationAt
            gapOutputsWithoutSelfConsistentSetupModel) := by
  have phenomenon :
      (gapOutputsWithoutSelfConsistentSetup.toStructuralExplanationContext
        gapOutputsWithoutSelfConsistentSetupModel).phenomenonObtains
          gapOutputsWithoutSelfConsistentSetupModel
            (gapOutputsWithoutSelfConsistentSetupModel
              |>.selectedSelfConsistentSpectralGapPhenomenon)
          gapOutputsWithoutSelfConsistentSetupModel.regime :=
    ⟨rfl, rfl, rfl, trivial, trivial, trivial, trivial⟩
  have noRoute :
      ¬gapOutputsWithoutSelfConsistentSetup.GapRouteApplicableAt
        gapOutputsWithoutSelfConsistentSetupModel := by
    intro applicable
    exact applicable.2.1.1
  have noExplanation :
      ¬(gapOutputsWithoutSelfConsistentSetup
        |>.RouteStructuralSelfConsistentSpectralGapExplanationAt
          gapOutputsWithoutSelfConsistentSetupModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

inductive ScopeExcitation where
  | quasiparticle
  | collective
deriving DecidableEq

inductive ScopeSpectrum where
  | quasiparticle
  | collective
deriving DecidableEq

def selectedSpectrumOnly :
    SelfConsistentSpectralGapContext
      Unit Unit Unit ScopeExcitation ScopeSpectrum where
  selectedDescription := ()
  selectedGap := ()
  selectedExcitation := .quasiparticle
  selectedSpectrum := .quasiparticle
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  selfConsistencyProblem := fun _ _ _ => True
  nontrivialSolutionAt := fun _ _ _ => True
  excitationInSpectrum := fun excitation spectrum =>
    match excitation, spectrum with
    | .quasiparticle, .quasiparticle => True
    | .collective, .collective => True
    | _, _ => False
  finiteGap := fun _ => True
  spectrumGappedBy := fun spectrum _ =>
    match spectrum with
    | .quasiparticle => True
    | .collective => False

def selectedSpectrumOnlyModel := selectedSpectrumOnly.calculationModel

/--
A complete structural explanation of the selected quasiparticle-spectrum gap
does not gap a second spectrum. This is the shared scope needed to coexist
with Nambu's separate gapless collective branch.
-/
theorem structurally_explained_selected_spectral_gap_need_not_gap_another_spectrum :
    (selectedSpectrumOnly
        |>.RouteStructuralSelfConsistentSpectralGapExplanationAt
          selectedSpectrumOnlyModel) ∧
      selectedSpectrumOnlyModel.excitationInSpectrum
          .collective .collective ∧
        ¬selectedSpectrumOnlyModel.spectrumGappedBy .collective () := by
  have applicable :
      selectedSpectrumOnly.GapRouteApplicableAt
        selectedSpectrumOnlyModel :=
    ⟨rfl, ⟨trivial, trivial⟩,
      (fun _setup => trivial),
      (fun _solution => ⟨trivial, trivial, trivial⟩)⟩
  exact
    ⟨selectedSpectrumOnly
        |>.applicable_route_realizes_structural_self_consistent_spectral_gap_explanation
          applicable,
      trivial, id⟩

inductive PhysicalGapDescription where
  | bcsVariationalPairing
  | nambuAnomalousSelfEnergy
deriving DecidableEq, Repr

inductive PhysicalGapRegime where
  | bcsCondensed
  | nambuGaugeBroken
deriving DecidableEq, Repr

inductive PhysicalSpectralGap where
  | bcsPairingGap
  | nambuAnomalousGap
  | vanishingGap
deriving DecidableEq, Repr

inductive PhysicalGapExcitation where
  | bcsQuasiparticle
  | nambuQuasiparticle
  | nambuCollectiveMode
deriving DecidableEq, Repr

inductive PhysicalExcitationSpectrum where
  | bcsQuasiparticleBand
  | nambuQuasiparticleBand
  | nambuCollectiveBranch
deriving DecidableEq, Repr

def physicalBcsSpectralGapContext :
    SelfConsistentSpectralGapContext
      PhysicalGapDescription PhysicalGapRegime PhysicalSpectralGap
        PhysicalGapExcitation PhysicalExcitationSpectrum where
  selectedDescription := .bcsVariationalPairing
  selectedGap := .bcsPairingGap
  selectedExcitation := .bcsQuasiparticle
  selectedSpectrum := .bcsQuasiparticleBand
  selectedRegime := .bcsCondensed
  validity :=
    { validAt := fun description regime =>
        match description, regime with
        | .bcsVariationalPairing, .bcsCondensed => True
        | .nambuAnomalousSelfEnergy, .nambuGaugeBroken => True
        | _, _ => False }
  selfConsistencyProblem := fun description gap regime =>
    match description, gap, regime with
    | .bcsVariationalPairing, .bcsPairingGap, .bcsCondensed => True
    | .nambuAnomalousSelfEnergy, .nambuAnomalousGap,
        .nambuGaugeBroken => True
    | _, _, _ => False
  nontrivialSolutionAt := fun description gap regime =>
    match description, gap, regime with
    | .bcsVariationalPairing, .bcsPairingGap, .bcsCondensed => True
    | .nambuAnomalousSelfEnergy, .nambuAnomalousGap,
        .nambuGaugeBroken => True
    | _, _, _ => False
  excitationInSpectrum := fun excitation spectrum =>
    match excitation, spectrum with
    | .bcsQuasiparticle, .bcsQuasiparticleBand => True
    | .nambuQuasiparticle, .nambuQuasiparticleBand => True
    | .nambuCollectiveMode, .nambuCollectiveBranch => True
    | _, _ => False
  finiteGap := fun gap =>
    match gap with
    | .bcsPairingGap | .nambuAnomalousGap => True
    | .vanishingGap => False
  spectrumGappedBy := fun spectrum gap =>
    match spectrum, gap with
    | .bcsQuasiparticleBand, .bcsPairingGap => True
    | .nambuQuasiparticleBand, .nambuAnomalousGap => True
    | _, _ => False

def physicalBcsSpectralGapModel :
    SelfConsistentSpectralGapModel
      PhysicalGapDescription PhysicalGapRegime PhysicalSpectralGap
        PhysicalGapExcitation PhysicalExcitationSpectrum :=
  physicalBcsSpectralGapContext.calculationModel

def physicalGapWithoutSelfConsistentSolutionContext :
    SelfConsistentSpectralGapContext
      PhysicalGapDescription PhysicalGapRegime PhysicalSpectralGap
        PhysicalGapExcitation PhysicalExcitationSpectrum :=
  { physicalBcsSpectralGapContext with
    nontrivialSolutionAt := fun description gap regime =>
      match description, gap, regime with
      | .nambuAnomalousSelfEnergy, .nambuAnomalousGap,
          .nambuGaugeBroken => True
      | _, _, _ => False }

def physicalGapWithoutSelfConsistentSolutionModel :
    SelfConsistentSpectralGapModel
      PhysicalGapDescription PhysicalGapRegime PhysicalSpectralGap
        PhysicalGapExcitation PhysicalExcitationSpectrum :=
  physicalGapWithoutSelfConsistentSolutionContext.calculationModel

def physicalFiniteGapWithoutSpectrumContext :
    SelfConsistentSpectralGapContext
      PhysicalGapDescription PhysicalGapRegime PhysicalSpectralGap
        PhysicalGapExcitation PhysicalExcitationSpectrum :=
  { physicalBcsSpectralGapContext with
    spectrumGappedBy := fun spectrum gap =>
      match spectrum, gap with
      | .nambuQuasiparticleBand, .nambuAnomalousGap => True
      | _, _ => False }

def physicalFiniteGapWithoutSpectrumModel :
    SelfConsistentSpectralGapModel
      PhysicalGapDescription PhysicalGapRegime PhysicalSpectralGap
        PhysicalGapExcitation PhysicalExcitationSpectrum :=
  physicalFiniteGapWithoutSpectrumContext.calculationModel

def nambuSpectralGapControlContext :
    SelfConsistentSpectralGapContext
      PhysicalGapDescription PhysicalGapRegime PhysicalSpectralGap
        PhysicalGapExcitation PhysicalExcitationSpectrum :=
  { physicalBcsSpectralGapContext with
    selectedDescription := .nambuAnomalousSelfEnergy
    selectedGap := .nambuAnomalousGap
    selectedExcitation := .nambuQuasiparticle
    selectedSpectrum := .nambuQuasiparticleBand
    selectedRegime := .nambuGaugeBroken }

def nambuSpectralGapControlModel :
    SelfConsistentSpectralGapModel
      PhysicalGapDescription PhysicalGapRegime PhysicalSpectralGap
        PhysicalGapExcitation PhysicalExcitationSpectrum :=
  nambuSpectralGapControlContext.calculationModel

theorem spectral_gap_distinguishes_pairing_gaps_excitations_spectra_and_controls :
    physicalBcsSpectralGapModel.description ≠
        nambuSpectralGapControlModel.description ∧
      physicalBcsSpectralGapModel.gap ≠
          nambuSpectralGapControlModel.gap ∧
        physicalBcsSpectralGapModel.spectrum ≠
            nambuSpectralGapControlModel.spectrum ∧
          physicalGapWithoutSelfConsistentSolutionModel.selfConsistencyProblem
              .bcsVariationalPairing .bcsPairingGap .bcsCondensed ∧
            ¬physicalGapWithoutSelfConsistentSolutionModel.nontrivialSolutionAt
                .bcsVariationalPairing .bcsPairingGap .bcsCondensed ∧
              physicalFiniteGapWithoutSpectrumModel.finiteGap
                  .bcsPairingGap ∧
                ¬physicalFiniteGapWithoutSpectrumModel.spectrumGappedBy
                    .bcsQuasiparticleBand .bcsPairingGap ∧
                  nambuSpectralGapControlModel.excitationInSpectrum
                      .nambuCollectiveMode .nambuCollectiveBranch ∧
                    ¬nambuSpectralGapControlModel.spectrumGappedBy
                        .nambuCollectiveBranch .nambuAnomalousGap ∧
                      physicalBcsSpectralGapContext.EstablishedSelfConsistentSpectralGapAt
                          physicalBcsSpectralGapModel ∧
                        nambuSpectralGapControlContext.EstablishedSelfConsistentSpectralGapAt
                            nambuSpectralGapControlModel := by
  simp [physicalBcsSpectralGapModel, nambuSpectralGapControlModel,
    physicalGapWithoutSelfConsistentSolutionModel,
    physicalFiniteGapWithoutSpectrumModel, physicalBcsSpectralGapContext,
    nambuSpectralGapControlContext,
    physicalGapWithoutSelfConsistentSolutionContext,
    physicalFiniteGapWithoutSpectrumContext,
    EstablishedSelfConsistentSpectralGapAt,
    SelectedSelfConsistentSpectralGapSemanticsAt,
    SelfConsistentSpectralGapModel.NonvacuousSelfConsistentSpectralGapAt,
    calculationModel]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalSpectralGapSource where
  | bardeenCooperSchrieffer1957ProjectedPairing
  | nambu1960ConservingAnomalousSelfEnergy
deriving DecidableEq, Repr

inductive PhysicalPairingMechanism where
  | phononAttractionAgainstScreenedCoulombRepulsion
  | anomalousHartreeFockSelfEnergy
deriving DecidableEq, Repr

inductive PhysicalGapStateRole where
  | fixedNumberProjectedPairedGroundState
  | normalFermiSea
  | numberIndefiniteAuxiliaryProduct
  | gaugeDependentQuasiparticleVacuum
  | gaugeRotatedQuasiparticleVacuum
deriving DecidableEq, Repr

inductive PhysicalGapExcitationRole where
  | singleBCSQuasiparticle
  | brokenCooperPair
  | nambuParticleHoleQuasiparticle
  | neutralCollectivePair
  | coulombShiftedPlasma
deriving DecidableEq, Repr

inductive PhysicalGapResponseRole where
  | bareLongitudinalCurrent
  | collectiveLongitudinalCorrection
  | gaugeInvariantLongitudinalResponse
  | retainedTransverseMeissnerResponse
deriving DecidableEq, Repr

inductive PhysicalGapCoherenceCase where
  | ultrasonicCaseI
  | nuclearRelaxationCaseII
deriving DecidableEq, Repr

inductive PhysicalGapScopeClaim where
  | phononShellOppositeMomentumSpinPairing
  | fixedNumberProjectedPairedGroundState
  | separateQuasiparticleAndPairBreakingThresholds
  | conditionalIsotopeMassScaling
  | twoDistinctSourceCoherenceCases
  | nonperturbativeAnomalousQuasiparticleGap
  | matchedMatrixWardVertexGaugeRestoration
  | neutralGaplessCollectivePair
  | coulombShiftedPlasmaCollectivePair
  | unconditionalIsotopeLawAcrossArbitraryMetals
  | originalVariationalStateProvedExactEigenstate
  | numberIndefiniteProductIsOriginalFinalBCSState
  | quasiparticleRepresentativeIsChargeEigenstate
  | bareLongitudinalBCSResponseAlreadyGaugeInvariant
  | everyPhysicalExcitationSpectrumHasTheSameGap
  | anomalousGapGeneratedAtFinitePerturbativeOrder
  | coulombOmittedCollectivePairAlreadyPlasma
  | exactUniversalGapRatioForEverySuperconductor
  | fullNonlinearElectromagneticGaugeResponseProved
  | persistentCurrentExactlyProvedWithoutBarrierAssumption
  | allHigherPhononCorrectionsCalculated
deriving DecidableEq, Repr

structure PhysicalSourceSpectralGapReadout where
  source : PhysicalSpectralGapSource
  mechanism : PhysicalPairingMechanism
  model :
    SelfConsistentSpectralGapModel
      PhysicalGapDescription PhysicalGapRegime PhysicalSpectralGap
        PhysicalGapExcitation PhysicalExcitationSpectrum
  selectedState : PhysicalGapStateRole
  comparisonState : PhysicalGapStateRole
  auxiliaryState : PhysicalGapStateRole
  selectedExcitation : PhysicalGapExcitationRole
  thresholdExcitation : PhysicalGapExcitationRole
  neutralCollectiveExcitation : PhysicalGapExcitationRole
  chargedCollectiveExcitation : PhysicalGapExcitationRole
  bareResponse : PhysicalGapResponseRole
  correctedResponse : PhysicalGapResponseRole
  transverseResponse : PhysicalGapResponseRole
  firstCoherenceCase : PhysicalGapCoherenceCase
  secondCoherenceCase : PhysicalGapCoherenceCase
  selectedPairMomentum : Int
  opposingPairMomentum : Int
  totalPairMomentum : Int
  selectedPairSpin : Int
  opposingPairSpin : Int
  totalPairSpin : Int
  densityOfStatesValue : Real
  attractivePairingMatrixElementValue : Real
  screenedCoulombRepulsionValue : Real
  dimensionlessPairingCouplingValue : Real
  phononCutoffEnergyValue : Real
  zeroTemperatureGapValue : Real
  sourceReportedGapValue : Real
  normalEnergyAtFermiSurfaceValue : Real
  quasiparticleEnergyAtFermiSurfaceValue : Real
  pairBreakingThresholdValue : Real
  boltzmannConstantValue : Real
  criticalTemperatureValue : Real
  reportedPairBreakingToCriticalRatioValue : Real
  reportedSingleGapToCriticalRatioValue : Real
  referenceIsotopeMassValue : Real
  comparisonIsotopeMassValue : Real
  referencePhononFrequencyValue : Real
  comparisonPhononFrequencyValue : Real
  referenceElectronicPairingFactorValue : Real
  comparisonElectronicPairingFactorValue : Real
  referenceCriticalTemperatureValue : Real
  comparisonCriticalTemperatureValue : Real
  coherenceCaseOneSignValue : Int
  coherenceCaseTwoSignValue : Int
  coherenceCaseOneProbabilityValue : Real
  coherenceCaseTwoProbabilityValue : Real
  nambuMatrixDimension : Nat
  diagonalNormalSelfEnergyValue : Real
  offDiagonalPairingSelfEnergyValue : Real
  upperOffDiagonalPairingValue : Real
  lowerOffDiagonalPairingValue : Real
  bareFermiSurfaceDispersionValue : Real
  renormalizedFermiSurfaceDispersionValue : Real
  incomingInversePropagator00 : Real
  incomingInversePropagator01 : Real
  incomingInversePropagator10 : Real
  incomingInversePropagator11 : Real
  outgoingInversePropagator00 : Real
  outgoingInversePropagator01 : Real
  outgoingInversePropagator10 : Real
  outgoingInversePropagator11 : Real
  wardVertex00 : Real
  wardVertex01 : Real
  wardVertex10 : Real
  wardVertex11 : Real
  selectedGaugeRotationAngleValue : Real
  initialPairingComponentOneValue : Real
  initialPairingComponentTwoValue : Real
  rotatedPairingComponentOneValue : Real
  rotatedPairingComponentTwoValue : Real
  quasiparticleParticleWeightValue : Real
  quasiparticleHoleWeightValue : Real
  expectedQuasiparticleChargeValue : Real
  bareLongitudinalKernelValue : Real
  collectiveLongitudinalKernelValue : Real
  correctedLongitudinalKernelValue : Real
  bareTransverseKernelValue : Real
  correctedTransverseKernelValue : Real
  zeroMomentumCollectiveFrequencyValue : Real
  finiteMomentumCollectiveFrequencySquaredValue : Real
  collectiveMomentumValue : Real
  fermiMomentumValue : Real
  electronMassValue : Real
  electronChargeValue : Real
  electronNumberDensityValue : Real
  plasmaFrequencyValue : Real
  oppositeMomentumPairingRetained : Bool
  oppositeSpinPairingRetained : Bool
  phononShellRestrictionRetained : Bool
  screenedCoulombCompetitionRetained : Bool
  constantMatrixElementApproximationRetained : Bool
  weakCouplingApproximationRetained : Bool
  originalFixedParticleNumberProjectionRetained : Bool
  auxiliaryProductHasIndefiniteParticleNumber : Bool
  variationalGroundStateExactnessProved : Bool
  gapGeneratedAtFinitePerturbativeOrder : Bool
  pairBreakingThresholdSeparatedFromSingleGap : Bool
  secondOrderTransitionRetained : Bool
  isotopeScalingRequiresFixedElectronicFactor : Bool
  unconditionalIsotopeScalingClaimed : Bool
  coherenceCasesDistinguished : Bool
  persistentCurrentExpectedFromRareRearrangement : Bool
  exactPersistentCurrentProofSupplied : Bool
  allHigherPhononCorrectionsIncluded : Bool
  generalizedHartreeFockApproximationRetained : Bool
  anomalousOffDiagonalSelfEnergyRetained : Bool
  trueManyBodyStateHasFixedCharge : Bool
  quasiparticleRepresentativeIsChargeEigenstate : Bool
  gaugeRelatedRepresentativesRetained : Bool
  matchedSelfEnergyVertexKernelRetained : Bool
  bareLongitudinalResponseGaugeInvariant : Bool
  wardIdentityMatrixRelationRetained : Bool
  collectiveLongitudinalCancellationRetained : Bool
  correctedPhysicalResponseGaugeInvariant : Bool
  transverseBCSResponseRetained : Bool
  neutralCollectiveModeComputedWithoutCoulomb : Bool
  coulombPolarizationIncludedForPlasma : Bool
  quasiparticleGapImpliesEverySpectrumGapped : Bool
  fullNonlinearGaugeResponseEstablished : Bool
  exactUniversalGapRatioEstablished : Bool

noncomputable section

def physicalBCS1957ProjectedPairingReadout :
    PhysicalSourceSpectralGapReadout where
  source := .bardeenCooperSchrieffer1957ProjectedPairing
  mechanism := .phononAttractionAgainstScreenedCoulombRepulsion
  model := physicalBcsSpectralGapModel
  selectedState := .fixedNumberProjectedPairedGroundState
  comparisonState := .normalFermiSea
  auxiliaryState := .numberIndefiniteAuxiliaryProduct
  selectedExcitation := .singleBCSQuasiparticle
  thresholdExcitation := .brokenCooperPair
  neutralCollectiveExcitation := .neutralCollectivePair
  chargedCollectiveExcitation := .coulombShiftedPlasma
  bareResponse := .bareLongitudinalCurrent
  correctedResponse := .gaugeInvariantLongitudinalResponse
  transverseResponse := .retainedTransverseMeissnerResponse
  firstCoherenceCase := .ultrasonicCaseI
  secondCoherenceCase := .nuclearRelaxationCaseII
  selectedPairMomentum := 1
  opposingPairMomentum := -1
  totalPairMomentum := 0
  selectedPairSpin := 1
  opposingPairSpin := -1
  totalPairSpin := 0
  densityOfStatesValue := 1
  attractivePairingMatrixElementValue := (1 / 10 : Real)
  screenedCoulombRepulsionValue := (1 / 20 : Real)
  dimensionlessPairingCouplingValue := (1 / 10 : Real)
  phononCutoffEnergyValue := Real.sinh 10
  zeroTemperatureGapValue := 1
  sourceReportedGapValue := 1
  normalEnergyAtFermiSurfaceValue := 0
  quasiparticleEnergyAtFermiSurfaceValue := 1
  pairBreakingThresholdValue := 2
  boltzmannConstantValue := 1
  criticalTemperatureValue := (4 / 7 : Real)
  reportedPairBreakingToCriticalRatioValue := (7 / 2 : Real)
  reportedSingleGapToCriticalRatioValue := (7 / 4 : Real)
  referenceIsotopeMassValue := 1
  comparisonIsotopeMassValue := 4
  referencePhononFrequencyValue := 2
  comparisonPhononFrequencyValue := 1
  referenceElectronicPairingFactorValue := (2 / 7 : Real)
  comparisonElectronicPairingFactorValue := (2 / 7 : Real)
  referenceCriticalTemperatureValue := (4 / 7 : Real)
  comparisonCriticalTemperatureValue := (2 / 7 : Real)
  coherenceCaseOneSignValue := 1
  coherenceCaseTwoSignValue := -1
  coherenceCaseOneProbabilityValue := (1 / 4 : Real)
  coherenceCaseTwoProbabilityValue := (3 / 4 : Real)
  nambuMatrixDimension := 0
  diagonalNormalSelfEnergyValue := 0
  offDiagonalPairingSelfEnergyValue := 0
  upperOffDiagonalPairingValue := 0
  lowerOffDiagonalPairingValue := 0
  bareFermiSurfaceDispersionValue := 0
  renormalizedFermiSurfaceDispersionValue := 0
  incomingInversePropagator00 := 0
  incomingInversePropagator01 := 0
  incomingInversePropagator10 := 0
  incomingInversePropagator11 := 0
  outgoingInversePropagator00 := 0
  outgoingInversePropagator01 := 0
  outgoingInversePropagator10 := 0
  outgoingInversePropagator11 := 0
  wardVertex00 := 0
  wardVertex01 := 0
  wardVertex10 := 0
  wardVertex11 := 0
  selectedGaugeRotationAngleValue := 0
  initialPairingComponentOneValue := 0
  initialPairingComponentTwoValue := 0
  rotatedPairingComponentOneValue := 0
  rotatedPairingComponentTwoValue := 0
  quasiparticleParticleWeightValue := 1
  quasiparticleHoleWeightValue := 0
  expectedQuasiparticleChargeValue := 1
  bareLongitudinalKernelValue := 0
  collectiveLongitudinalKernelValue := 0
  correctedLongitudinalKernelValue := 0
  bareTransverseKernelValue := 1
  correctedTransverseKernelValue := 1
  zeroMomentumCollectiveFrequencyValue := 0
  finiteMomentumCollectiveFrequencySquaredValue := 0
  collectiveMomentumValue := 0
  fermiMomentumValue := 0
  electronMassValue := 0
  electronChargeValue := 0
  electronNumberDensityValue := 0
  plasmaFrequencyValue := 0
  oppositeMomentumPairingRetained := true
  oppositeSpinPairingRetained := true
  phononShellRestrictionRetained := true
  screenedCoulombCompetitionRetained := true
  constantMatrixElementApproximationRetained := true
  weakCouplingApproximationRetained := true
  originalFixedParticleNumberProjectionRetained := true
  auxiliaryProductHasIndefiniteParticleNumber := true
  variationalGroundStateExactnessProved := false
  gapGeneratedAtFinitePerturbativeOrder := false
  pairBreakingThresholdSeparatedFromSingleGap := true
  secondOrderTransitionRetained := true
  isotopeScalingRequiresFixedElectronicFactor := true
  unconditionalIsotopeScalingClaimed := false
  coherenceCasesDistinguished := true
  persistentCurrentExpectedFromRareRearrangement := true
  exactPersistentCurrentProofSupplied := false
  allHigherPhononCorrectionsIncluded := false
  generalizedHartreeFockApproximationRetained := false
  anomalousOffDiagonalSelfEnergyRetained := false
  trueManyBodyStateHasFixedCharge := true
  quasiparticleRepresentativeIsChargeEigenstate := true
  gaugeRelatedRepresentativesRetained := false
  matchedSelfEnergyVertexKernelRetained := false
  bareLongitudinalResponseGaugeInvariant := false
  wardIdentityMatrixRelationRetained := false
  collectiveLongitudinalCancellationRetained := false
  correctedPhysicalResponseGaugeInvariant := false
  transverseBCSResponseRetained := true
  neutralCollectiveModeComputedWithoutCoulomb := false
  coulombPolarizationIncludedForPlasma := false
  quasiparticleGapImpliesEverySpectrumGapped := false
  fullNonlinearGaugeResponseEstablished := false
  exactUniversalGapRatioEstablished := false

def physicalNambu1960ConservingGapReadout :
    PhysicalSourceSpectralGapReadout :=
  { physicalBCS1957ProjectedPairingReadout with
      source := .nambu1960ConservingAnomalousSelfEnergy
      mechanism := .anomalousHartreeFockSelfEnergy
      model := nambuSpectralGapControlModel
      selectedState := .gaugeDependentQuasiparticleVacuum
      comparisonState := .gaugeRotatedQuasiparticleVacuum
      auxiliaryState := .fixedNumberProjectedPairedGroundState
      selectedExcitation := .nambuParticleHoleQuasiparticle
      sourceReportedGapValue := 2
      nambuMatrixDimension := 2
      diagonalNormalSelfEnergyValue := 2
      offDiagonalPairingSelfEnergyValue := 1
      upperOffDiagonalPairingValue := 1
      lowerOffDiagonalPairingValue := 1
      bareFermiSurfaceDispersionValue := -2
      renormalizedFermiSurfaceDispersionValue := 0
      incomingInversePropagator00 := 2
      incomingInversePropagator01 := 1
      incomingInversePropagator10 := 1
      incomingInversePropagator11 := -2
      outgoingInversePropagator00 := 3
      outgoingInversePropagator01 := 1
      outgoingInversePropagator10 := 1
      outgoingInversePropagator11 := -3
      wardVertex00 := 1
      wardVertex01 := -2
      wardVertex10 := 2
      wardVertex11 := 1
      selectedGaugeRotationAngleValue := Real.pi / 2
      initialPairingComponentOneValue := 1
      initialPairingComponentTwoValue := 0
      rotatedPairingComponentOneValue := 0
      rotatedPairingComponentTwoValue := 1
      quasiparticleParticleWeightValue := (1 / 2 : Real)
      quasiparticleHoleWeightValue := (1 / 2 : Real)
      expectedQuasiparticleChargeValue := 0
      bareLongitudinalKernelValue := 1
      collectiveLongitudinalKernelValue := -1
      correctedLongitudinalKernelValue := 0
      bareTransverseKernelValue := 2
      correctedTransverseKernelValue := 2
      zeroMomentumCollectiveFrequencyValue := 0
      finiteMomentumCollectiveFrequencySquaredValue := 3
      collectiveMomentumValue := 1
      fermiMomentumValue := 3
      electronMassValue := 1
      electronChargeValue := 1
      electronNumberDensityValue := 4
      plasmaFrequencyValue := 2
      originalFixedParticleNumberProjectionRetained := false
      auxiliaryProductHasIndefiniteParticleNumber := false
      generalizedHartreeFockApproximationRetained := true
      anomalousOffDiagonalSelfEnergyRetained := true
      quasiparticleRepresentativeIsChargeEigenstate := false
      gaugeRelatedRepresentativesRetained := true
      matchedSelfEnergyVertexKernelRetained := true
      wardIdentityMatrixRelationRetained := true
      collectiveLongitudinalCancellationRetained := true
      correctedPhysicalResponseGaugeInvariant := true
      neutralCollectiveModeComputedWithoutCoulomb := true
      coulombPolarizationIncludedForPlasma := true }

def PhysicalBCSPhononProjectedPairingAt
    (readout : PhysicalSourceSpectralGapReadout) : Prop :=
  readout.source = .bardeenCooperSchrieffer1957ProjectedPairing ∧
    readout.mechanism =
        .phononAttractionAgainstScreenedCoulombRepulsion ∧
      readout.model.NonvacuousSelfConsistentSpectralGapAt ∧
        readout.model.description = .bcsVariationalPairing ∧
          readout.selectedState = .fixedNumberProjectedPairedGroundState ∧
            readout.comparisonState = .normalFermiSea ∧
              readout.auxiliaryState = .numberIndefiniteAuxiliaryProduct ∧
                readout.selectedPairMomentum +
                    readout.opposingPairMomentum = readout.totalPairMomentum ∧
                  readout.totalPairMomentum = 0 ∧
                    readout.selectedPairSpin +
                        readout.opposingPairSpin = readout.totalPairSpin ∧
                      readout.totalPairSpin = 0 ∧
                        0 < readout.densityOfStatesValue ∧
                          0 < readout.attractivePairingMatrixElementValue ∧
                            0 < readout.screenedCoulombRepulsionValue ∧
                              readout.screenedCoulombRepulsionValue <
                                  readout.attractivePairingMatrixElementValue ∧
                                readout.dimensionlessPairingCouplingValue =
                                    readout.densityOfStatesValue *
                                      readout.attractivePairingMatrixElementValue ∧
                                  0 < readout.dimensionlessPairingCouplingValue ∧
                                    readout.dimensionlessPairingCouplingValue < 1 ∧
                                      readout.zeroTemperatureGapValue *
                                          Real.sinh
                                            (1 /
                                              readout.dimensionlessPairingCouplingValue) =
                                        readout.phononCutoffEnergyValue ∧
                                        0 < readout.zeroTemperatureGapValue ∧
                                          readout.oppositeMomentumPairingRetained = true ∧
                                            readout.oppositeSpinPairingRetained = true ∧
                                              readout.phononShellRestrictionRetained = true ∧
                                                readout.screenedCoulombCompetitionRetained = true ∧
                                                  readout.constantMatrixElementApproximationRetained = true ∧
                                                    readout.weakCouplingApproximationRetained = true ∧
                                                      readout.originalFixedParticleNumberProjectionRetained = true ∧
                                                        readout.auxiliaryProductHasIndefiniteParticleNumber = true ∧
                                                          readout.variationalGroundStateExactnessProved = false ∧
                                                            readout.gapGeneratedAtFinitePerturbativeOrder = false

def PhysicalBCSSingleGapAndPairThresholdAt
    (readout : PhysicalSourceSpectralGapReadout) : Prop :=
  PhysicalBCSPhononProjectedPairingAt readout ∧
    readout.selectedExcitation = .singleBCSQuasiparticle ∧
      readout.thresholdExcitation = .brokenCooperPair ∧
        readout.normalEnergyAtFermiSurfaceValue = 0 ∧
          readout.quasiparticleEnergyAtFermiSurfaceValue ^ 2 =
              readout.normalEnergyAtFermiSurfaceValue ^ 2 +
                readout.zeroTemperatureGapValue ^ 2 ∧
            readout.pairBreakingThresholdValue =
                2 * readout.zeroTemperatureGapValue ∧
              readout.reportedPairBreakingToCriticalRatioValue =
                  (7 / 2 : Real) ∧
                readout.reportedSingleGapToCriticalRatioValue =
                    (7 / 4 : Real) ∧
                  readout.pairBreakingThresholdValue =
                    readout.reportedPairBreakingToCriticalRatioValue *
                      readout.boltzmannConstantValue *
                        readout.criticalTemperatureValue ∧
                    readout.zeroTemperatureGapValue =
                      readout.reportedSingleGapToCriticalRatioValue *
                        readout.boltzmannConstantValue *
                          readout.criticalTemperatureValue ∧
                      readout.pairBreakingThresholdSeparatedFromSingleGap = true ∧
                        readout.exactUniversalGapRatioEstablished = false

def PhysicalBCSConditionalIsotopeScalingAt
    (readout : PhysicalSourceSpectralGapReadout) : Prop :=
  PhysicalBCSSingleGapAndPairThresholdAt readout ∧
    0 < readout.referenceIsotopeMassValue ∧
      0 < readout.comparisonIsotopeMassValue ∧
        readout.referenceIsotopeMassValue ≠
            readout.comparisonIsotopeMassValue ∧
          0 < readout.referencePhononFrequencyValue ∧
            0 < readout.comparisonPhononFrequencyValue ∧
              readout.referenceIsotopeMassValue *
                  readout.referencePhononFrequencyValue ^ 2 =
                readout.comparisonIsotopeMassValue *
                  readout.comparisonPhononFrequencyValue ^ 2 ∧
                readout.referenceElectronicPairingFactorValue =
                    readout.comparisonElectronicPairingFactorValue ∧
                  readout.referenceCriticalTemperatureValue =
                      readout.referencePhononFrequencyValue *
                        readout.referenceElectronicPairingFactorValue ∧
                    readout.comparisonCriticalTemperatureValue =
                        readout.comparisonPhononFrequencyValue *
                          readout.comparisonElectronicPairingFactorValue ∧
                      readout.referenceIsotopeMassValue *
                          readout.referenceCriticalTemperatureValue ^ 2 =
                        readout.comparisonIsotopeMassValue *
                          readout.comparisonCriticalTemperatureValue ^ 2 ∧
                        readout.isotopeScalingRequiresFixedElectronicFactor = true ∧
                          readout.unconditionalIsotopeScalingClaimed = false

def PhysicalBCSCoherenceAndApproximationScopeAt
    (readout : PhysicalSourceSpectralGapReadout) : Prop :=
  PhysicalBCSSingleGapAndPairThresholdAt readout ∧
    readout.firstCoherenceCase = .ultrasonicCaseI ∧
      readout.secondCoherenceCase = .nuclearRelaxationCaseII ∧
        readout.coherenceCaseOneSignValue = 1 ∧
          readout.coherenceCaseTwoSignValue = -1 ∧
            readout.coherenceCaseOneProbabilityValue ≠
                readout.coherenceCaseTwoProbabilityValue ∧
              readout.coherenceCasesDistinguished = true ∧
                readout.secondOrderTransitionRetained = true ∧
                  readout.persistentCurrentExpectedFromRareRearrangement = true ∧
                    readout.exactPersistentCurrentProofSupplied = false ∧
                      readout.allHigherPhononCorrectionsIncluded = false

def PhysicalNambuAnomalousQuasiparticleAt
    (readout : PhysicalSourceSpectralGapReadout) : Prop :=
  readout.source = .nambu1960ConservingAnomalousSelfEnergy ∧
    readout.mechanism = .anomalousHartreeFockSelfEnergy ∧
      readout.model.NonvacuousSelfConsistentSpectralGapAt ∧
        readout.model.description = .nambuAnomalousSelfEnergy ∧
          readout.selectedState = .gaugeDependentQuasiparticleVacuum ∧
            readout.comparisonState = .gaugeRotatedQuasiparticleVacuum ∧
              readout.selectedExcitation = .nambuParticleHoleQuasiparticle ∧
                readout.nambuMatrixDimension = 2 ∧
                  0 < readout.offDiagonalPairingSelfEnergyValue ∧
                    readout.upperOffDiagonalPairingValue =
                        readout.offDiagonalPairingSelfEnergyValue ∧
                      readout.lowerOffDiagonalPairingValue =
                          readout.offDiagonalPairingSelfEnergyValue ∧
                        readout.renormalizedFermiSurfaceDispersionValue =
                          readout.bareFermiSurfaceDispersionValue +
                            readout.diagonalNormalSelfEnergyValue ∧
                          readout.quasiparticleEnergyAtFermiSurfaceValue ^ 2 =
                            readout.renormalizedFermiSurfaceDispersionValue ^ 2 +
                              readout.offDiagonalPairingSelfEnergyValue ^ 2 ∧
                            readout.sourceReportedGapValue =
                              2 * |readout.offDiagonalPairingSelfEnergyValue| ∧
                              readout.quasiparticleParticleWeightValue =
                                  (1 / 2 : Real) ∧
                                readout.quasiparticleHoleWeightValue =
                                    (1 / 2 : Real) ∧
                                  readout.expectedQuasiparticleChargeValue =
                                    readout.quasiparticleParticleWeightValue -
                                      readout.quasiparticleHoleWeightValue ∧
                                    readout.generalizedHartreeFockApproximationRetained = true ∧
                                      readout.anomalousOffDiagonalSelfEnergyRetained = true ∧
                                        readout.gapGeneratedAtFinitePerturbativeOrder = false ∧
                                          readout.trueManyBodyStateHasFixedCharge = true ∧
                                            readout.quasiparticleRepresentativeIsChargeEigenstate = false ∧
                                              readout.quasiparticleGapImpliesEverySpectrumGapped = false

def PhysicalNambuMatchedGaugeWardIdentityAt
    (readout : PhysicalSourceSpectralGapReadout) : Prop :=
  PhysicalNambuAnomalousQuasiparticleAt readout ∧
    readout.selectedGaugeRotationAngleValue = Real.pi / 2 ∧
      readout.rotatedPairingComponentOneValue =
          readout.initialPairingComponentOneValue *
            Real.cos readout.selectedGaugeRotationAngleValue ∧
        readout.rotatedPairingComponentTwoValue =
            readout.initialPairingComponentOneValue *
              Real.sin readout.selectedGaugeRotationAngleValue ∧
          readout.rotatedPairingComponentOneValue ^ 2 +
              readout.rotatedPairingComponentTwoValue ^ 2 =
            readout.initialPairingComponentOneValue ^ 2 +
              readout.initialPairingComponentTwoValue ^ 2 ∧
            readout.wardVertex00 =
                readout.outgoingInversePropagator00 -
                  readout.incomingInversePropagator00 ∧
              readout.wardVertex01 =
                  -readout.outgoingInversePropagator01 -
                    readout.incomingInversePropagator01 ∧
                readout.wardVertex10 =
                    readout.outgoingInversePropagator10 +
                      readout.incomingInversePropagator10 ∧
                  readout.wardVertex11 =
                      -readout.outgoingInversePropagator11 +
                        readout.incomingInversePropagator11 ∧
                    readout.wardVertex01 ≠ 0 ∧
                      readout.wardVertex10 ≠ 0 ∧
                        readout.bareLongitudinalKernelValue ≠ 0 ∧
                          readout.collectiveLongitudinalKernelValue ≠ 0 ∧
                            readout.correctedLongitudinalKernelValue =
                              readout.bareLongitudinalKernelValue +
                                readout.collectiveLongitudinalKernelValue ∧
                              readout.correctedLongitudinalKernelValue = 0 ∧
                                readout.correctedTransverseKernelValue =
                                    readout.bareTransverseKernelValue ∧
                                  readout.gaugeRelatedRepresentativesRetained = true ∧
                                    readout.matchedSelfEnergyVertexKernelRetained = true ∧
                                      readout.bareLongitudinalResponseGaugeInvariant = false ∧
                                        readout.wardIdentityMatrixRelationRetained = true ∧
                                          readout.collectiveLongitudinalCancellationRetained = true ∧
                                            readout.correctedPhysicalResponseGaugeInvariant = true ∧
                                              readout.transverseBCSResponseRetained = true ∧
                                                readout.fullNonlinearGaugeResponseEstablished = false

def PhysicalNambuNeutralCollectiveModeAt
    (readout : PhysicalSourceSpectralGapReadout) : Prop :=
  PhysicalNambuMatchedGaugeWardIdentityAt readout ∧
    readout.neutralCollectiveExcitation = .neutralCollectivePair ∧
      readout.zeroMomentumCollectiveFrequencyValue = 0 ∧
        0 < readout.collectiveMomentumValue ∧
          0 < readout.fermiMomentumValue ∧
            0 < readout.electronMassValue ∧
              readout.finiteMomentumCollectiveFrequencySquaredValue =
                (readout.fermiMomentumValue ^ 2 /
                    (3 * readout.electronMassValue ^ 2)) *
                  readout.collectiveMomentumValue ^ 2 ∧
                readout.model.excitationInSpectrum
                    .nambuCollectiveMode .nambuCollectiveBranch ∧
                  ¬readout.model.spectrumGappedBy
                      .nambuCollectiveBranch .nambuAnomalousGap ∧
                    readout.neutralCollectiveModeComputedWithoutCoulomb = true

def PhysicalNambuCoulombPlasmaShiftAt
    (readout : PhysicalSourceSpectralGapReadout) : Prop :=
  PhysicalNambuNeutralCollectiveModeAt readout ∧
    readout.chargedCollectiveExcitation = .coulombShiftedPlasma ∧
      0 < readout.electronChargeValue ∧
        0 < readout.electronNumberDensityValue ∧
          0 < readout.plasmaFrequencyValue ∧
            readout.plasmaFrequencyValue ^ 2 =
              readout.electronChargeValue ^ 2 *
                readout.electronNumberDensityValue /
                  readout.electronMassValue ∧
              readout.zeroMomentumCollectiveFrequencyValue <
                  readout.plasmaFrequencyValue ∧
                readout.coulombPolarizationIncludedForPlasma = true

def physicalBCSPhononAttractionErasedControl :=
  { physicalBCS1957ProjectedPairingReadout with
      attractivePairingMatrixElementValue := 0 }

def physicalBCSScreenedCoulombRepulsionErasedControl :=
  { physicalBCS1957ProjectedPairingReadout with
      screenedCoulombCompetitionRetained := false }

def physicalBCSPairMomentumConflatedControl :=
  { physicalBCS1957ProjectedPairingReadout with
      opposingPairMomentum := 1 }

def physicalBCSPairSpinConflatedControl :=
  { physicalBCS1957ProjectedPairingReadout with
      opposingPairSpin := 1 }

def physicalBCSFixedNumberProjectionErasedControl :=
  { physicalBCS1957ProjectedPairingReadout with
      selectedState := .numberIndefiniteAuxiliaryProduct
      originalFixedParticleNumberProjectionRetained := false }

def physicalBCSAuxiliaryProductConflatedControl :=
  { physicalBCS1957ProjectedPairingReadout with
      auxiliaryProductHasIndefiniteParticleNumber := false }

def physicalBCSExactVariationalStateClaimedControl :=
  { physicalBCS1957ProjectedPairingReadout with
      variationalGroundStateExactnessProved := true }

def physicalBCSFiniteOrderPerturbativeGapClaimedControl :=
  { physicalBCS1957ProjectedPairingReadout with
      gapGeneratedAtFinitePerturbativeOrder := true }

def physicalBCSSingleGapAsPairThresholdControl :=
  { physicalBCS1957ProjectedPairingReadout with
      pairBreakingThresholdValue := 1 }

def physicalBCSWeakCouplingGapRatioDoubledControl :=
  { physicalBCS1957ProjectedPairingReadout with
      reportedPairBreakingToCriticalRatioValue := 7 }

def physicalBCSExactUniversalGapRatioClaimedControl :=
  { physicalBCS1957ProjectedPairingReadout with
      exactUniversalGapRatioEstablished := true }

def physicalBCSIsotopeElectronicFactorChangedControl :=
  { physicalBCS1957ProjectedPairingReadout with
      comparisonElectronicPairingFactorValue := (3 / 7 : Real) }

def physicalBCSUnconditionalIsotopeLawClaimedControl :=
  { physicalBCS1957ProjectedPairingReadout with
      unconditionalIsotopeScalingClaimed := true }

def physicalBCSCoherenceCasesCollapsedControl :=
  { physicalBCS1957ProjectedPairingReadout with
      secondCoherenceCase := .ultrasonicCaseI }

def physicalBCSCoherenceSignsCollapsedControl :=
  { physicalBCS1957ProjectedPairingReadout with
      coherenceCaseTwoSignValue := 1 }

def physicalBCSExactPersistentCurrentClaimedControl :=
  { physicalBCS1957ProjectedPairingReadout with
      exactPersistentCurrentProofSupplied := true }

def physicalBCSHigherPhononCorrectionsClaimedControl :=
  { physicalBCS1957ProjectedPairingReadout with
      allHigherPhononCorrectionsIncluded := true }

def physicalNambuOffDiagonalPairingErasedControl :=
  { physicalNambu1960ConservingGapReadout with
      offDiagonalPairingSelfEnergyValue := 0 }

def physicalNambuDiagonalSelfEnergyErasedControl :=
  { physicalNambu1960ConservingGapReadout with
      diagonalNormalSelfEnergyValue := 0 }

def physicalNambuSourceGapConflatedWithSingleGapControl :=
  { physicalNambu1960ConservingGapReadout with
      sourceReportedGapValue := 1 }

def physicalNambuRepresentativeChargeEigenstateClaimedControl :=
  { physicalNambu1960ConservingGapReadout with
      quasiparticleRepresentativeIsChargeEigenstate := true }

def physicalNambuTrueStateFixedChargeErasedControl :=
  { physicalNambu1960ConservingGapReadout with
      trueManyBodyStateHasFixedCharge := false }

def physicalNambuWardOffDiagonalVertexErasedControl :=
  { physicalNambu1960ConservingGapReadout with
      wardVertex01 := 0 }

def physicalNambuMatchedVertexKernelErasedControl :=
  { physicalNambu1960ConservingGapReadout with
      matchedSelfEnergyVertexKernelRetained := false }

def physicalNambuGaugePhaseRotationErasedControl :=
  { physicalNambu1960ConservingGapReadout with
      rotatedPairingComponentTwoValue := 0 }

def physicalNambuBareGaugeInvarianceClaimedControl :=
  { physicalNambu1960ConservingGapReadout with
      bareLongitudinalResponseGaugeInvariant := true }

def physicalNambuCollectiveLongitudinalCancellationErasedControl :=
  { physicalNambu1960ConservingGapReadout with
      collectiveLongitudinalKernelValue := 0 }

def physicalNambuTransverseResponseErasedControl :=
  { physicalNambu1960ConservingGapReadout with
      correctedTransverseKernelValue := 0 }

def physicalNambuAllExcitationSpectraGappedControl :=
  { physicalNambu1960ConservingGapReadout with
      quasiparticleGapImpliesEverySpectrumGapped := true }

def physicalNambuNeutralCollectiveGapInsertedControl :=
  { physicalNambu1960ConservingGapReadout with
      zeroMomentumCollectiveFrequencyValue := 1 }

def physicalNambuCollectiveDispersionErasedControl :=
  { physicalNambu1960ConservingGapReadout with
      finiteMomentumCollectiveFrequencySquaredValue := 1 }

def physicalNambuCoulombPolarizationErasedControl :=
  { physicalNambu1960ConservingGapReadout with
      coulombPolarizationIncludedForPlasma := false }

def physicalNambuPlasmaFrequencyConflatedWithNeutralModeControl :=
  { physicalNambu1960ConservingGapReadout with
      plasmaFrequencyValue := 0 }

def physicalNambuFullNonlinearGaugeResponseClaimedControl :=
  { physicalNambu1960ConservingGapReadout with
      fullNonlinearGaugeResponseEstablished := true }

def physicalSpectralGapPossibility :
    PossibilityStatusContext
      PhysicalGapScopeClaim PhysicalSpectralGapSource where
  consideredPossibleAt claim source :=
    match claim, source with
    | .unconditionalIsotopeLawAcrossArbitraryMetals,
        .bardeenCooperSchrieffer1957ProjectedPairing => True
    | .originalVariationalStateProvedExactEigenstate,
        .bardeenCooperSchrieffer1957ProjectedPairing => True
    | .persistentCurrentExactlyProvedWithoutBarrierAssumption,
        .bardeenCooperSchrieffer1957ProjectedPairing => True
    | .allHigherPhononCorrectionsCalculated,
        .bardeenCooperSchrieffer1957ProjectedPairing => True
    | .everyPhysicalExcitationSpectrumHasTheSameGap,
        .nambu1960ConservingAnomalousSelfEnergy => True
    | .fullNonlinearElectromagneticGaugeResponseProved,
        .nambu1960ConservingAnomalousSelfEnergy => True
    | _, _ => False

def physicalSpectralGapEstablishment :
    EstablishmentStatusContext
      PhysicalGapScopeClaim PhysicalSpectralGapSource where
  establishedAt claim source :=
    match claim, source with
    | .phononShellOppositeMomentumSpinPairing,
        .bardeenCooperSchrieffer1957ProjectedPairing => True
    | .fixedNumberProjectedPairedGroundState,
        .bardeenCooperSchrieffer1957ProjectedPairing => True
    | .separateQuasiparticleAndPairBreakingThresholds,
        .bardeenCooperSchrieffer1957ProjectedPairing => True
    | .conditionalIsotopeMassScaling,
        .bardeenCooperSchrieffer1957ProjectedPairing => True
    | .twoDistinctSourceCoherenceCases,
        .bardeenCooperSchrieffer1957ProjectedPairing => True
    | .nonperturbativeAnomalousQuasiparticleGap,
        .nambu1960ConservingAnomalousSelfEnergy => True
    | .matchedMatrixWardVertexGaugeRestoration,
        .nambu1960ConservingAnomalousSelfEnergy => True
    | .neutralGaplessCollectivePair,
        .nambu1960ConservingAnomalousSelfEnergy => True
    | .coulombShiftedPlasmaCollectivePair,
        .nambu1960ConservingAnomalousSelfEnergy => True
    | _, _ => False

theorem physical_bcs_projected_phonon_pairing_is_nonvacuous :
    PhysicalBCSPhononProjectedPairingAt
        physicalBCS1957ProjectedPairingReadout ∧
      physicalBCS1957ProjectedPairingReadout.totalPairMomentum = 0 := by
  norm_num [PhysicalBCSPhononProjectedPairingAt,
    physicalBCS1957ProjectedPairingReadout,
    physicalBcsSpectralGapModel, physicalBcsSpectralGapContext,
    SelfConsistentSpectralGapModel.NonvacuousSelfConsistentSpectralGapAt,
    calculationModel]


theorem physical_bcs_single_gap_and_pair_threshold_are_nonvacuous :
    PhysicalBCSSingleGapAndPairThresholdAt
        physicalBCS1957ProjectedPairingReadout ∧
      physicalBCS1957ProjectedPairingReadout.pairBreakingThresholdValue = 2 := by
  norm_num [PhysicalBCSSingleGapAndPairThresholdAt,
    PhysicalBCSPhononProjectedPairingAt,
    physicalBCS1957ProjectedPairingReadout,
    physicalBcsSpectralGapModel, physicalBcsSpectralGapContext,
    SelfConsistentSpectralGapModel.NonvacuousSelfConsistentSpectralGapAt,
    calculationModel]
  aesop

theorem physical_bcs_conditional_isotope_scaling_is_nonvacuous :
    PhysicalBCSConditionalIsotopeScalingAt
        physicalBCS1957ProjectedPairingReadout ∧
      physicalBCS1957ProjectedPairingReadout.comparisonIsotopeMassValue = 4 := by
  norm_num [PhysicalBCSConditionalIsotopeScalingAt,
    PhysicalBCSSingleGapAndPairThresholdAt,
    PhysicalBCSPhononProjectedPairingAt,
    physicalBCS1957ProjectedPairingReadout,
    physicalBcsSpectralGapModel, physicalBcsSpectralGapContext,
    SelfConsistentSpectralGapModel.NonvacuousSelfConsistentSpectralGapAt,
    calculationModel]
  aesop

theorem physical_bcs_distinct_coherence_cases_are_nonvacuous :
    PhysicalBCSCoherenceAndApproximationScopeAt
        physicalBCS1957ProjectedPairingReadout ∧
      physicalBCS1957ProjectedPairingReadout.coherenceCaseTwoSignValue = -1 := by
  norm_num [PhysicalBCSCoherenceAndApproximationScopeAt,
    PhysicalBCSSingleGapAndPairThresholdAt,
    PhysicalBCSPhononProjectedPairingAt,
    physicalBCS1957ProjectedPairingReadout,
    physicalBcsSpectralGapModel, physicalBcsSpectralGapContext,
    SelfConsistentSpectralGapModel.NonvacuousSelfConsistentSpectralGapAt,
    calculationModel]
  aesop

theorem physical_nambu_anomalous_quasiparticle_gap_is_nonvacuous :
    PhysicalNambuAnomalousQuasiparticleAt
        physicalNambu1960ConservingGapReadout ∧
      physicalNambu1960ConservingGapReadout.sourceReportedGapValue = 2 := by
  norm_num [PhysicalNambuAnomalousQuasiparticleAt,
    physicalNambu1960ConservingGapReadout,
    physicalBCS1957ProjectedPairingReadout,
    nambuSpectralGapControlModel, nambuSpectralGapControlContext,
    physicalBcsSpectralGapContext,
    SelfConsistentSpectralGapModel.NonvacuousSelfConsistentSpectralGapAt,
    calculationModel]

theorem physical_nambu_matched_matrix_ward_identity_is_nonvacuous :
    PhysicalNambuMatchedGaugeWardIdentityAt
        physicalNambu1960ConservingGapReadout ∧
      physicalNambu1960ConservingGapReadout.wardVertex01 = -2 := by
  norm_num [PhysicalNambuMatchedGaugeWardIdentityAt,
    PhysicalNambuAnomalousQuasiparticleAt,
    physicalNambu1960ConservingGapReadout,
    physicalBCS1957ProjectedPairingReadout,
    nambuSpectralGapControlModel, nambuSpectralGapControlContext,
    physicalBcsSpectralGapContext,
    SelfConsistentSpectralGapModel.NonvacuousSelfConsistentSpectralGapAt,
    calculationModel]
  aesop

theorem physical_nambu_neutral_collective_pair_is_nonvacuous :
    PhysicalNambuNeutralCollectiveModeAt
        physicalNambu1960ConservingGapReadout ∧
      physicalNambu1960ConservingGapReadout.zeroMomentumCollectiveFrequencyValue =
        0 := by
  norm_num [PhysicalNambuNeutralCollectiveModeAt,
    PhysicalNambuMatchedGaugeWardIdentityAt,
    PhysicalNambuAnomalousQuasiparticleAt,
    physicalNambu1960ConservingGapReadout,
    physicalBCS1957ProjectedPairingReadout,
    nambuSpectralGapControlModel, nambuSpectralGapControlContext,
    physicalBcsSpectralGapContext,
    SelfConsistentSpectralGapModel.NonvacuousSelfConsistentSpectralGapAt,
    calculationModel]
  aesop

theorem physical_nambu_coulomb_shifted_plasma_mode_is_nonvacuous :
    PhysicalNambuCoulombPlasmaShiftAt
        physicalNambu1960ConservingGapReadout ∧
      physicalNambu1960ConservingGapReadout.plasmaFrequencyValue = 2 := by
  norm_num [PhysicalNambuCoulombPlasmaShiftAt,
    PhysicalNambuNeutralCollectiveModeAt,
    PhysicalNambuMatchedGaugeWardIdentityAt,
    PhysicalNambuAnomalousQuasiparticleAt,
    physicalNambu1960ConservingGapReadout,
    physicalBCS1957ProjectedPairingReadout,
    nambuSpectralGapControlModel, nambuSpectralGapControlContext,
    physicalBcsSpectralGapContext,
    SelfConsistentSpectralGapModel.NonvacuousSelfConsistentSpectralGapAt,
    calculationModel]
  aesop

theorem bcs_phonon_attraction_coulomb_screening_and_pair_quantum_numbers_are_distinct :
    physicalBCS1957ProjectedPairingReadout.selectedPairMomentum = 1 ∧
      physicalBCS1957ProjectedPairingReadout.opposingPairMomentum = -1 ∧
        physicalBCS1957ProjectedPairingReadout.totalPairSpin = 0 ∧
          ¬PhysicalBCSPhononProjectedPairingAt
              physicalBCSPhononAttractionErasedControl ∧
            ¬PhysicalBCSPhononProjectedPairingAt
                physicalBCSScreenedCoulombRepulsionErasedControl ∧
              ¬PhysicalBCSPhononProjectedPairingAt
                  physicalBCSPairMomentumConflatedControl ∧
                ¬PhysicalBCSPhononProjectedPairingAt
                  physicalBCSPairSpinConflatedControl := by
  norm_num [PhysicalBCSPhononProjectedPairingAt,
    physicalBCSPhononAttractionErasedControl,
    physicalBCSScreenedCoulombRepulsionErasedControl,
    physicalBCSPairMomentumConflatedControl,
    physicalBCSPairSpinConflatedControl,
    physicalBCS1957ProjectedPairingReadout]

theorem bcs_original_fixed_number_projection_is_not_the_auxiliary_product :
    physicalBCS1957ProjectedPairingReadout.originalFixedParticleNumberProjectionRetained =
        true ∧
      physicalBCS1957ProjectedPairingReadout.auxiliaryProductHasIndefiniteParticleNumber =
          true ∧
        physicalBCS1957ProjectedPairingReadout.variationalGroundStateExactnessProved =
            false ∧
          ¬PhysicalBCSPhononProjectedPairingAt
              physicalBCSFixedNumberProjectionErasedControl ∧
            ¬PhysicalBCSPhononProjectedPairingAt
                physicalBCSAuxiliaryProductConflatedControl ∧
              ¬PhysicalBCSPhononProjectedPairingAt
                physicalBCSExactVariationalStateClaimedControl := by
  norm_num [PhysicalBCSPhononProjectedPairingAt,
    physicalBCSFixedNumberProjectionErasedControl,
    physicalBCSAuxiliaryProductConflatedControl,
    physicalBCSExactVariationalStateClaimedControl,
    physicalBCS1957ProjectedPairingReadout]

theorem bcs_single_quasiparticle_gap_is_half_the_pair_breaking_threshold :
    physicalBCS1957ProjectedPairingReadout.zeroTemperatureGapValue = 1 ∧
      physicalBCS1957ProjectedPairingReadout.pairBreakingThresholdValue = 2 ∧
        physicalBCS1957ProjectedPairingReadout.reportedPairBreakingToCriticalRatioValue =
            (7 / 2 : Real) ∧
          physicalBCS1957ProjectedPairingReadout.reportedSingleGapToCriticalRatioValue =
              (7 / 4 : Real) ∧
            ¬PhysicalBCSSingleGapAndPairThresholdAt
                physicalBCSSingleGapAsPairThresholdControl ∧
              ¬PhysicalBCSSingleGapAndPairThresholdAt
                  physicalBCSWeakCouplingGapRatioDoubledControl ∧
                ¬PhysicalBCSSingleGapAndPairThresholdAt
                  physicalBCSExactUniversalGapRatioClaimedControl := by
  norm_num [PhysicalBCSSingleGapAndPairThresholdAt,
    physicalBCSSingleGapAsPairThresholdControl,
    physicalBCSWeakCouplingGapRatioDoubledControl,
    physicalBCSExactUniversalGapRatioClaimedControl,
    physicalBCS1957ProjectedPairingReadout]

theorem bcs_isotope_scaling_requires_fixed_electronic_pairing_factor :
    physicalBCS1957ProjectedPairingReadout.referenceIsotopeMassValue = 1 ∧
      physicalBCS1957ProjectedPairingReadout.comparisonIsotopeMassValue = 4 ∧
        physicalBCS1957ProjectedPairingReadout.referencePhononFrequencyValue = 2 ∧
          physicalBCS1957ProjectedPairingReadout.comparisonPhononFrequencyValue = 1 ∧
            ¬PhysicalBCSConditionalIsotopeScalingAt
                physicalBCSIsotopeElectronicFactorChangedControl ∧
              ¬PhysicalBCSConditionalIsotopeScalingAt
                physicalBCSUnconditionalIsotopeLawClaimedControl := by
  norm_num [PhysicalBCSConditionalIsotopeScalingAt,
    PhysicalBCSSingleGapAndPairThresholdAt,
    PhysicalBCSPhononProjectedPairingAt,
    physicalBCSIsotopeElectronicFactorChangedControl,
    physicalBCSUnconditionalIsotopeLawClaimedControl,
    physicalBCS1957ProjectedPairingReadout]

theorem bcs_coherence_cases_and_qualified_current_argument_are_distinct :
    physicalBCS1957ProjectedPairingReadout.coherenceCaseOneSignValue = 1 ∧
      physicalBCS1957ProjectedPairingReadout.coherenceCaseTwoSignValue = -1 ∧
        physicalBCS1957ProjectedPairingReadout.exactPersistentCurrentProofSupplied =
            false ∧
          ¬PhysicalBCSCoherenceAndApproximationScopeAt
              physicalBCSCoherenceCasesCollapsedControl ∧
            ¬PhysicalBCSCoherenceAndApproximationScopeAt
                physicalBCSCoherenceSignsCollapsedControl ∧
              ¬PhysicalBCSCoherenceAndApproximationScopeAt
                  physicalBCSExactPersistentCurrentClaimedControl ∧
                ¬PhysicalBCSCoherenceAndApproximationScopeAt
                  physicalBCSHigherPhononCorrectionsClaimedControl := by
  norm_num [PhysicalBCSCoherenceAndApproximationScopeAt,
    PhysicalBCSSingleGapAndPairThresholdAt,
    PhysicalBCSPhononProjectedPairingAt,
    physicalBCSCoherenceCasesCollapsedControl,
    physicalBCSCoherenceSignsCollapsedControl,
    physicalBCSExactPersistentCurrentClaimedControl,
    physicalBCSHigherPhononCorrectionsClaimedControl,
    physicalBCS1957ProjectedPairingReadout]
  aesop

theorem bcs_nonperturbative_gap_does_not_follow_from_finite_order_pairing :
    physicalBCS1957ProjectedPairingReadout.gapGeneratedAtFinitePerturbativeOrder =
        false ∧
      ¬PhysicalBCSPhononProjectedPairingAt
        physicalBCSFiniteOrderPerturbativeGapClaimedControl := by
  norm_num [PhysicalBCSPhononProjectedPairingAt,
    physicalBCSFiniteOrderPerturbativeGapClaimedControl,
    physicalBCS1957ProjectedPairingReadout]

theorem nambu_anomalous_gap_requires_diagonal_and_off_diagonal_self_energy :
    physicalNambu1960ConservingGapReadout.nambuMatrixDimension = 2 ∧
      physicalNambu1960ConservingGapReadout.offDiagonalPairingSelfEnergyValue =
          1 ∧
        physicalNambu1960ConservingGapReadout.sourceReportedGapValue = 2 ∧
          ¬PhysicalNambuAnomalousQuasiparticleAt
              physicalNambuOffDiagonalPairingErasedControl ∧
            ¬PhysicalNambuAnomalousQuasiparticleAt
                physicalNambuDiagonalSelfEnergyErasedControl ∧
              ¬PhysicalNambuAnomalousQuasiparticleAt
                physicalNambuSourceGapConflatedWithSingleGapControl := by
  norm_num [PhysicalNambuAnomalousQuasiparticleAt,
    physicalNambuOffDiagonalPairingErasedControl,
    physicalNambuDiagonalSelfEnergyErasedControl,
    physicalNambuSourceGapConflatedWithSingleGapControl,
    physicalNambu1960ConservingGapReadout,
    physicalBCS1957ProjectedPairingReadout]

theorem nambu_fixed_charge_physical_state_is_not_charge_eigenstate_quasiparticle :
    physicalNambu1960ConservingGapReadout.trueManyBodyStateHasFixedCharge = true ∧
      physicalNambu1960ConservingGapReadout.quasiparticleRepresentativeIsChargeEigenstate =
          false ∧
        physicalNambu1960ConservingGapReadout.quasiparticleParticleWeightValue =
            (1 / 2 : Real) ∧
          physicalNambu1960ConservingGapReadout.quasiparticleHoleWeightValue =
              (1 / 2 : Real) ∧
            ¬PhysicalNambuAnomalousQuasiparticleAt
                physicalNambuRepresentativeChargeEigenstateClaimedControl ∧
              ¬PhysicalNambuAnomalousQuasiparticleAt
                physicalNambuTrueStateFixedChargeErasedControl := by
  norm_num [PhysicalNambuAnomalousQuasiparticleAt,
    physicalNambuRepresentativeChargeEigenstateClaimedControl,
    physicalNambuTrueStateFixedChargeErasedControl,
    physicalNambu1960ConservingGapReadout,
    physicalBCS1957ProjectedPairingReadout]

theorem nambu_gauge_phase_rotation_keeps_pairing_radius_but_changes_components :
    physicalNambu1960ConservingGapReadout.initialPairingComponentOneValue = 1 ∧
      physicalNambu1960ConservingGapReadout.rotatedPairingComponentOneValue =
          0 ∧
        physicalNambu1960ConservingGapReadout.rotatedPairingComponentTwoValue =
            1 ∧
          ¬PhysicalNambuMatchedGaugeWardIdentityAt
            physicalNambuGaugePhaseRotationErasedControl := by
  norm_num [PhysicalNambuMatchedGaugeWardIdentityAt,
    PhysicalNambuAnomalousQuasiparticleAt,
    physicalNambuGaugePhaseRotationErasedControl,
    physicalNambu1960ConservingGapReadout,
    physicalBCS1957ProjectedPairingReadout]

theorem nambu_matrix_ward_identity_retains_noncommuting_off_diagonal_vertex :
    physicalNambu1960ConservingGapReadout.wardVertex01 = -2 ∧
      physicalNambu1960ConservingGapReadout.wardVertex10 = 2 ∧
        ¬PhysicalNambuMatchedGaugeWardIdentityAt
            physicalNambuWardOffDiagonalVertexErasedControl ∧
          ¬PhysicalNambuMatchedGaugeWardIdentityAt
            physicalNambuMatchedVertexKernelErasedControl := by
  norm_num [PhysicalNambuMatchedGaugeWardIdentityAt,
    PhysicalNambuAnomalousQuasiparticleAt,
    physicalNambuWardOffDiagonalVertexErasedControl,
    physicalNambuMatchedVertexKernelErasedControl,
    physicalNambu1960ConservingGapReadout,
    physicalBCS1957ProjectedPairingReadout]

theorem nambu_collective_longitudinal_cancellation_preserves_transverse_response :
    physicalNambu1960ConservingGapReadout.bareLongitudinalKernelValue = 1 ∧
      physicalNambu1960ConservingGapReadout.collectiveLongitudinalKernelValue =
          -1 ∧
        physicalNambu1960ConservingGapReadout.correctedLongitudinalKernelValue =
            0 ∧
          physicalNambu1960ConservingGapReadout.correctedTransverseKernelValue =
              2 ∧
            ¬PhysicalNambuMatchedGaugeWardIdentityAt
                physicalNambuBareGaugeInvarianceClaimedControl ∧
              ¬PhysicalNambuMatchedGaugeWardIdentityAt
                  physicalNambuCollectiveLongitudinalCancellationErasedControl ∧
                ¬PhysicalNambuMatchedGaugeWardIdentityAt
                  physicalNambuTransverseResponseErasedControl := by
  norm_num [PhysicalNambuMatchedGaugeWardIdentityAt,
    PhysicalNambuAnomalousQuasiparticleAt,
    physicalNambuBareGaugeInvarianceClaimedControl,
    physicalNambuCollectiveLongitudinalCancellationErasedControl,
    physicalNambuTransverseResponseErasedControl,
    physicalNambu1960ConservingGapReadout,
    physicalBCS1957ProjectedPairingReadout]

theorem nambu_quasiparticle_gap_coexists_with_gapless_collective_spectrum :
    physicalNambu1960ConservingGapReadout.zeroTemperatureGapValue = 1 ∧
      physicalNambu1960ConservingGapReadout.zeroMomentumCollectiveFrequencyValue =
          0 ∧
        ¬PhysicalNambuAnomalousQuasiparticleAt
            physicalNambuAllExcitationSpectraGappedControl ∧
          ¬PhysicalNambuNeutralCollectiveModeAt
            physicalNambuNeutralCollectiveGapInsertedControl := by
  norm_num [PhysicalNambuNeutralCollectiveModeAt,
    PhysicalNambuMatchedGaugeWardIdentityAt,
    PhysicalNambuAnomalousQuasiparticleAt,
    physicalNambuAllExcitationSpectraGappedControl,
    physicalNambuNeutralCollectiveGapInsertedControl,
    physicalNambu1960ConservingGapReadout,
    physicalBCS1957ProjectedPairingReadout]

theorem nambu_neutral_pair_dispersion_needs_its_fermi_velocity_coefficient :
    physicalNambu1960ConservingGapReadout.finiteMomentumCollectiveFrequencySquaredValue =
        3 ∧
      ¬PhysicalNambuNeutralCollectiveModeAt
        physicalNambuCollectiveDispersionErasedControl := by
  constructor
  · rfl
  · intro collective
    have dispersion := collective.2.2.2.2.2.2.1
    have impossible : (1 : Real) = 3 := by
      norm_num [physicalNambuCollectiveDispersionErasedControl,
        physicalNambu1960ConservingGapReadout,
        physicalBCS1957ProjectedPairingReadout] at dispersion
      exact dispersion
    norm_num at impossible

theorem nambu_coulomb_polarization_shifts_neutral_mode_to_finite_plasma_frequency :
    physicalNambu1960ConservingGapReadout.zeroMomentumCollectiveFrequencyValue =
        0 ∧
      physicalNambu1960ConservingGapReadout.plasmaFrequencyValue = 2 ∧
        ¬PhysicalNambuCoulombPlasmaShiftAt
            physicalNambuCoulombPolarizationErasedControl ∧
          ¬PhysicalNambuCoulombPlasmaShiftAt
            physicalNambuPlasmaFrequencyConflatedWithNeutralModeControl := by
  norm_num [PhysicalNambuCoulombPlasmaShiftAt,
    PhysicalNambuNeutralCollectiveModeAt,
    PhysicalNambuMatchedGaugeWardIdentityAt,
    PhysicalNambuAnomalousQuasiparticleAt,
    physicalNambuCoulombPolarizationErasedControl,
    physicalNambuPlasmaFrequencyConflatedWithNeutralModeControl,
    physicalNambu1960ConservingGapReadout,
    physicalBCS1957ProjectedPairingReadout]

theorem nambu_linear_gauge_restoration_does_not_establish_full_nonlinear_response :
    physicalNambu1960ConservingGapReadout.correctedPhysicalResponseGaugeInvariant =
        true ∧
      physicalNambu1960ConservingGapReadout.fullNonlinearGaugeResponseEstablished =
          false ∧
        ¬PhysicalNambuMatchedGaugeWardIdentityAt
          physicalNambuFullNonlinearGaugeResponseClaimedControl := by
  norm_num [PhysicalNambuMatchedGaugeWardIdentityAt,
    PhysicalNambuAnomalousQuasiparticleAt,
    physicalNambuFullNonlinearGaugeResponseClaimedControl,
    physicalNambu1960ConservingGapReadout,
    physicalBCS1957ProjectedPairingReadout]

theorem bcs_number_projected_pairing_and_nambu_gauge_restoration_are_distinct :
    physicalBCS1957ProjectedPairingReadout.source ≠
        physicalNambu1960ConservingGapReadout.source ∧
      physicalBCS1957ProjectedPairingReadout.mechanism ≠
          physicalNambu1960ConservingGapReadout.mechanism ∧
        physicalBCS1957ProjectedPairingReadout.selectedState ≠
            physicalNambu1960ConservingGapReadout.selectedState ∧
          physicalBCS1957ProjectedPairingReadout.model.description ≠
            physicalNambu1960ConservingGapReadout.model.description := by
  simp [physicalBCS1957ProjectedPairingReadout,
    physicalNambu1960ConservingGapReadout,
    physicalBcsSpectralGapModel, nambuSpectralGapControlModel,
    nambuSpectralGapControlContext, physicalBcsSpectralGapContext,
    calculationModel]

theorem spectral_gap_source_overclaims_remain_epistemically_open :
    physicalSpectralGapPossibility.TentativeAt
        physicalSpectralGapEstablishment
        .unconditionalIsotopeLawAcrossArbitraryMetals
          .bardeenCooperSchrieffer1957ProjectedPairing ∧
      physicalSpectralGapPossibility.TentativeAt
          physicalSpectralGapEstablishment
          .originalVariationalStateProvedExactEigenstate
            .bardeenCooperSchrieffer1957ProjectedPairing ∧
        physicalSpectralGapPossibility.TentativeAt
            physicalSpectralGapEstablishment
            .persistentCurrentExactlyProvedWithoutBarrierAssumption
              .bardeenCooperSchrieffer1957ProjectedPairing ∧
          physicalSpectralGapPossibility.TentativeAt
              physicalSpectralGapEstablishment
              .everyPhysicalExcitationSpectrumHasTheSameGap
                .nambu1960ConservingAnomalousSelfEnergy ∧
            physicalSpectralGapPossibility.TentativeAt
                physicalSpectralGapEstablishment
                .fullNonlinearElectromagneticGaugeResponseProved
                  .nambu1960ConservingAnomalousSelfEnergy ∧
              ¬physicalSpectralGapEstablishment.establishedAt
                  .quasiparticleRepresentativeIsChargeEigenstate
                    .nambu1960ConservingAnomalousSelfEnergy := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalSpectralGapPossibility, physicalSpectralGapEstablishment]

theorem spectral_gap_sources_distinguish_number_projection_anomalous_ward_and_collective_scope :
    PhysicalBCSConditionalIsotopeScalingAt
        physicalBCS1957ProjectedPairingReadout ∧
      PhysicalBCSCoherenceAndApproximationScopeAt
          physicalBCS1957ProjectedPairingReadout ∧
        PhysicalNambuMatchedGaugeWardIdentityAt
            physicalNambu1960ConservingGapReadout ∧
          PhysicalNambuCoulombPlasmaShiftAt
              physicalNambu1960ConservingGapReadout ∧
            physicalBCS1957ProjectedPairingReadout.pairBreakingThresholdValue =
                2 * physicalBCS1957ProjectedPairingReadout.zeroTemperatureGapValue ∧
              physicalNambu1960ConservingGapReadout.zeroMomentumCollectiveFrequencyValue <
                physicalNambu1960ConservingGapReadout.plasmaFrequencyValue ∧
                ¬physicalSpectralGapEstablishment.establishedAt
                  .everyPhysicalExcitationSpectrumHasTheSameGap
                    .nambu1960ConservingAnomalousSelfEnergy := by
  refine ⟨physical_bcs_conditional_isotope_scaling_is_nonvacuous.1,
    physical_bcs_distinct_coherence_cases_are_nonvacuous.1,
    physical_nambu_matched_matrix_ward_identity_is_nonvacuous.1,
    physical_nambu_coulomb_shifted_plasma_mode_is_nonvacuous.1,
    ?_, ?_, ?_⟩
  · norm_num [physicalBCS1957ProjectedPairingReadout]
  · norm_num [physicalNambu1960ConservingGapReadout,
      physicalBCS1957ProjectedPairingReadout]
  · simp [physicalSpectralGapEstablishment]

end

end Countermodels

end SelfConsistentSpectralGapContext

end PhysicsLogic.Framework
