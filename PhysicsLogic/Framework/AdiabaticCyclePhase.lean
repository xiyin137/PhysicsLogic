import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes

/-!
# Adiabatic Closed-Cycle Phase

Berry 1984 and Arovas-Schrieffer-Wilczek 1984 independently use the same
narrow logical pattern. A parameter-dependent family is transported slowly
around a closed cycle while remaining in a selected sector. A paper-local
adiabatic calculation then supplies an additional cycle phase, distinct from
the ordinary dynamical phase, whose value is independent of traversal
duration.

This module extracts only that repeated pattern. It does not require a
connection, curvature, gauge choice, spectral formula, interference
experiment, charge interpretation, or statistics interpretation. Those
stronger constructions remain paper-local or belong to
`Framework.AdiabaticHolonomy`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uFamily uParameterSpace uCycle uSector uPhase uTheory uWorld uDerivation

/-- Typed data selected by one slow closed-cycle phase constraint. -/
structure AdiabaticClosedCycleConstraint
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Phase : Type uPhase) where
  family : Family
  parameterSpace : ParameterSpace
  cycle : Cycle
  sector : Sector
  phase : Phase

/-- The selected additional, nondynamical, duration-independent cycle phase. -/
structure NondynamicalCyclePhasePhenomenon
    (Family : Type uFamily)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Phase : Type uPhase) where
  family : Family
  cycle : Cycle
  sector : Sector
  phase : Phase

/--
The proof-free selected calculation retains its physical indices and every
relation family used by the shared route. It contains no proof that the cycle
is admissible or that the phase is obtained.
-/
structure AdiabaticCyclePhaseModel
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Phase : Type uPhase) where
  family : Family
  parameterSpace : ParameterSpace
  cycle : Cycle
  sector : Sector
  phase : Phase
  familyDependsOnParameters : Family → ParameterSpace → Prop
  cycleLiesInParameterSpace : Cycle → ParameterSpace → Prop
  cycleIsClosed : Cycle → Prop
  cycleIsSlowEnough : Family → Cycle → Prop
  selectedSectorTransportableAlong : Family → Sector → Cycle → Prop
  cycleReturnsFamilyToEquivalentForm : Family → Cycle → Prop
  additionalPhaseObtained : Family → Sector → Cycle → Phase → Prop
  additionalPhaseDistinctFromDynamicalPhase :
    Family → Sector → Cycle → Phase → Prop
  phaseIndependentOfTraversalDuration : Phase → Cycle → Prop

/--
Proof-free source constraint for one paper-local adiabatic-cycle derivation.
It retains the exact shared model, a typed derivation token, and the
paper-owned realization relation, but no proof that the derivation obtains
and no phase result.
-/
structure AdiabaticCyclePhaseSourceConstraint
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Phase : Type uPhase)
    (Derivation : Type uDerivation) where
  model : AdiabaticCyclePhaseModel
    Family ParameterSpace Cycle Sector Phase
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

namespace AdiabaticCyclePhaseModel

variable
  {Family : Type uFamily}
  {ParameterSpace : Type uParameterSpace}
  {Cycle : Type uCycle}
  {Sector : Type uSector}
  {Phase : Type uPhase}

def SelectedSetupAt
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) : Prop :=
  model.familyDependsOnParameters model.family model.parameterSpace ∧
    model.cycleLiesInParameterSpace model.cycle model.parameterSpace ∧
      model.cycleIsClosed model.cycle ∧
        model.cycleIsSlowEnough model.family model.cycle ∧
          model.selectedSectorTransportableAlong
            model.family model.sector model.cycle ∧
            model.cycleReturnsFamilyToEquivalentForm
              model.family model.cycle

/--
The exact output expected from the paper-local adiabatic theorem and phase
calculation. The implication keeps the calculation separate from its setup.
-/
def PhaseCalculationAt
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) : Prop :=
  model.SelectedSetupAt →
    model.additionalPhaseObtained
        model.family model.sector model.cycle model.phase ∧
      model.additionalPhaseDistinctFromDynamicalPhase
        model.family model.sector model.cycle model.phase ∧
        model.phaseIndependentOfTraversalDuration model.phase model.cycle

def TechnicalRouteApplicableAt
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) : Prop :=
  model.SelectedSetupAt ∧ model.PhaseCalculationAt

/--
The complete inhabited closed-cycle phase route, stated directly on all five
selected physical values and all nine retained relation families. Unlike the
implication-valued phase-calculation contract, every setup condition and every
phase output holds at one selected model.
-/
def NonvacuousAdiabaticCyclePhaseAt
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) : Prop :=
  model.familyDependsOnParameters model.family model.parameterSpace ∧
    model.cycleLiesInParameterSpace model.cycle model.parameterSpace ∧
    model.cycleIsClosed model.cycle ∧
    model.cycleIsSlowEnough model.family model.cycle ∧
    model.selectedSectorTransportableAlong
      model.family model.sector model.cycle ∧
    model.cycleReturnsFamilyToEquivalentForm model.family model.cycle ∧
    model.additionalPhaseObtained
      model.family model.sector model.cycle model.phase ∧
    model.additionalPhaseDistinctFromDynamicalPhase
      model.family model.sector model.cycle model.phase ∧
    model.phaseIndependentOfTraversalDuration model.phase model.cycle

def selectedAdiabaticClosedCycleConstraint
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) :
    AdiabaticClosedCycleConstraint
      Family ParameterSpace Cycle Sector Phase where
  family := model.family
  parameterSpace := model.parameterSpace
  cycle := model.cycle
  sector := model.sector
  phase := model.phase

/-- The exact selected model paired with one paper-local derivation. -/
def selectedAdiabaticCyclePhaseSourceConstraint
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    AdiabaticCyclePhaseSourceConstraint
      Family ParameterSpace Cycle Sector Phase Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedNondynamicalCyclePhasePhenomenon
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) :
    NondynamicalCyclePhasePhenomenon Family Cycle Sector Phase where
  family := model.family
  cycle := model.cycle
  sector := model.sector
  phase := model.phase

end AdiabaticCyclePhaseModel

/-- The containing theory remains distinct from the calculation model. -/
structure AdiabaticCyclePhaseTheory
    (Theory : Type uTheory)
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Phase : Type uPhase) where
  theory : Theory
  model : AdiabaticCyclePhaseModel
    Family ParameterSpace Cycle Sector Phase

/-- The represented physical system remains distinct from model and theory. -/
structure AdiabaticCyclePhaseWorld
    (World : Type uWorld)
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Phase : Type uPhase) where
  world : World
  model : AdiabaticCyclePhaseModel
    Family ParameterSpace Cycle Sector Phase

/-- Exactly the claims established by the repeated adiabatic-cycle route. -/
inductive AdiabaticCyclePhaseClaim where
  | selectedAdiabaticCyclePhaseSemantics
  | selectedSetup
  | phaseCalculation
  | routeApplicable
  | additionalCyclePhase
  | distinctFromDynamicalPhase
  | traversalDurationIndependent
  | establishedCyclePhase
deriving DecidableEq, Repr

/--
Paper-local theory and world meanings. These relations transfer an already
established model result; they do not supply the adiabatic calculation.
-/
structure AdiabaticCyclePhaseInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Phase : Type uPhase) where
  theoryUsesCyclePhaseModel :
    Theory →
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase → Prop
  cyclePhaseModelRepresentsWorld :
    AdiabaticCyclePhaseModel
      Family ParameterSpace Cycle Sector Phase →
        World → Prop
  theoryClaim :
    Theory →
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase →
          AdiabaticCyclePhaseClaim → Prop
  physicalClaim :
    World →
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase →
          AdiabaticCyclePhaseClaim → Prop

/--
Shared semantics for the minimal adiabatic closed-cycle phase route.
Unresolved physics and mathematics are represented by predicates and explicit
theorem hypotheses, not proof fields.
-/
structure AdiabaticCyclePhaseContext
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Phase : Type uPhase) where
  selectedFamily : Family
  selectedParameterSpace : ParameterSpace
  selectedCycle : Cycle
  selectedSector : Sector
  selectedPhase : Phase

  familyDependsOnParameters : Family → ParameterSpace → Prop
  cycleLiesInParameterSpace : Cycle → ParameterSpace → Prop
  cycleIsClosed : Cycle → Prop
  cycleIsSlowEnough : Family → Cycle → Prop
  selectedSectorTransportableAlong :
    Family → Sector → Cycle → Prop
  cycleReturnsFamilyToEquivalentForm :
    Family → Cycle → Prop

  additionalPhaseObtained :
    Family → Sector → Cycle → Phase → Prop
  additionalPhaseDistinctFromDynamicalPhase :
    Family → Sector → Cycle → Phase → Prop
  phaseIndependentOfTraversalDuration :
    Phase → Cycle → Prop

namespace AdiabaticCyclePhaseContext

variable
  {Family : Type uFamily}
  {ParameterSpace : Type uParameterSpace}
  {Cycle : Type uCycle}
  {Sector : Type uSector}
  {Phase : Type uPhase}
  (context :
    AdiabaticCyclePhaseContext
      Family ParameterSpace Cycle Sector Phase)

def modelAt
    (family : Family) (parameterSpace : ParameterSpace)
    (cycle : Cycle) (sector : Sector) (phase : Phase) :
    AdiabaticCyclePhaseModel
      Family ParameterSpace Cycle Sector Phase where
  family := family
  parameterSpace := parameterSpace
  cycle := cycle
  sector := sector
  phase := phase
  familyDependsOnParameters := context.familyDependsOnParameters
  cycleLiesInParameterSpace := context.cycleLiesInParameterSpace
  cycleIsClosed := context.cycleIsClosed
  cycleIsSlowEnough := context.cycleIsSlowEnough
  selectedSectorTransportableAlong :=
    context.selectedSectorTransportableAlong
  cycleReturnsFamilyToEquivalentForm :=
    context.cycleReturnsFamilyToEquivalentForm
  additionalPhaseObtained := context.additionalPhaseObtained
  additionalPhaseDistinctFromDynamicalPhase :=
    context.additionalPhaseDistinctFromDynamicalPhase
  phaseIndependentOfTraversalDuration :=
    context.phaseIndependentOfTraversalDuration

/-- The unique cycle-phase calculation selected by this physical context. -/
def selectedModel :
    AdiabaticCyclePhaseModel
      Family ParameterSpace Cycle Sector Phase :=
  context.modelAt
    context.selectedFamily context.selectedParameterSpace
      context.selectedCycle context.selectedSector context.selectedPhase

def SelectedAdiabaticCyclePhaseSemanticsAt
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) : Prop :=
  model = context.selectedModel

/--
The exact selected parameter family, closed slow cycle, and transportable
sector before any additional phase is calculated.
-/
def SelectedAdiabaticCyclePhaseSetupAt
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) : Prop :=
  context.SelectedAdiabaticCyclePhaseSemanticsAt model ∧
    model.SelectedSetupAt

def RouteApplicableAt
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) : Prop :=
  context.SelectedAdiabaticCyclePhaseSemanticsAt model ∧
    model.TechnicalRouteApplicableAt

/-- The selected model and all inhabited setup and phase outputs. -/
def EstablishedAdiabaticCyclePhaseAt
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) : Prop :=
  context.SelectedAdiabaticCyclePhaseSemanticsAt model ∧
    model.NonvacuousAdiabaticCyclePhaseAt

/-!
This structural projection is deliberately weaker than geometric holonomy.
It records only that the exact selected slow closed-cycle route necessitates
the additional nondynamical, duration-independent phase.
-/
def toStructuralExplanationContext
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) :
    StructuralExplanationContext
      (AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase)
      (AdiabaticClosedCycleConstraint
        Family ParameterSpace Cycle Sector Phase)
      (NondynamicalCyclePhasePhenomenon Family Cycle Sector Phase)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedAdiabaticClosedCycleConstraint ∧
        regime = () ∧
          context.RouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedNondynamicalCyclePhasePhenomenon ∧
        regime = () ∧
          candidate.additionalPhaseObtained
              phenomenon.family phenomenon.sector phenomenon.cycle
                phenomenon.phase ∧
            candidate.additionalPhaseDistinctFromDynamicalPhase
                phenomenon.family phenomenon.sector phenomenon.cycle
                  phenomenon.phase ∧
              candidate.phaseIndependentOfTraversalDuration
                phenomenon.phase phenomenon.cycle

/--
Source-sensitive structural semantics. The exact ordinary slow-cycle route
must be applicable, and one selected paper-local derivation must independently
obtain. The explained nondynamical phase remains the same shared phenomenon.
-/
def toSourceStructuralExplanationContext
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase)
      (AdiabaticCyclePhaseSourceConstraint
        Family ParameterSpace Cycle Sector Phase Derivation)
      (NondynamicalCyclePhasePhenomenon Family Cycle Sector Phase)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedAdiabaticCyclePhaseSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedAdiabaticClosedCycleConstraint regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- The selected slow-cycle route structurally explains its phase output. -/
def DirectStructuralAdiabaticCyclePhaseExplanationAt
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedNondynamicalCyclePhasePhenomenon ()

/-- Structural explanation retaining one realized paper-local derivation. -/
def SourceStructuralAdiabaticCyclePhaseExplanationAt
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedNondynamicalCyclePhasePhenomenon ()

theorem established_cycle_phase_iff_selected_nonvacuous
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) :
    context.EstablishedAdiabaticCyclePhaseAt model ↔
      context.SelectedAdiabaticCyclePhaseSemanticsAt model ∧
        model.NonvacuousAdiabaticCyclePhaseAt :=
  Iff.rfl

def ClaimHoldsAt
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) :
    AdiabaticCyclePhaseClaim → Prop
  | .selectedAdiabaticCyclePhaseSemantics =>
      context.SelectedAdiabaticCyclePhaseSemanticsAt model
  | .selectedSetup => model.SelectedSetupAt
  | .phaseCalculation => model.PhaseCalculationAt
  | .routeApplicable => context.RouteApplicableAt model
  | .additionalCyclePhase =>
      model.additionalPhaseObtained
        model.family model.sector model.cycle model.phase
  | .distinctFromDynamicalPhase =>
      model.additionalPhaseDistinctFromDynamicalPhase
        model.family model.sector model.cycle model.phase
  | .traversalDurationIndependent =>
      model.phaseIndependentOfTraversalDuration model.phase model.cycle
  | .establishedCyclePhase =>
      context.EstablishedAdiabaticCyclePhaseAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AdiabaticCyclePhaseInterpretation
        Theory World Family ParameterSpace Cycle Sector Phase) :
    TheoryModelContext
      (AdiabaticCyclePhaseWorld
        World Family ParameterSpace Cycle Sector Phase)
      (AdiabaticCyclePhaseTheory
        Theory Family ParameterSpace Cycle Sector Phase)
      (AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase)
      AdiabaticCyclePhaseClaim
      Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedAdiabaticCyclePhaseSetupAt model ∧
        interpretation.theoryUsesCyclePhaseModel theory.theory model
  represents model world _ :=
    world.model = model ∧
      context.SelectedAdiabaticCyclePhaseSetupAt model ∧
        interpretation.cyclePhaseModelRepresentsWorld model world.world
  modelEntails model claim _ :=
    context.SelectedAdiabaticCyclePhaseSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesCyclePhaseModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.cyclePhaseModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def theoryModelAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) :
    AdiabaticCyclePhaseTheory
      Theory Family ParameterSpace Cycle Sector Phase :=
  ⟨theory, model⟩

def physicalWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) :
    AdiabaticCyclePhaseWorld
      World Family ParameterSpace Cycle Sector Phase :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AdiabaticCyclePhaseInterpretation
        Theory World Family ParameterSpace Cycle Sector Phase)
    (theory : Theory)
    (world : World)
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) : Prop :=
  ((context.toTheoryModelContext interpretation)
    |>.ModelConclusionsTransferToTheory
      model (theoryModelAt theory model) ()) ∧
    ((context.toTheoryModelContext interpretation)
      |>.ModelConclusionsAreWorldSound
        model (physicalWorldAt world model) ())

def TheoryModelGroundedAdiabaticCyclePhaseAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AdiabaticCyclePhaseInterpretation
        Theory World Family ParameterSpace Cycle Sector Phase)
    (theory : Theory)
    (world : World)
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase) : Prop :=
  context.EstablishedAdiabaticCyclePhaseAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculation_make_route_applicable
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (selected : context.SelectedAdiabaticCyclePhaseSemanticsAt model)
    (setup : model.SelectedSetupAt)
    (calculation : model.PhaseCalculationAt) :
    context.RouteApplicableAt model :=
  ⟨selected, setup, calculation⟩

theorem applicable_route_establishes_adiabatic_cycle_phase
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (applicable : context.RouteApplicableAt model) :
    context.EstablishedAdiabaticCyclePhaseAt model := by
  have outputs := applicable.2.2 applicable.2.1
  rcases applicable.2.1 with
    ⟨parameterDependence, cycleDomain, cycleClosure, adiabaticity,
      sectorTransport, cycleReturn⟩
  exact
    ⟨applicable.1, parameterDependence, cycleDomain, cycleClosure,
      adiabaticity, sectorTransport, cycleReturn, outputs⟩

/--
The complete slow closed-cycle route is a satisfied structural constraint
necessitating the selected phase phenomenon.
-/
theorem applicable_route_realizes_structural_adiabatic_cycle_phase
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (applicable : context.RouteApplicableAt model) :
    context.DirectStructuralAdiabaticCyclePhaseExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedAdiabaticClosedCycleConstraint
        model.selectedNondynamicalCyclePhasePhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    have outputs := candidateRoute.2.2 candidateRoute.2.1
    exact ⟨rfl, rfl, rfl, outputs⟩

/--
A realized paper derivation and the raw applicable slow-cycle route explain
the nondynamical phase without consuming an established or nonvacuous
endpoint or an ordinary structural explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_adiabatic_cycle_phase
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.RouteApplicableAt model) :
    context.SourceStructuralAdiabaticCyclePhaseExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedAdiabaticCyclePhaseSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedNondynamicalCyclePhasePhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateRoute⟩
    have outputs := candidateRoute.2.2 candidateRoute.2.1
    exact ⟨rfl, rfl, rfl, outputs⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_adiabatic_cycle_phase_explanation_exposes_derivation
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralAdiabaticCyclePhaseExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary selected
slow-cycle phase explanation.
-/
theorem
    source_structural_adiabatic_cycle_phase_explanation_entails_ordinary_explanation
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralAdiabaticCyclePhaseExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralAdiabaticCyclePhaseExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  exact
    context.applicable_route_realizes_structural_adiabatic_cycle_phase
      ordinarySatisfies.2.2.2

/--
A source-sensitive explanation entails the direct nonvacuous cycle-phase
result; provenance cannot replace the selected slow-cycle setup or any phase
output.
-/
theorem
    source_structural_adiabatic_cycle_phase_entails_nonvacuous_cycle_phase
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralAdiabaticCyclePhaseExplanationAt
        model sourceDerivation derivationObtains) :
    model.NonvacuousAdiabaticCyclePhaseAt := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_sameModel, _sourceConstraint, _sourceRegime, _sourceRealized,
      _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime, route⟩
  have outputs := route.2.2 route.2.1
  exact
    ⟨route.2.1.1, route.2.1.2.1, route.2.1.2.2.1,
      route.2.1.2.2.2.1, route.2.1.2.2.2.2.1,
      route.2.1.2.2.2.2.2, outputs⟩

theorem established_cycle_phase_exposes_complete_route
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (established : context.EstablishedAdiabaticCyclePhaseAt model) :
    context.RouteApplicableAt model := by
  rcases established with
    ⟨selected, parameterDependence, cycleDomain, cycleClosure,
      adiabaticity, sectorTransport, cycleReturn, additionalPhase,
      dynamicalDistinction, durationIndependence⟩
  have setup : model.SelectedSetupAt :=
    ⟨parameterDependence, cycleDomain, cycleClosure, adiabaticity,
      sectorTransport, cycleReturn⟩
  exact
    ⟨selected, setup,
      fun _setup =>
        ⟨additionalPhase, dynamicalDistinction, durationIndependence⟩⟩

/-- The output-led endpoint reconstructs the structural explanation. -/
theorem established_cycle_phase_realizes_structural_explanation
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (established : context.EstablishedAdiabaticCyclePhaseAt model) :
    context.DirectStructuralAdiabaticCyclePhaseExplanationAt model :=
  context.applicable_route_realizes_structural_adiabatic_cycle_phase
    (context.established_cycle_phase_exposes_complete_route established)

/--
An established shared result exposes one inhabited slow closed-cycle route
whose setup, additional phase, dynamical distinction, and traversal-duration
independence all hold directly at the selected model.
-/
theorem established_cycle_phase_exhibits_nonvacuous_adiabatic_cycle_phase
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (established : context.EstablishedAdiabaticCyclePhaseAt model) :
    model.NonvacuousAdiabaticCyclePhaseAt :=
  established.2

theorem setup_and_calculation_establish_adiabatic_cycle_phase
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (selected : context.SelectedAdiabaticCyclePhaseSemanticsAt model)
    (setup : model.SelectedSetupAt)
    (calculation : model.PhaseCalculationAt) :
    context.EstablishedAdiabaticCyclePhaseAt model :=
  context.applicable_route_establishes_adiabatic_cycle_phase
    (context.setup_and_calculation_make_route_applicable
      selected setup calculation)

theorem established_cycle_phase_exposes_selected_semantics
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (established : context.EstablishedAdiabaticCyclePhaseAt model) :
    context.SelectedAdiabaticCyclePhaseSemanticsAt model :=
  established.1

theorem established_cycle_phase_exposes_complete_setup
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (established : context.EstablishedAdiabaticCyclePhaseAt model) :
    model.SelectedSetupAt := by
  rcases established.2 with
    ⟨parameterDependence, cycleDomain, cycleClosure, adiabaticity,
      sectorTransport, cycleReturn, _additionalPhase,
      _dynamicalDistinction, _durationIndependence⟩
  exact
    ⟨parameterDependence, cycleDomain, cycleClosure, adiabaticity,
      sectorTransport, cycleReturn⟩

theorem established_cycle_phase_exposes_phase_calculation
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (established : context.EstablishedAdiabaticCyclePhaseAt model) :
    model.PhaseCalculationAt := by
  rcases established.2 with
    ⟨_parameterDependence, _cycleDomain, _cycleClosure, _adiabaticity,
      _sectorTransport, _cycleReturn, additionalPhase,
      dynamicalDistinction, durationIndependence⟩
  exact fun _setup =>
    ⟨additionalPhase, dynamicalDistinction, durationIndependence⟩

theorem established_cycle_phase_exposes_additional_phase
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (established : context.EstablishedAdiabaticCyclePhaseAt model) :
    model.additionalPhaseObtained
      model.family model.sector model.cycle model.phase := by
  rcases established.2 with
    ⟨_parameterDependence, _cycleDomain, _cycleClosure, _adiabaticity,
      _sectorTransport, _cycleReturn, additionalPhase,
      _dynamicalDistinction, _durationIndependence⟩
  exact additionalPhase

theorem established_cycle_phase_exposes_dynamical_distinction
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (established : context.EstablishedAdiabaticCyclePhaseAt model) :
    model.additionalPhaseDistinctFromDynamicalPhase
      model.family model.sector model.cycle model.phase := by
  rcases established.2 with
    ⟨_parameterDependence, _cycleDomain, _cycleClosure, _adiabaticity,
      _sectorTransport, _cycleReturn, _additionalPhase,
      dynamicalDistinction, _durationIndependence⟩
  exact dynamicalDistinction

theorem established_cycle_phase_exposes_duration_independence
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (established : context.EstablishedAdiabaticCyclePhaseAt model) :
    model.phaseIndependentOfTraversalDuration model.phase model.cycle := by
  rcases established.2 with
    ⟨_parameterDependence, _cycleDomain, _cycleClosure, _adiabaticity,
      _sectorTransport, _cycleReturn, _additionalPhase,
      _dynamicalDistinction, durationIndependence⟩
  exact durationIndependence

theorem established_cycle_phase_realizes_every_shared_claim
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (established : context.EstablishedAdiabaticCyclePhaseAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  have route := context.established_cycle_phase_exposes_complete_route established
  intro claim
  cases claim with
  | selectedAdiabaticCyclePhaseSemantics => exact established.1
  | selectedSetup => exact route.2.1
  | phaseCalculation => exact route.2.2
  | routeApplicable => exact route
  | additionalCyclePhase =>
      exact context.established_cycle_phase_exposes_additional_phase established
  | distinctFromDynamicalPhase =>
      exact
        context.established_cycle_phase_exposes_dynamical_distinction
          established
  | traversalDurationIndependent =>
      exact
        context.established_cycle_phase_exposes_duration_independence
          established
  | establishedCyclePhase => exact established

/--
The exact selected slow closed-cycle setup can be connected to a containing
theory and represented physical system before any phase output is supplied.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AdiabaticCyclePhaseInterpretation
        Theory World Family ParameterSpace Cycle Sector Phase)
    (theory : Theory)
    (world : World)
    (model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase)
    (selectedSetup : context.SelectedAdiabaticCyclePhaseSetupAt model)
    (theoryUses :
      interpretation.theoryUsesCyclePhaseModel theory model)
    (represents :
      interpretation.cyclePhaseModelRepresentsWorld model world)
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
        model (theoryModelAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (physicalWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_cycle_phase_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AdiabaticCyclePhaseInterpretation
        Theory World Family ParameterSpace Cycle Sector Phase}
    {theory : Theory}
    {world : World}
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedAdiabaticCyclePhaseSetupAt model :=
  grounding.1.1.2.1

theorem established_cycle_phase_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AdiabaticCyclePhaseInterpretation
        Theory World Family ParameterSpace Cycle Sector Phase)
    {theory : Theory}
    {world : World}
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (established : context.EstablishedAdiabaticCyclePhaseAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedAdiabaticCyclePhaseAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_cycle_phase_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AdiabaticCyclePhaseInterpretation
        Theory World Family ParameterSpace Cycle Sector Phase}
    {theory : Theory}
    {world : World}
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (grounded :
      context.TheoryModelGroundedAdiabaticCyclePhaseAt
        interpretation theory world model) :
    context.RouteApplicableAt model :=
  context.established_cycle_phase_exposes_complete_route grounded.1

theorem grounded_cycle_phase_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AdiabaticCyclePhaseInterpretation
        Theory World Family ParameterSpace Cycle Sector Phase}
    {theory : Theory}
    {world : World}
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (grounded :
      context.TheoryModelGroundedAdiabaticCyclePhaseAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_cycle_phase_transfers_claim_to_theory
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AdiabaticCyclePhaseInterpretation
        Theory World Family ParameterSpace Cycle Sector Phase}
    {theory : Theory}
    {world : World}
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (grounded :
      context.TheoryModelGroundedAdiabaticCyclePhaseAt
        interpretation theory world model)
    (claim : AdiabaticCyclePhaseClaim)
    (holds : context.ClaimHoldsAt model claim) :
    interpretation.theoryClaim
      theory model claim := by
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1, holds⟩
  have transferred :=
      model_conclusion_transfers_to_theory_through_soundness_bridge
      (context.toTheoryModelContext interpretation)
      model
      (theoryModelAt theory model)
      claim () modelConclusion grounded.2.1
  exact transferred.2

theorem grounded_cycle_phase_transfers_claim_to_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AdiabaticCyclePhaseInterpretation
        Theory World Family ParameterSpace Cycle Sector Phase}
    {theory : Theory}
    {world : World}
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (grounded :
      context.TheoryModelGroundedAdiabaticCyclePhaseAt
        interpretation theory world model)
    (claim : AdiabaticCyclePhaseClaim)
    (holds : context.ClaimHoldsAt model claim) :
    interpretation.physicalClaim
      world model claim := by
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1, holds⟩
  have transferred :=
      model_conclusion_transfers_to_world_through_representation_bridge
      (context.toTheoryModelContext interpretation)
      model
      (physicalWorldAt world model)
      claim () modelConclusion grounded.2.2
  exact transferred.2

theorem grounded_cycle_phase_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AdiabaticCyclePhaseInterpretation
        Theory World Family ParameterSpace Cycle Sector Phase}
    {theory : Theory}
    {world : World}
    {model :
      AdiabaticCyclePhaseModel
        Family ParameterSpace Cycle Sector Phase}
    (grounded :
      context.TheoryModelGroundedAdiabaticCyclePhaseAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (theoryModelAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (physicalWorldAt world model) claim ()) := by
  intro claim
  have holds : context.ClaimHoldsAt model claim :=
    context.established_cycle_phase_realizes_every_shared_claim
      grounded.1 claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1, holds⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (theoryModelAt theory model) claim ()
          modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (physicalWorldAt world model) claim ()
          modelConclusion grounded.2.2⟩

namespace Countermodels

def setupWithoutCalculatedPhase :
    AdiabaticCyclePhaseContext Unit Unit Unit Unit Unit where
  selectedFamily := ()
  selectedParameterSpace := ()
  selectedCycle := ()
  selectedSector := ()
  selectedPhase := ()
  familyDependsOnParameters := fun _ _ => True
  cycleLiesInParameterSpace := fun _ _ => True
  cycleIsClosed := fun _ => True
  cycleIsSlowEnough := fun _ _ => True
  selectedSectorTransportableAlong := fun _ _ _ => True
  cycleReturnsFamilyToEquivalentForm := fun _ _ => True
  additionalPhaseObtained := fun _ _ _ _ => False
  additionalPhaseDistinctFromDynamicalPhase := fun _ _ _ _ => True
  phaseIndependentOfTraversalDuration := fun _ _ => True

def setupWithoutCalculatedPhaseModel :
    AdiabaticCyclePhaseModel Unit Unit Unit Unit Unit :=
  setupWithoutCalculatedPhase.selectedModel

theorem setup_holds_without_calculated_phase :
    setupWithoutCalculatedPhaseModel.SelectedSetupAt :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem setup_does_not_establish_an_adiabatic_cycle_phase :
    setupWithoutCalculatedPhaseModel.SelectedSetupAt ∧
      ¬setupWithoutCalculatedPhase.EstablishedAdiabaticCyclePhaseAt
        setupWithoutCalculatedPhaseModel := by
  refine ⟨setup_holds_without_calculated_phase, ?_⟩
  intro established
  exact
    setupWithoutCalculatedPhase
      |>.established_cycle_phase_exposes_additional_phase established

def calculatedPhaseWithoutDurationIndependence :
    AdiabaticCyclePhaseContext Unit Unit Unit Unit Unit where
  selectedFamily := ()
  selectedParameterSpace := ()
  selectedCycle := ()
  selectedSector := ()
  selectedPhase := ()
  familyDependsOnParameters := fun _ _ => True
  cycleLiesInParameterSpace := fun _ _ => True
  cycleIsClosed := fun _ => True
  cycleIsSlowEnough := fun _ _ => True
  selectedSectorTransportableAlong := fun _ _ _ => True
  cycleReturnsFamilyToEquivalentForm := fun _ _ => True
  additionalPhaseObtained := fun _ _ _ _ => (1 : Nat) ≠ 0
  additionalPhaseDistinctFromDynamicalPhase := fun _ _ _ _ => True
  phaseIndependentOfTraversalDuration := fun _ _ => False

def calculatedPhaseWithoutDurationIndependenceModel :
    AdiabaticCyclePhaseModel Unit Unit Unit Unit Unit :=
  calculatedPhaseWithoutDurationIndependence.selectedModel

theorem an_extra_phase_alone_does_not_establish_the_shared_result :
    calculatedPhaseWithoutDurationIndependence.additionalPhaseObtained
        () () () () ∧
      ¬(calculatedPhaseWithoutDurationIndependence
        |>.EstablishedAdiabaticCyclePhaseAt
          calculatedPhaseWithoutDurationIndependenceModel) := by
  refine ⟨?_, ?_⟩
  · change (1 : Nat) ≠ 0
    decide
  intro established
  exact
    calculatedPhaseWithoutDurationIndependence
      |>.established_cycle_phase_exposes_duration_independence established

def completedCyclePhase :
    AdiabaticCyclePhaseContext Unit Unit Unit Unit Unit where
  selectedFamily := ()
  selectedParameterSpace := ()
  selectedCycle := ()
  selectedSector := ()
  selectedPhase := ()
  familyDependsOnParameters := fun _ _ => True
  cycleLiesInParameterSpace := fun _ _ => True
  cycleIsClosed := fun _ => True
  cycleIsSlowEnough := fun _ _ => True
  selectedSectorTransportableAlong := fun _ _ _ => True
  cycleReturnsFamilyToEquivalentForm := fun _ _ => True
  additionalPhaseObtained := fun _ _ _ _ => True
  additionalPhaseDistinctFromDynamicalPhase := fun _ _ _ _ => True
  phaseIndependentOfTraversalDuration := fun _ _ => True

def completedCyclePhaseModel :
    AdiabaticCyclePhaseModel Unit Unit Unit Unit Unit :=
  completedCyclePhase.selectedModel

theorem completed_cycle_phase_is_established :
    completedCyclePhase.EstablishedAdiabaticCyclePhaseAt
      completedCyclePhaseModel := by
  apply completedCyclePhase.applicable_route_establishes_adiabatic_cycle_phase
  exact
    ⟨rfl,
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩,
      fun _ => ⟨trivial, trivial, trivial⟩⟩

theorem completed_cycle_phase_realizes_structural_explanation :
    completedCyclePhase.DirectStructuralAdiabaticCyclePhaseExplanationAt
      completedCyclePhaseModel :=
  completedCyclePhase.established_cycle_phase_realizes_structural_explanation
    completed_cycle_phase_is_established

/--
Complete slow-cycle phase semantics, the ordinary structural explanation,
and the phase phenomenon do not reconstruct which paper-local derivation
produced the route.
-/
theorem
    complete_cycle_phase_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedCyclePhase.EstablishedAdiabaticCyclePhaseAt
        completedCyclePhaseModel ∧
      completedCyclePhase.RouteApplicableAt completedCyclePhaseModel ∧
        completedCyclePhase.DirectStructuralAdiabaticCyclePhaseExplanationAt
            completedCyclePhaseModel ∧
          ((completedCyclePhase
            |>.toSourceStructuralExplanationContext
              completedCyclePhaseModel () (fun _ : Unit => False))
            |>.phenomenonObtains completedCyclePhaseModel
              (completedCyclePhaseModel
                |>.selectedNondynamicalCyclePhasePhenomenon) ()) ∧
            ¬(completedCyclePhase
              |>.SourceStructuralAdiabaticCyclePhaseExplanationAt
                completedCyclePhaseModel ()
                  (fun _ : Unit => False)) := by
  have established := completed_cycle_phase_is_established
  have route :=
    completedCyclePhase
      |>.established_cycle_phase_exposes_complete_route established
  have ordinary :=
    completedCyclePhase
      |>.applicable_route_realizes_structural_adiabatic_cycle_phase route
  have phenomenon :=
    structural_explanation_entails_explained_phenomenon
      (completedCyclePhase.toStructuralExplanationContext
        completedCyclePhaseModel)
      completedCyclePhaseModel
      (completedCyclePhaseModel
        |>.selectedNondynamicalCyclePhasePhenomenon) () ordinary
  refine ⟨established, route, ordinary, phenomenon, ?_⟩
  intro sourceExplanation
  rcases sourceExplanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

def rejectedTheoryInterpretation :
    AdiabaticCyclePhaseInterpretation
      Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesCyclePhaseModel := fun _ _ => False
  cyclePhaseModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

/--
Completing the technical adiabatic calculation does not identify a containing
theory or represented physical system.
-/
theorem completed_cycle_phase_does_not_supply_theory_model_grounding :
    completedCyclePhase.EstablishedAdiabaticCyclePhaseAt
        completedCyclePhaseModel ∧
      ¬completedCyclePhase.TheoryModelGroundingAt
        rejectedTheoryInterpretation () () completedCyclePhaseModel := by
  refine ⟨completed_cycle_phase_is_established, ?_⟩
  intro grounding
  exact grounding.1.1.2.2

def declaredClaimsInterpretation :
    AdiabaticCyclePhaseInterpretation
      Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesCyclePhaseModel := fun _ _ => True
  cyclePhaseModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredClaimsGroundingWithoutCyclePhaseRoute :
    setupWithoutCalculatedPhase.TheoryModelGroundingAt
      declaredClaimsInterpretation () ()
        setupWithoutCalculatedPhaseModel := by
  apply
    setupWithoutCalculatedPhase.theory_model_inputs_establish_grounding
      declaredClaimsInterpretation () () setupWithoutCalculatedPhaseModel
  · exact ⟨rfl, setup_holds_without_calculated_phase⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_cycle_phase_route :
    setupWithoutCalculatedPhase.TheoryModelGroundingAt
        declaredClaimsInterpretation () ()
          setupWithoutCalculatedPhaseModel ∧
      ¬setupWithoutCalculatedPhase.RouteApplicableAt
        setupWithoutCalculatedPhaseModel :=
  ⟨declaredClaimsGroundingWithoutCyclePhaseRoute,
    fun route =>
      (route.2.2 setup_holds_without_calculated_phase).1⟩

theorem selected_cycle_phase_setup_can_ground_without_phase_outputs :
    setupWithoutCalculatedPhase.TheoryModelGroundingAt
        declaredClaimsInterpretation () ()
          setupWithoutCalculatedPhaseModel ∧
      ¬setupWithoutCalculatedPhase.EstablishedAdiabaticCyclePhaseAt
        setupWithoutCalculatedPhaseModel := by
  refine ⟨declaredClaimsGroundingWithoutCyclePhaseRoute, ?_⟩
  intro established
  exact
    setupWithoutCalculatedPhase
      |>.established_cycle_phase_exposes_additional_phase established

/--
Declaring the final phase claim at theory and world level does not reconstruct
the missing paper-local phase calculation.
-/
theorem theory_and_world_phase_claims_do_not_reconstruct_technical_route :
    declaredClaimsInterpretation.theoryClaim
        () setupWithoutCalculatedPhaseModel
          .establishedCyclePhase ∧
      declaredClaimsInterpretation.physicalClaim
        () setupWithoutCalculatedPhaseModel
          .establishedCyclePhase ∧
      ¬setupWithoutCalculatedPhase.EstablishedAdiabaticCyclePhaseAt
        setupWithoutCalculatedPhaseModel := by
  refine ⟨trivial, trivial, ?_⟩
  intro established
  exact
    setupWithoutCalculatedPhase
      |>.established_cycle_phase_exposes_additional_phase established

def vacuousCalculationWithoutSetup :
    AdiabaticCyclePhaseContext Unit Unit Unit Unit Unit where
  selectedFamily := ()
  selectedParameterSpace := ()
  selectedCycle := ()
  selectedSector := ()
  selectedPhase := ()
  familyDependsOnParameters := fun _ _ => False
  cycleLiesInParameterSpace := fun _ _ => True
  cycleIsClosed := fun _ => True
  cycleIsSlowEnough := fun _ _ => True
  selectedSectorTransportableAlong := fun _ _ _ => True
  cycleReturnsFamilyToEquivalentForm := fun _ _ => True
  additionalPhaseObtained := fun _ _ _ _ => True
  additionalPhaseDistinctFromDynamicalPhase := fun _ _ _ _ => True
  phaseIndependentOfTraversalDuration := fun _ _ => True

def vacuousCalculationWithoutSetupModel :
    AdiabaticCyclePhaseModel Unit Unit Unit Unit Unit :=
  vacuousCalculationWithoutSetup.selectedModel

theorem exact_selection_without_cycle_phase_setup_cannot_ground :
    vacuousCalculationWithoutSetup.SelectedAdiabaticCyclePhaseSemanticsAt
        vacuousCalculationWithoutSetupModel ∧
      ¬vacuousCalculationWithoutSetup.SelectedAdiabaticCyclePhaseSetupAt
          vacuousCalculationWithoutSetupModel ∧
        ¬vacuousCalculationWithoutSetup.TheoryModelGroundingAt
          declaredClaimsInterpretation () ()
            vacuousCalculationWithoutSetupModel := by
  refine ⟨rfl, ?_, ?_⟩
  · intro selectedSetup
    exact selectedSetup.2.1
  · intro grounding
    exact
      (vacuousCalculationWithoutSetup
        |>.theory_model_grounding_exposes_selected_cycle_phase_setup
          grounding).2.1

theorem implication_valued_calculation_without_setup_is_not_directly_nonvacuous :
    vacuousCalculationWithoutSetupModel.PhaseCalculationAt ∧
      ¬(vacuousCalculationWithoutSetupModel
        |>.NonvacuousAdiabaticCyclePhaseAt) := by
  constructor
  · intro setup
    exact False.elim setup.1
  · intro nonvacuous
    exact nonvacuous.1

/--
All three terminal phase predicates may hold while the selected family is not
parameter dependent. The phase phenomenon then obtains, but the missing
slow-cycle setup prevents structural explanation.
-/
theorem phase_outputs_without_selected_cycle_setup_do_not_structurally_explain_phase :
    ((vacuousCalculationWithoutSetup.toStructuralExplanationContext
        vacuousCalculationWithoutSetupModel)
      |>.phenomenonObtains vacuousCalculationWithoutSetupModel
        (vacuousCalculationWithoutSetupModel
          |>.selectedNondynamicalCyclePhasePhenomenon)
        ()) ∧
      ¬(vacuousCalculationWithoutSetup
        |>.DirectStructuralAdiabaticCyclePhaseExplanationAt
          vacuousCalculationWithoutSetupModel) := by
  constructor
  · exact ⟨rfl, rfl, rfl, trivial, trivial, trivial⟩
  · intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    have route := satisfies.2.2.2
    exact route.2.1.1

end Countermodels

namespace ModelSensitivity

def retainedContext :
    AdiabaticCyclePhaseContext Bool Bool Bool Bool Bool where
  selectedFamily := false
  selectedParameterSpace := false
  selectedCycle := false
  selectedSector := false
  selectedPhase := false
  familyDependsOnParameters := fun family parameterSpace =>
    family = false ∧ parameterSpace = false
  cycleLiesInParameterSpace := fun cycle parameterSpace =>
    cycle = false ∧ parameterSpace = false
  cycleIsClosed := fun cycle => cycle = false
  cycleIsSlowEnough := fun family cycle =>
    family = false ∧ cycle = false
  selectedSectorTransportableAlong := fun family sector cycle =>
    family = false ∧ sector = false ∧ cycle = false
  cycleReturnsFamilyToEquivalentForm := fun family cycle =>
    family = false ∧ cycle = false
  additionalPhaseObtained := fun family sector cycle phase =>
    family = false ∧ sector = false ∧ cycle = false ∧ phase = false
  additionalPhaseDistinctFromDynamicalPhase :=
    fun family sector cycle phase =>
      family = false ∧ sector = false ∧ cycle = false ∧ phase = false
  phaseIndependentOfTraversalDuration := fun phase cycle =>
    phase = false ∧ cycle = false

def retainedModel :
    AdiabaticCyclePhaseModel Bool Bool Bool Bool Bool :=
  retainedContext.selectedModel

def changedFamily := { retainedModel with family := true }
def changedParameterSpace := { retainedModel with parameterSpace := true }
def changedCycle := { retainedModel with cycle := true }
def changedSector := { retainedModel with sector := true }
def changedPhase := { retainedModel with phase := true }

def changedParameterDependence :=
  { retainedModel with familyDependsOnParameters := fun _ _ => False }

def changedCycleDomain :=
  { retainedModel with cycleLiesInParameterSpace := fun _ _ => False }

def changedCycleClosure :=
  { retainedModel with cycleIsClosed := fun _ => False }

def changedAdiabaticity :=
  { retainedModel with cycleIsSlowEnough := fun _ _ => False }

def changedSectorTransport :=
  { retainedModel with selectedSectorTransportableAlong :=
      fun _ _ _ => False }

def changedCycleReturn :=
  { retainedModel with cycleReturnsFamilyToEquivalentForm :=
      fun _ _ => False }

def changedAdditionalPhase :=
  { retainedModel with additionalPhaseObtained := fun _ _ _ _ => False }

def changedDynamicalDistinction :=
  { retainedModel with additionalPhaseDistinctFromDynamicalPhase :=
      fun _ _ _ _ => False }

def changedDurationIndependence :=
  { retainedModel with phaseIndependentOfTraversalDuration :=
      fun _ _ => False }

theorem retained_model_exhibits_nonvacuous_adiabatic_cycle_phase :
    retainedModel.NonvacuousAdiabaticCyclePhaseAt := by
  simp [AdiabaticCyclePhaseModel.NonvacuousAdiabaticCyclePhaseAt,
    retainedModel, retainedContext, selectedModel, modelAt]

theorem retained_model_realizes_output_led_adiabatic_cycle_phase :
    retainedContext.EstablishedAdiabaticCyclePhaseAt retainedModel :=
  ⟨rfl, retained_model_exhibits_nonvacuous_adiabatic_cycle_phase⟩

inductive SelectedAdiabaticCyclePhaseIndex where
  | family
  | parameterSpace
  | cycle
  | sector
  | phase
deriving DecidableEq, Repr

def mutateSelectedAdiabaticCyclePhaseIndex :
    SelectedAdiabaticCyclePhaseIndex →
      AdiabaticCyclePhaseModel Bool Bool Bool Bool Bool
  | .family => changedFamily
  | .parameterSpace => changedParameterSpace
  | .cycle => changedCycle
  | .sector => changedSector
  | .phase => changedPhase

inductive AdiabaticCyclePhaseRelationComponent where
  | parameterDependence
  | cycleDomain
  | cycleClosure
  | adiabaticity
  | sectorTransport
  | cycleReturn
  | additionalPhase
  | dynamicalDistinction
  | durationIndependence
deriving DecidableEq, Repr

def mutateAdiabaticCyclePhaseRelation :
    AdiabaticCyclePhaseRelationComponent →
      AdiabaticCyclePhaseModel Bool Bool Bool Bool Bool
  | .parameterDependence => changedParameterDependence
  | .cycleDomain => changedCycleDomain
  | .cycleClosure => changedCycleClosure
  | .adiabaticity => changedAdiabaticity
  | .sectorTransport => changedSectorTransport
  | .cycleReturn => changedCycleReturn
  | .additionalPhase => changedAdditionalPhase
  | .dynamicalDistinction => changedDynamicalDistinction
  | .durationIndependence => changedDurationIndependence

theorem all_five_selected_cycle_phase_indices_change_direct_semantics
    (index : SelectedAdiabaticCyclePhaseIndex) :
    retainedModel.NonvacuousAdiabaticCyclePhaseAt ∧
      ¬((mutateSelectedAdiabaticCyclePhaseIndex index)
        |>.NonvacuousAdiabaticCyclePhaseAt) := by
  refine ⟨retained_model_exhibits_nonvacuous_adiabatic_cycle_phase, ?_⟩
  cases index <;>
    simp [mutateSelectedAdiabaticCyclePhaseIndex, changedFamily,
      changedParameterSpace, changedCycle, changedSector, changedPhase,
      AdiabaticCyclePhaseModel.NonvacuousAdiabaticCyclePhaseAt,
      retainedModel, retainedContext, selectedModel, modelAt]

theorem all_nine_cycle_phase_relation_families_change_direct_semantics
    (component : AdiabaticCyclePhaseRelationComponent) :
    retainedModel.NonvacuousAdiabaticCyclePhaseAt ∧
      ¬((mutateAdiabaticCyclePhaseRelation component)
        |>.NonvacuousAdiabaticCyclePhaseAt) := by
  refine ⟨retained_model_exhibits_nonvacuous_adiabatic_cycle_phase, ?_⟩
  cases component <;>
    simp [mutateAdiabaticCyclePhaseRelation, changedParameterDependence,
      changedCycleDomain, changedCycleClosure, changedAdiabaticity,
      changedSectorTransport, changedCycleReturn, changedAdditionalPhase,
      changedDynamicalDistinction, changedDurationIndependence,
      AdiabaticCyclePhaseModel.NonvacuousAdiabaticCyclePhaseAt,
      retainedModel, retainedContext, selectedModel, modelAt]

theorem all_five_selected_cycle_phase_indices_are_observable :
    (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
      changedFamily) ∧
      (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
        changedParameterSpace) ∧
        (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
          changedCycle) ∧
          (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
            changedSector) ∧
            (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
              changedPhase) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro selected
  · exact Bool.noConfusion
      (congrArg AdiabaticCyclePhaseModel.family selected)
  · exact Bool.noConfusion
      (congrArg AdiabaticCyclePhaseModel.parameterSpace selected)
  · exact Bool.noConfusion
      (congrArg AdiabaticCyclePhaseModel.cycle selected)
  · exact Bool.noConfusion
      (congrArg AdiabaticCyclePhaseModel.sector selected)
  · exact Bool.noConfusion
      (congrArg AdiabaticCyclePhaseModel.phase selected)

theorem selected_indices_are_retained :
    (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
      changedFamily) ∧
      (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
        changedParameterSpace) ∧
        (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
          changedCycle) ∧
          (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
            changedSector) ∧
            (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
              changedPhase) :=
  all_five_selected_cycle_phase_indices_are_observable

theorem parameter_dependence_is_retained :
    ¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
      changedParameterDependence := by
  intro selected
  have functionEquality :=
    congrArg AdiabaticCyclePhaseModel.familyDependsOnParameters selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  exact
    Eq.mpr pointEquality
      (by simp [retainedContext, selectedModel, modelAt])

theorem cycle_domain_is_retained :
    ¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
      changedCycleDomain := by
  intro selected
  have functionEquality :=
    congrArg AdiabaticCyclePhaseModel.cycleLiesInParameterSpace selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  exact
    Eq.mpr pointEquality
      (by simp [retainedContext, selectedModel, modelAt])

theorem cycle_closure_is_retained :
    ¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
      changedCycleClosure := by
  intro selected
  have functionEquality :=
    congrArg AdiabaticCyclePhaseModel.cycleIsClosed selected
  have pointEquality := congrFun functionEquality false
  exact
    Eq.mpr pointEquality
      (by simp [retainedContext, selectedModel, modelAt])

theorem adiabaticity_is_retained :
    ¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
      changedAdiabaticity := by
  intro selected
  have functionEquality :=
    congrArg AdiabaticCyclePhaseModel.cycleIsSlowEnough selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  exact
    Eq.mpr pointEquality
      (by simp [retainedContext, selectedModel, modelAt])

theorem sector_transport_is_retained :
    ¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
      changedSectorTransport := by
  intro selected
  have functionEquality :=
    congrArg AdiabaticCyclePhaseModel.selectedSectorTransportableAlong
      selected
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality false) false) false
  exact
    Eq.mpr pointEquality
      (by simp [retainedContext, selectedModel, modelAt])

theorem cycle_return_is_retained :
    ¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
      changedCycleReturn := by
  intro selected
  have functionEquality :=
    congrArg AdiabaticCyclePhaseModel.cycleReturnsFamilyToEquivalentForm
      selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  exact
    Eq.mpr pointEquality
      (by simp [retainedContext, selectedModel, modelAt])

theorem additional_phase_is_retained :
    ¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
      changedAdditionalPhase := by
  intro selected
  have functionEquality :=
    congrArg AdiabaticCyclePhaseModel.additionalPhaseObtained selected
  have pointEquality :=
    congrFun (congrFun (congrFun (congrFun functionEquality false)
      false) false) false
  exact
    Eq.mpr pointEquality
      (by simp [retainedContext, selectedModel, modelAt])

theorem dynamical_distinction_is_retained :
    ¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
      changedDynamicalDistinction := by
  intro selected
  have functionEquality :=
    congrArg
      AdiabaticCyclePhaseModel.additionalPhaseDistinctFromDynamicalPhase
      selected
  have pointEquality :=
    congrFun (congrFun (congrFun (congrFun functionEquality false)
      false) false) false
  exact
    Eq.mpr pointEquality
      (by simp [retainedContext, selectedModel, modelAt])

theorem duration_independence_is_retained :
    ¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
      changedDurationIndependence := by
  intro selected
  have functionEquality :=
    congrArg AdiabaticCyclePhaseModel.phaseIndependentOfTraversalDuration
      selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  exact
    Eq.mpr pointEquality
      (by simp [retainedContext, selectedModel, modelAt])

theorem all_nine_cycle_phase_relation_families_are_observable :
    (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
      changedParameterDependence) ∧
      (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
        changedCycleDomain) ∧
        (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
          changedCycleClosure) ∧
          (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
            changedAdiabaticity) ∧
            (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
              changedSectorTransport) ∧
              (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
                changedCycleReturn) ∧
                (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
                  changedAdditionalPhase) ∧
                  (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
                    changedDynamicalDistinction) ∧
                    (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
                      changedDurationIndependence) :=
  ⟨parameter_dependence_is_retained,
    cycle_domain_is_retained,
    cycle_closure_is_retained,
    adiabaticity_is_retained,
    sector_transport_is_retained,
    cycle_return_is_retained,
    additional_phase_is_retained,
    dynamical_distinction_is_retained,
    duration_independence_is_retained⟩

theorem all_fourteen_model_components_are_observable :
    (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
      changedFamily) ∧
      (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
        changedParameterSpace) ∧
        (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
          changedCycle) ∧
          (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
            changedSector) ∧
            (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
              changedPhase) ∧
              (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
                changedParameterDependence) ∧
                (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
                  changedCycleDomain) ∧
                  (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
                    changedCycleClosure) ∧
                    (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
                      changedAdiabaticity) ∧
                      (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
                        changedSectorTransport) ∧
                        (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
                          changedCycleReturn) ∧
                          (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
                            changedAdditionalPhase) ∧
                            (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
                              changedDynamicalDistinction) ∧
                              (¬retainedContext.SelectedAdiabaticCyclePhaseSemanticsAt
                                changedDurationIndependence) := by
  exact
    ⟨selected_indices_are_retained.1,
      selected_indices_are_retained.2.1,
      selected_indices_are_retained.2.2.1,
      selected_indices_are_retained.2.2.2.1,
      selected_indices_are_retained.2.2.2.2,
      parameter_dependence_is_retained,
      cycle_domain_is_retained,
      cycle_closure_is_retained,
      adiabaticity_is_retained,
      sector_transport_is_retained,
      cycle_return_is_retained,
      additional_phase_is_retained,
      dynamical_distinction_is_retained,
      duration_independence_is_retained⟩

end ModelSensitivity

namespace Countermodels

inductive PhysicalAdiabaticFamilyRole where
  | berryNondegenerateHamiltonianFamily
  | arovasLaughlinQuasiholeHamiltonian
  | gaplessControlFamily
deriving DecidableEq, Repr

structure PhysicalAdiabaticFamily where
  role : PhysicalAdiabaticFamilyRole
  parameterDimension : Nat
  fillingNumerator : Nat
  fillingDenominator : Nat
  spectralGapPresent : Bool
deriving DecidableEq, Repr

inductive PhysicalAdiabaticParameterSpaceRole where
  | berryThreeDimensionalHamiltonianParameters
  | arovasTwoDimensionalQuasiholePosition
  | mismatchedParameterControl
deriving DecidableEq, Repr

structure PhysicalAdiabaticParameterSpace where
  role : PhysicalAdiabaticParameterSpaceRole
  dimension : Nat
deriving DecidableEq, Repr

inductive PhysicalAdiabaticCycleRole where
  | berryHamiltonianParameterCircuit
  | arovasSingleQuasiholeFluxCircuit
  | openPathControl
  | twoQuasiholeEncirclingControl
deriving DecidableEq, Repr

structure PhysicalAdiabaticCycle where
  role : PhysicalAdiabaticCycleRole
  parameterDimension : Nat
  windingNumber : Int
  traversalDuration : Nat
  closed : Bool
  degeneracyCrossed : Bool
  solidAnglePiNumerator : Int
  enclosedFluxQuanta : Nat
  enclosedAdditionalQuasiholes : Nat
  loopRadiusInMagneticLengths : Nat
deriving DecidableEq, Repr

inductive PhysicalAdiabaticSectorRole where
  | berryInstantaneousDiscreteEigenstate
  | arovasLocalizedLaughlinQuasiholeState
  | degenerateControlSector
deriving DecidableEq, Repr

structure PhysicalAdiabaticSector where
  role : PhysicalAdiabaticSectorRole
  normalized : Bool
  nondegenerateAlongCycle : Bool
  variationalApproximation : Bool
deriving DecidableEq, Repr

inductive PhysicalAdiabaticPhaseRole where
  | berryHalfSolidAngleGeometricPhase
  | arovasBackgroundFluxQuasiholePhase
  | dynamicalOnlyControlPhase
deriving DecidableEq, Repr

structure PhysicalAdiabaticPhase where
  role : PhysicalAdiabaticPhaseRole
  piNumerator : Int
  piDenominator : Nat
  dynamicalPiNumerator : Int
deriving DecidableEq, Repr

inductive PhysicalAdiabaticSource where
  | berry1984NondegenerateGeometricPhase
  | arovasSchriefferWilczek1984LaughlinQuasiholeTransport
deriving DecidableEq, Repr

inductive PhysicalAdiabaticSourceBridge where
  | berryDiscreteInstantaneousEigenstate
  | berryClosedThreeDimensionalHamiltonianCircuit
  | berryDegeneracyExcludedOnTransportCircuit
  | berryDynamicalAndGeometricFactorsSeparated
  | berryHalfSolidAngleForSpinHalf
  | berryOrientationReversesGeometricPhase
  | berryInterferenceReadoutOnlyProposed
  | arovasIncompressibleOneThirdLaughlinFluid
  | arovasNormalizedLocalizedQuasiholeState
  | arovasLargeLoopSuppressesDensityCorrection
  | arovasSingleHoleBackgroundFluxPhase
  | arovasFractionalChargeNeedsElectromagneticMatching
  | arovasSecondHoleInsideOutsidePhaseDifference
  | arovasFullEncirclingPhaseTwiceExchangePhase
  | arovasThirdHoleMakesExchangePathDependent
  | arovasVariationalStateIsNotExactMicroscopicEigenstate
  | arovasInsensitivityToVariationalMismatchIsAssumed
deriving DecidableEq, Repr

inductive PhysicalAdiabaticInterpretiveClaim where
  | berrySelectedGeometricPhaseEstablished
  | arovasSelectedSingleQuasiholePhaseEstablished
  | arovasSelectedTwoQuasiholeFractionalExchangeEstablished
  | berryProposedInterferenceExperimentAlreadyConfirmed
  | arovasVariationalMismatchHarmlessForArbitraryCorrections
  | arovasSelectedVariationalStateExactForSomeModelHamiltonian
deriving DecidableEq, Repr

def physicalBerryHamiltonianFamily : PhysicalAdiabaticFamily where
  role := .berryNondegenerateHamiltonianFamily
  parameterDimension := 3
  fillingNumerator := 0
  fillingDenominator := 1
  spectralGapPresent := true

def physicalArovasLaughlinQuasiholeFamily : PhysicalAdiabaticFamily where
  role := .arovasLaughlinQuasiholeHamiltonian
  parameterDimension := 2
  fillingNumerator := 1
  fillingDenominator := 3
  spectralGapPresent := true

def physicalBerryHamiltonianParameterSpace : PhysicalAdiabaticParameterSpace where
  role := .berryThreeDimensionalHamiltonianParameters
  dimension := 3

def physicalArovasQuasiholePositionSpace : PhysicalAdiabaticParameterSpace where
  role := .arovasTwoDimensionalQuasiholePosition
  dimension := 2

def physicalBerryClosedHamiltonianCircuit : PhysicalAdiabaticCycle where
  role := .berryHamiltonianParameterCircuit
  parameterDimension := 3
  windingNumber := 1
  traversalDuration := 20
  closed := true
  degeneracyCrossed := false
  solidAnglePiNumerator := 2
  enclosedFluxQuanta := 0
  enclosedAdditionalQuasiholes := 0
  loopRadiusInMagneticLengths := 0

def physicalArovasSingleQuasiholeLoop : PhysicalAdiabaticCycle where
  role := .arovasSingleQuasiholeFluxCircuit
  parameterDimension := 2
  windingNumber := 1
  traversalDuration := 20
  closed := true
  degeneracyCrossed := false
  solidAnglePiNumerator := 0
  enclosedFluxQuanta := 1
  enclosedAdditionalQuasiholes := 0
  loopRadiusInMagneticLengths := 100

def physicalBerryNondegenerateEigenstate : PhysicalAdiabaticSector where
  role := .berryInstantaneousDiscreteEigenstate
  normalized := true
  nondegenerateAlongCycle := true
  variationalApproximation := false

def physicalArovasVariationalQuasiholeState : PhysicalAdiabaticSector where
  role := .arovasLocalizedLaughlinQuasiholeState
  normalized := true
  nondegenerateAlongCycle := true
  variationalApproximation := true

def physicalBerryHalfSolidAnglePhase : PhysicalAdiabaticPhase where
  role := .berryHalfSolidAngleGeometricPhase
  piNumerator := -1
  piDenominator := 1
  dynamicalPiNumerator := 5

def physicalArovasOneThirdFluxPhase : PhysicalAdiabaticPhase where
  role := .arovasBackgroundFluxQuasiholePhase
  piNumerator := -2
  piDenominator := 3
  dynamicalPiNumerator := 5

def PhysicalAdiabaticFamilyParameterAt
    (family : PhysicalAdiabaticFamily)
    (space : PhysicalAdiabaticParameterSpace) : Prop :=
  family.parameterDimension = space.dimension ∧
    family.spectralGapPresent = true ∧
      ((family.role = .berryNondegenerateHamiltonianFamily ∧
          space.role = .berryThreeDimensionalHamiltonianParameters) ∨
        (family.role = .arovasLaughlinQuasiholeHamiltonian ∧
          space.role = .arovasTwoDimensionalQuasiholePosition))

def PhysicalAdiabaticCycleDomainAt
    (cycle : PhysicalAdiabaticCycle)
    (space : PhysicalAdiabaticParameterSpace) : Prop :=
  cycle.parameterDimension = space.dimension ∧
    ((cycle.role = .berryHamiltonianParameterCircuit ∧
        space.role = .berryThreeDimensionalHamiltonianParameters) ∨
      (cycle.role = .arovasSingleQuasiholeFluxCircuit ∧
        space.role = .arovasTwoDimensionalQuasiholePosition))

def PhysicalAdiabaticSectorTransportAt
    (family : PhysicalAdiabaticFamily)
    (sector : PhysicalAdiabaticSector)
    (cycle : PhysicalAdiabaticCycle) : Prop :=
  sector.normalized = true ∧
    sector.nondegenerateAlongCycle = true ∧
      cycle.degeneracyCrossed = false ∧
        ((family.role = .berryNondegenerateHamiltonianFamily ∧
            sector.role = .berryInstantaneousDiscreteEigenstate) ∨
          (family.role = .arovasLaughlinQuasiholeHamiltonian ∧
            sector.role = .arovasLocalizedLaughlinQuasiholeState))

def PhysicalBerryHalfSolidAngleFormulaAt
    (family : PhysicalAdiabaticFamily)
    (sector : PhysicalAdiabaticSector)
    (cycle : PhysicalAdiabaticCycle)
    (phase : PhysicalAdiabaticPhase) : Prop :=
  family.role = .berryNondegenerateHamiltonianFamily ∧
    sector.role = .berryInstantaneousDiscreteEigenstate ∧
      cycle.role = .berryHamiltonianParameterCircuit ∧
        phase.role = .berryHalfSolidAngleGeometricPhase ∧
          0 < phase.piDenominator ∧
            2 * phase.piNumerator =
              -cycle.solidAnglePiNumerator * (phase.piDenominator : Int)

def PhysicalArovasBackgroundFluxFormulaAt
    (family : PhysicalAdiabaticFamily)
    (sector : PhysicalAdiabaticSector)
    (cycle : PhysicalAdiabaticCycle)
    (phase : PhysicalAdiabaticPhase) : Prop :=
  family.role = .arovasLaughlinQuasiholeHamiltonian ∧
    sector.role = .arovasLocalizedLaughlinQuasiholeState ∧
      cycle.role = .arovasSingleQuasiholeFluxCircuit ∧
        phase.role = .arovasBackgroundFluxQuasiholePhase ∧
          0 < family.fillingNumerator ∧
            family.fillingNumerator < family.fillingDenominator ∧
              20 ≤ cycle.loopRadiusInMagneticLengths ∧
                phase.piDenominator = family.fillingDenominator ∧
                  phase.piNumerator =
                    -(2 * (family.fillingNumerator : Int) *
                      (cycle.enclosedFluxQuanta : Int) * cycle.windingNumber)

def PhysicalAdiabaticPhaseFormulaAt
    (family : PhysicalAdiabaticFamily)
    (sector : PhysicalAdiabaticSector)
    (cycle : PhysicalAdiabaticCycle)
    (phase : PhysicalAdiabaticPhase) : Prop :=
  PhysicalBerryHalfSolidAngleFormulaAt family sector cycle phase ∨
    PhysicalArovasBackgroundFluxFormulaAt family sector cycle phase

def physicalAdiabaticCycleContext
    (family : PhysicalAdiabaticFamily)
    (space : PhysicalAdiabaticParameterSpace)
    (cycle : PhysicalAdiabaticCycle)
    (sector : PhysicalAdiabaticSector)
    (phase : PhysicalAdiabaticPhase) :
    AdiabaticCyclePhaseContext
      PhysicalAdiabaticFamily PhysicalAdiabaticParameterSpace
      PhysicalAdiabaticCycle PhysicalAdiabaticSector PhysicalAdiabaticPhase where
  selectedFamily := family
  selectedParameterSpace := space
  selectedCycle := cycle
  selectedSector := sector
  selectedPhase := phase
  familyDependsOnParameters := PhysicalAdiabaticFamilyParameterAt
  cycleLiesInParameterSpace := PhysicalAdiabaticCycleDomainAt
  cycleIsClosed := fun selectedCycle => selectedCycle.closed = true
  cycleIsSlowEnough := fun selectedFamily selectedCycle =>
    10 ≤ selectedCycle.traversalDuration ∧
      selectedFamily.spectralGapPresent = true
  selectedSectorTransportableAlong := PhysicalAdiabaticSectorTransportAt
  cycleReturnsFamilyToEquivalentForm := fun selectedFamily selectedCycle =>
    selectedCycle.closed = true ∧
      selectedFamily.parameterDimension = selectedCycle.parameterDimension
  additionalPhaseObtained := PhysicalAdiabaticPhaseFormulaAt
  additionalPhaseDistinctFromDynamicalPhase := fun _ _ _ selectedPhase =>
    0 < selectedPhase.piDenominator ∧
      selectedPhase.piNumerator ≠
        selectedPhase.dynamicalPiNumerator * (selectedPhase.piDenominator : Int)
  phaseIndependentOfTraversalDuration := fun selectedPhase selectedCycle =>
    0 < selectedPhase.piDenominator ∧
      10 ≤ selectedCycle.traversalDuration

def physicalBerryCycleContext :=
  physicalAdiabaticCycleContext
    physicalBerryHamiltonianFamily physicalBerryHamiltonianParameterSpace
      physicalBerryClosedHamiltonianCircuit physicalBerryNondegenerateEigenstate
        physicalBerryHalfSolidAnglePhase

def physicalArovasCycleContext :=
  physicalAdiabaticCycleContext
    physicalArovasLaughlinQuasiholeFamily physicalArovasQuasiholePositionSpace
      physicalArovasSingleQuasiholeLoop physicalArovasVariationalQuasiholeState
        physicalArovasOneThirdFluxPhase

def physicalBerryGeometricCycleModel :
    AdiabaticCyclePhaseModel
      PhysicalAdiabaticFamily PhysicalAdiabaticParameterSpace
      PhysicalAdiabaticCycle PhysicalAdiabaticSector PhysicalAdiabaticPhase :=
  physicalBerryCycleContext.selectedModel

def physicalArovasQuasiholeCycleModel :
    AdiabaticCyclePhaseModel
      PhysicalAdiabaticFamily PhysicalAdiabaticParameterSpace
      PhysicalAdiabaticCycle PhysicalAdiabaticSector PhysicalAdiabaticPhase :=
  physicalArovasCycleContext.selectedModel

def physicalAdiabaticSourceBridges :
    PhysicalAdiabaticSource → List PhysicalAdiabaticSourceBridge
  | .berry1984NondegenerateGeometricPhase =>
      [.berryDiscreteInstantaneousEigenstate,
        .berryClosedThreeDimensionalHamiltonianCircuit,
        .berryDegeneracyExcludedOnTransportCircuit,
        .berryDynamicalAndGeometricFactorsSeparated,
        .berryHalfSolidAngleForSpinHalf,
        .berryOrientationReversesGeometricPhase,
        .berryInterferenceReadoutOnlyProposed]
  | .arovasSchriefferWilczek1984LaughlinQuasiholeTransport =>
      [.arovasIncompressibleOneThirdLaughlinFluid,
        .arovasNormalizedLocalizedQuasiholeState,
        .arovasLargeLoopSuppressesDensityCorrection,
        .arovasSingleHoleBackgroundFluxPhase,
        .arovasFractionalChargeNeedsElectromagneticMatching,
        .arovasSecondHoleInsideOutsidePhaseDifference,
        .arovasFullEncirclingPhaseTwiceExchangePhase,
        .arovasThirdHoleMakesExchangePathDependent,
        .arovasVariationalStateIsNotExactMicroscopicEigenstate,
        .arovasInsensitivityToVariationalMismatchIsAssumed]

def physicalAdiabaticSourceBridgeAt
    (source : PhysicalAdiabaticSource)
    (bridge : PhysicalAdiabaticSourceBridge) : Prop :=
  bridge ∈ physicalAdiabaticSourceBridges source

def physicalAdiabaticSourceFamilyAt :
    PhysicalAdiabaticSource → PhysicalAdiabaticFamily
  | .berry1984NondegenerateGeometricPhase => physicalBerryHamiltonianFamily
  | .arovasSchriefferWilczek1984LaughlinQuasiholeTransport =>
      physicalArovasLaughlinQuasiholeFamily

def physicalAdiabaticSourceSpaceAt :
    PhysicalAdiabaticSource → PhysicalAdiabaticParameterSpace
  | .berry1984NondegenerateGeometricPhase =>
      physicalBerryHamiltonianParameterSpace
  | .arovasSchriefferWilczek1984LaughlinQuasiholeTransport =>
      physicalArovasQuasiholePositionSpace

def physicalAdiabaticSourceSectorAt :
    PhysicalAdiabaticSource → PhysicalAdiabaticSector
  | .berry1984NondegenerateGeometricPhase =>
      physicalBerryNondegenerateEigenstate
  | .arovasSchriefferWilczek1984LaughlinQuasiholeTransport =>
      physicalArovasVariationalQuasiholeState

def physicalAdiabaticSourcePhaseAt :
    PhysicalAdiabaticSource → PhysicalAdiabaticPhase
  | .berry1984NondegenerateGeometricPhase =>
      physicalBerryHalfSolidAnglePhase
  | .arovasSchriefferWilczek1984LaughlinQuasiholeTransport =>
      physicalArovasOneThirdFluxPhase

def physicalAdiabaticSourceCycleAt
    (source : PhysicalAdiabaticSource)
    (cycle : PhysicalAdiabaticCycle) : Prop :=
  (source = .berry1984NondegenerateGeometricPhase ∧
      cycle.role = .berryHamiltonianParameterCircuit ∧
        cycle.parameterDimension = 3 ∧
          cycle.windingNumber = 1 ∧
            cycle.solidAnglePiNumerator = 2 ∧
              cycle.closed = true ∧
                cycle.degeneracyCrossed = false ∧
                  10 ≤ cycle.traversalDuration) ∨
    (source = .arovasSchriefferWilczek1984LaughlinQuasiholeTransport ∧
      cycle.role = .arovasSingleQuasiholeFluxCircuit ∧
        cycle.parameterDimension = 2 ∧
          cycle.windingNumber = 1 ∧
            cycle.enclosedFluxQuanta = 1 ∧
              cycle.enclosedAdditionalQuasiholes = 0 ∧
                cycle.closed = true ∧
                  cycle.degeneracyCrossed = false ∧
                    20 ≤ cycle.loopRadiusInMagneticLengths ∧
                      10 ≤ cycle.traversalDuration)

def PhysicalSourceAdiabaticCyclePhaseAt
    (source : PhysicalAdiabaticSource)
    (model : AdiabaticCyclePhaseModel
      PhysicalAdiabaticFamily PhysicalAdiabaticParameterSpace
      PhysicalAdiabaticCycle PhysicalAdiabaticSector PhysicalAdiabaticPhase) :
    Prop :=
  model.NonvacuousAdiabaticCyclePhaseAt ∧
    model.family = physicalAdiabaticSourceFamilyAt source ∧
      model.parameterSpace = physicalAdiabaticSourceSpaceAt source ∧
        physicalAdiabaticSourceCycleAt source model.cycle ∧
          model.sector = physicalAdiabaticSourceSectorAt source ∧
            model.phase = physicalAdiabaticSourcePhaseAt source

structure PhysicalQuasiholeBraidingReadout where
  firstQuasihole : Nat
  secondQuasihole : Nat
  fillingNumerator : Nat
  fillingDenominator : Nat
  outsidePhasePiNumerator : Int
  insidePhasePiNumerator : Int
  phasePiDenominator : Nat
  fullWindingPhasePiNumerator : Int
  exchangePhasePiNumerator : Int
  enclosedAdditionalQuasiholes : Nat
  loopRadiusInMagneticLengths : Nat
  wellSeparated : Bool
  thirdQuasiholeNearby : Bool
deriving DecidableEq, Repr

def physicalArovasOneThirdQuasiholeBraiding :
    PhysicalQuasiholeBraidingReadout where
  firstQuasihole := 1
  secondQuasihole := 2
  fillingNumerator := 1
  fillingDenominator := 3
  outsidePhasePiNumerator := -2
  insidePhasePiNumerator := 0
  phasePiDenominator := 3
  fullWindingPhasePiNumerator := 2
  exchangePhasePiNumerator := 1
  enclosedAdditionalQuasiholes := 1
  loopRadiusInMagneticLengths := 100
  wellSeparated := true
  thirdQuasiholeNearby := false

def PhysicalFractionalQuasiholeExchangeAt
    (readout : PhysicalQuasiholeBraidingReadout) : Prop :=
  readout.firstQuasihole ≠ readout.secondQuasihole ∧
    0 < readout.fillingNumerator ∧
      readout.fillingNumerator < readout.fillingDenominator ∧
        readout.phasePiDenominator = readout.fillingDenominator ∧
          readout.enclosedAdditionalQuasiholes = 1 ∧
            20 ≤ readout.loopRadiusInMagneticLengths ∧
              readout.wellSeparated = true ∧
                readout.thirdQuasiholeNearby = false ∧
                  readout.insidePhasePiNumerator -
                      readout.outsidePhasePiNumerator =
                    readout.fullWindingPhasePiNumerator ∧
                    readout.fullWindingPhasePiNumerator =
                      2 * readout.exchangePhasePiNumerator ∧
                      readout.exchangePhasePiNumerator =
                        (readout.fillingNumerator : Int)

def physicalAdiabaticInterpretationPossibility :
    PossibilityStatusContext
      PhysicalAdiabaticInterpretiveClaim PhysicalAdiabaticSource where
  consideredPossibleAt := fun claim source =>
    (claim = .berryProposedInterferenceExperimentAlreadyConfirmed ∧
        source = .berry1984NondegenerateGeometricPhase) ∨
      (claim = .arovasVariationalMismatchHarmlessForArbitraryCorrections ∧
        source = .arovasSchriefferWilczek1984LaughlinQuasiholeTransport) ∨
        (claim = .arovasSelectedVariationalStateExactForSomeModelHamiltonian ∧
          source = .arovasSchriefferWilczek1984LaughlinQuasiholeTransport)

def physicalAdiabaticInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalAdiabaticInterpretiveClaim PhysicalAdiabaticSource where
  establishedAt := fun claim source =>
    (claim = .berrySelectedGeometricPhaseEstablished ∧
        source = .berry1984NondegenerateGeometricPhase) ∨
      (claim = .arovasSelectedSingleQuasiholePhaseEstablished ∧
        source = .arovasSchriefferWilczek1984LaughlinQuasiholeTransport) ∨
        (claim = .arovasSelectedTwoQuasiholeFractionalExchangeEstablished ∧
          source = .arovasSchriefferWilczek1984LaughlinQuasiholeTransport)

def physicalBerryDegeneracyCrossingModel :=
  { physicalBerryGeometricCycleModel with
      cycle :=
        { physicalBerryClosedHamiltonianCircuit with
            degeneracyCrossed := true } }

def physicalBerryOpenPathModel :=
  { physicalBerryGeometricCycleModel with
      cycle :=
        { physicalBerryClosedHamiltonianCircuit with closed := false } }

def physicalBerryFastTraversalModel :=
  { physicalBerryGeometricCycleModel with
      cycle :=
        { physicalBerryClosedHamiltonianCircuit with traversalDuration := 1 } }

def physicalBerryDegenerateSectorModel :=
  { physicalBerryGeometricCycleModel with
      sector :=
        { physicalBerryNondegenerateEigenstate with
            nondegenerateAlongCycle := false } }

def physicalBerryDynamicalOnlyModel :=
  { physicalBerryGeometricCycleModel with
      phase :=
        { physicalBerryHalfSolidAnglePhase with
            role := .dynamicalOnlyControlPhase
            piNumerator := 5 } }

def physicalBerryLongerTraversalModel :=
  { physicalBerryGeometricCycleModel with
      cycle :=
        { physicalBerryClosedHamiltonianCircuit with traversalDuration := 40 } }

def physicalArovasSmallLoopModel :=
  { physicalArovasQuasiholeCycleModel with
      cycle :=
        { physicalArovasSingleQuasiholeLoop with
            loopRadiusInMagneticLengths := 1 } }

def physicalArovasIntegralFillingModel :=
  { physicalArovasQuasiholeCycleModel with
      family :=
        { physicalArovasLaughlinQuasiholeFamily with
            fillingNumerator := 1
            fillingDenominator := 1 } }

def physicalArovasUnnormalizedStateModel :=
  { physicalArovasQuasiholeCycleModel with
      sector :=
        { physicalArovasVariationalQuasiholeState with normalized := false } }

def physicalArovasWrongFluxPhaseModel :=
  { physicalArovasQuasiholeCycleModel with
      phase :=
        { physicalArovasOneThirdFluxPhase with piNumerator := -1 } }

def physicalArovasLongerTraversalModel :=
  { physicalArovasQuasiholeCycleModel with
      cycle :=
        { physicalArovasSingleQuasiholeLoop with traversalDuration := 40 } }

def physicalArovasSingleHoleWithoutBraiding :=
  { physicalArovasOneThirdQuasiholeBraiding with
      enclosedAdditionalQuasiholes := 0 }

def physicalArovasWrongExchangeHalfPhase :=
  { physicalArovasOneThirdQuasiholeBraiding with
      exchangePhasePiNumerator := 2 }

def physicalArovasThirdHolePathDependence :=
  { physicalArovasOneThirdQuasiholeBraiding with
      thirdQuasiholeNearby := true }

def physicalBerryReversedCircuit :=
  { physicalBerryClosedHamiltonianCircuit with
      windingNumber := -1
      solidAnglePiNumerator := -2 }

def physicalBerryReversedPhase :=
  { physicalBerryHalfSolidAnglePhase with piNumerator := 1 }

def physicalArovasReversedCircuit :=
  { physicalArovasSingleQuasiholeLoop with windingNumber := -1 }

def physicalArovasReversedPhase :=
  { physicalArovasOneThirdFluxPhase with piNumerator := 2 }

theorem physical_berry_nondegenerate_cycle_phase_is_nonvacuous :
    PhysicalSourceAdiabaticCyclePhaseAt
      .berry1984NondegenerateGeometricPhase physicalBerryGeometricCycleModel := by
  simp [PhysicalSourceAdiabaticCyclePhaseAt,
    AdiabaticCyclePhaseModel.NonvacuousAdiabaticCyclePhaseAt,
    physicalBerryGeometricCycleModel, physicalBerryCycleContext,
    physicalAdiabaticCycleContext, selectedModel, modelAt,
    PhysicalAdiabaticFamilyParameterAt,
    PhysicalAdiabaticCycleDomainAt,
    PhysicalAdiabaticSectorTransportAt,
    PhysicalAdiabaticPhaseFormulaAt,
    PhysicalBerryHalfSolidAngleFormulaAt,
    PhysicalArovasBackgroundFluxFormulaAt,
    physicalAdiabaticSourceFamilyAt, physicalAdiabaticSourceSpaceAt,
    physicalAdiabaticSourceSectorAt, physicalAdiabaticSourcePhaseAt,
    physicalAdiabaticSourceCycleAt, physicalBerryHamiltonianFamily,
    physicalBerryHamiltonianParameterSpace,
    physicalBerryClosedHamiltonianCircuit, physicalBerryNondegenerateEigenstate,
    physicalBerryHalfSolidAnglePhase]

theorem physical_arovas_one_third_quasihole_cycle_phase_is_nonvacuous :
    PhysicalSourceAdiabaticCyclePhaseAt
      .arovasSchriefferWilczek1984LaughlinQuasiholeTransport
        physicalArovasQuasiholeCycleModel := by
  simp [PhysicalSourceAdiabaticCyclePhaseAt,
    AdiabaticCyclePhaseModel.NonvacuousAdiabaticCyclePhaseAt,
    physicalArovasQuasiholeCycleModel, physicalArovasCycleContext,
    physicalAdiabaticCycleContext, selectedModel, modelAt,
    PhysicalAdiabaticFamilyParameterAt,
    PhysicalAdiabaticCycleDomainAt,
    PhysicalAdiabaticSectorTransportAt,
    PhysicalAdiabaticPhaseFormulaAt,
    PhysicalBerryHalfSolidAngleFormulaAt,
    PhysicalArovasBackgroundFluxFormulaAt,
    physicalAdiabaticSourceFamilyAt, physicalAdiabaticSourceSpaceAt,
    physicalAdiabaticSourceSectorAt, physicalAdiabaticSourcePhaseAt,
    physicalAdiabaticSourceCycleAt, physicalArovasLaughlinQuasiholeFamily,
    physicalArovasQuasiholePositionSpace,
    physicalArovasSingleQuasiholeLoop, physicalArovasVariationalQuasiholeState,
    physicalArovasOneThirdFluxPhase]

theorem two_quasiholes_realize_fractional_full_winding_and_exchange_phases :
    PhysicalFractionalQuasiholeExchangeAt
        physicalArovasOneThirdQuasiholeBraiding ∧
      physicalArovasOneThirdQuasiholeBraiding.fillingNumerator = 1 ∧
        physicalArovasOneThirdQuasiholeBraiding.fillingDenominator = 3 ∧
          physicalArovasOneThirdQuasiholeBraiding.fullWindingPhasePiNumerator = 2 ∧
            physicalArovasOneThirdQuasiholeBraiding.exchangePhasePiNumerator = 1 := by
  simp [PhysicalFractionalQuasiholeExchangeAt,
    physicalArovasOneThirdQuasiholeBraiding]

theorem reversing_berry_and_quasihole_loops_reverses_their_geometric_phases :
    PhysicalBerryHalfSolidAngleFormulaAt physicalBerryHamiltonianFamily
          physicalBerryNondegenerateEigenstate physicalBerryReversedCircuit
            physicalBerryReversedPhase ∧
      PhysicalArovasBackgroundFluxFormulaAt
          physicalArovasLaughlinQuasiholeFamily
          physicalArovasVariationalQuasiholeState
          physicalArovasReversedCircuit physicalArovasReversedPhase ∧
        physicalBerryReversedPhase.piNumerator =
            -physicalBerryHalfSolidAnglePhase.piNumerator ∧
          physicalArovasReversedPhase.piNumerator =
            -physicalArovasOneThirdFluxPhase.piNumerator := by
  simp [PhysicalBerryHalfSolidAngleFormulaAt,
    PhysicalArovasBackgroundFluxFormulaAt,
    physicalBerryHamiltonianFamily, physicalBerryNondegenerateEigenstate,
    physicalBerryClosedHamiltonianCircuit, physicalBerryHalfSolidAnglePhase,
    physicalBerryReversedCircuit, physicalBerryReversedPhase,
    physicalArovasLaughlinQuasiholeFamily,
    physicalArovasVariationalQuasiholeState,
    physicalArovasSingleQuasiholeLoop, physicalArovasOneThirdFluxPhase,
    physicalArovasReversedCircuit, physicalArovasReversedPhase]

theorem single_quasihole_phase_does_not_alone_establish_fractional_exchange :
    PhysicalSourceAdiabaticCyclePhaseAt
          .arovasSchriefferWilczek1984LaughlinQuasiholeTransport
            physicalArovasQuasiholeCycleModel ∧
      ¬PhysicalFractionalQuasiholeExchangeAt
        physicalArovasSingleHoleWithoutBraiding := by
  refine ⟨physical_arovas_one_third_quasihole_cycle_phase_is_nonvacuous, ?_⟩
  simp [PhysicalFractionalQuasiholeExchangeAt,
    physicalArovasSingleHoleWithoutBraiding,
    physicalArovasOneThirdQuasiholeBraiding]

theorem adiabatic_cycle_source_limitations_remain_epistemically_open :
    physicalAdiabaticInterpretationPossibility.TentativeAt
          physicalAdiabaticInterpretationEstablishment
            .berryProposedInterferenceExperimentAlreadyConfirmed
              .berry1984NondegenerateGeometricPhase ∧
      physicalAdiabaticInterpretationPossibility.TentativeAt
          physicalAdiabaticInterpretationEstablishment
            .arovasVariationalMismatchHarmlessForArbitraryCorrections
              .arovasSchriefferWilczek1984LaughlinQuasiholeTransport ∧
        physicalAdiabaticInterpretationPossibility.TentativeAt
            physicalAdiabaticInterpretationEstablishment
              .arovasSelectedVariationalStateExactForSomeModelHamiltonian
                .arovasSchriefferWilczek1984LaughlinQuasiholeTransport := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalAdiabaticInterpretationPossibility,
    physicalAdiabaticInterpretationEstablishment]

theorem adiabatic_cycles_distinguish_berry_eigenstate_holonomy_laughlin_quasiholes_fractional_braiding_and_source_scope :
    physicalBerryGeometricCycleModel.family ≠
        physicalArovasQuasiholeCycleModel.family ∧
      physicalBerryGeometricCycleModel.parameterSpace.dimension = 3 ∧
        physicalArovasQuasiholeCycleModel.parameterSpace.dimension = 2 ∧
          physicalBerryGeometricCycleModel.sector.variationalApproximation = false ∧
            physicalArovasQuasiholeCycleModel.sector.variationalApproximation = true ∧
              physicalBerryGeometricCycleModel.phase.piNumerator = -1 ∧
                physicalBerryGeometricCycleModel.phase.piDenominator = 1 ∧
                  physicalArovasQuasiholeCycleModel.family.fillingNumerator = 1 ∧
                    physicalArovasQuasiholeCycleModel.family.fillingDenominator = 3 ∧
                      physicalArovasQuasiholeCycleModel.phase.piNumerator = -2 ∧
                        physicalArovasQuasiholeCycleModel.phase.piDenominator = 3 ∧
                          physicalAdiabaticSourceBridgeAt
                              .berry1984NondegenerateGeometricPhase
                                .berryHalfSolidAngleForSpinHalf ∧
                            ¬physicalAdiabaticSourceBridgeAt
                                .berry1984NondegenerateGeometricPhase
                                  .arovasSecondHoleInsideOutsidePhaseDifference ∧
                              physicalAdiabaticSourceBridgeAt
                                  .arovasSchriefferWilczek1984LaughlinQuasiholeTransport
                                    .arovasSecondHoleInsideOutsidePhaseDifference ∧
                                physicalAdiabaticSourceBridgeAt
                                    .arovasSchriefferWilczek1984LaughlinQuasiholeTransport
                                      .arovasVariationalStateIsNotExactMicroscopicEigenstate ∧
                                  ¬physicalAdiabaticSourceBridgeAt
                                      .arovasSchriefferWilczek1984LaughlinQuasiholeTransport
                                        .berryDiscreteInstantaneousEigenstate ∧
                                    ¬PhysicalSourceAdiabaticCyclePhaseAt
                                        .berry1984NondegenerateGeometricPhase
                                          physicalBerryDegeneracyCrossingModel ∧
                                      ¬PhysicalSourceAdiabaticCyclePhaseAt
                                          .berry1984NondegenerateGeometricPhase
                                            physicalBerryOpenPathModel ∧
                                        ¬PhysicalSourceAdiabaticCyclePhaseAt
                                            .berry1984NondegenerateGeometricPhase
                                              physicalBerryFastTraversalModel ∧
                                          ¬PhysicalSourceAdiabaticCyclePhaseAt
                                              .berry1984NondegenerateGeometricPhase
                                                physicalBerryDegenerateSectorModel ∧
                                            ¬PhysicalSourceAdiabaticCyclePhaseAt
                                                .berry1984NondegenerateGeometricPhase
                                                  physicalBerryDynamicalOnlyModel ∧
                                              ¬PhysicalSourceAdiabaticCyclePhaseAt
                                                  .arovasSchriefferWilczek1984LaughlinQuasiholeTransport
                                                    physicalArovasSmallLoopModel ∧
                                                ¬PhysicalSourceAdiabaticCyclePhaseAt
                                                    .arovasSchriefferWilczek1984LaughlinQuasiholeTransport
                                                      physicalArovasIntegralFillingModel ∧
                                                  ¬PhysicalSourceAdiabaticCyclePhaseAt
                                                      .arovasSchriefferWilczek1984LaughlinQuasiholeTransport
                                                        physicalArovasUnnormalizedStateModel ∧
                                                    ¬PhysicalSourceAdiabaticCyclePhaseAt
                                                        .arovasSchriefferWilczek1984LaughlinQuasiholeTransport
                                                          physicalArovasWrongFluxPhaseModel ∧
                                                      ¬PhysicalFractionalQuasiholeExchangeAt
                                                          physicalArovasSingleHoleWithoutBraiding ∧
                                                        ¬PhysicalFractionalQuasiholeExchangeAt
                                                            physicalArovasWrongExchangeHalfPhase ∧
                                                          ¬PhysicalFractionalQuasiholeExchangeAt
                                                              physicalArovasThirdHolePathDependence ∧
                                                            PhysicalSourceAdiabaticCyclePhaseAt
                                                                .berry1984NondegenerateGeometricPhase
                                                                  physicalBerryLongerTraversalModel ∧
                                                              PhysicalSourceAdiabaticCyclePhaseAt
                                                                  .arovasSchriefferWilczek1984LaughlinQuasiholeTransport
                                                                    physicalArovasLongerTraversalModel ∧
                                                                PhysicalFractionalQuasiholeExchangeAt
                                                                    physicalArovasOneThirdQuasiholeBraiding ∧
                                                                  PhysicalSourceAdiabaticCyclePhaseAt
                                                                      .berry1984NondegenerateGeometricPhase
                                                                        physicalBerryGeometricCycleModel ∧
                                                                    PhysicalSourceAdiabaticCyclePhaseAt
                                                                        .arovasSchriefferWilczek1984LaughlinQuasiholeTransport
                                                                          physicalArovasQuasiholeCycleModel := by
  simp [PhysicalSourceAdiabaticCyclePhaseAt,
    AdiabaticCyclePhaseModel.NonvacuousAdiabaticCyclePhaseAt,
    physicalBerryGeometricCycleModel, physicalBerryCycleContext,
    physicalArovasQuasiholeCycleModel, physicalArovasCycleContext,
    physicalAdiabaticCycleContext, selectedModel, modelAt,
    PhysicalAdiabaticFamilyParameterAt,
    PhysicalAdiabaticCycleDomainAt,
    PhysicalAdiabaticSectorTransportAt,
    PhysicalAdiabaticPhaseFormulaAt,
    PhysicalBerryHalfSolidAngleFormulaAt,
    PhysicalArovasBackgroundFluxFormulaAt,
    physicalAdiabaticSourceFamilyAt, physicalAdiabaticSourceSpaceAt,
    physicalAdiabaticSourceSectorAt, physicalAdiabaticSourcePhaseAt,
    physicalAdiabaticSourceCycleAt,
    physicalAdiabaticSourceBridgeAt, physicalAdiabaticSourceBridges,
    PhysicalFractionalQuasiholeExchangeAt,
    physicalBerryHamiltonianFamily,
    physicalBerryHamiltonianParameterSpace,
    physicalBerryClosedHamiltonianCircuit,
    physicalBerryNondegenerateEigenstate,
    physicalBerryHalfSolidAnglePhase,
    physicalArovasLaughlinQuasiholeFamily,
    physicalArovasQuasiholePositionSpace,
    physicalArovasSingleQuasiholeLoop,
    physicalArovasVariationalQuasiholeState,
    physicalArovasOneThirdFluxPhase,
    physicalArovasOneThirdQuasiholeBraiding,
    physicalBerryDegeneracyCrossingModel,
    physicalBerryOpenPathModel,
    physicalBerryFastTraversalModel,
    physicalBerryDegenerateSectorModel,
    physicalBerryDynamicalOnlyModel,
    physicalBerryLongerTraversalModel,
    physicalArovasSmallLoopModel,
    physicalArovasIntegralFillingModel,
    physicalArovasUnnormalizedStateModel,
    physicalArovasWrongFluxPhaseModel,
    physicalArovasLongerTraversalModel,
    physicalArovasSingleHoleWithoutBraiding,
    physicalArovasWrongExchangeHalfPhase,
    physicalArovasThirdHolePathDependence]

end Countermodels

end AdiabaticCyclePhaseContext

end PhysicsLogic.Framework
