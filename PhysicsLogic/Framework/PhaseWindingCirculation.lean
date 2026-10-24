import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Paradigm.ThermodynamicLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Phase Winding and Circulation

The original Kosterlitz-Thouless planar-spin argument and Feynman's
two-fluid helium argument independently use the same narrow topological
step. Around a selected closed contour a phase increment is an integer
multiple of `2 pi`; the phase-flow relation then makes circulation an
integer multiple of a positive circulation quantum. Local irrotationality is
compatible with nonzero circulation when the contour is multiply connected.
The microscopic phase field, vortex core, velocity field, and dynamical
stability calculations remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Paradigm.ThermodynamicLimit

noncomputable section

universe uDescription uRegime uContour uDerivation

/--
Proof-free data selected by one phase-winding route. It keeps the actual
contour, winding, phase increment, circulation quantum, circulation, and
local-vorticity readout rather than reducing them to a route label.
-/
structure PhaseWindingCirculationConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Contour : Type uContour) where
  description : Description
  regime : Regime
  contour : Contour
  phaseIncrement : Real
  winding : Int
  circulationQuantum : Real
  circulation : Real
  localVorticity : Real

/--
The selected winding constraint paired with one typed paper-local
derivation. The source relation is not reconstructed from a shared
quantized-circulation endpoint.
-/
structure PhaseWindingCirculationDerivationConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Contour : Type uContour)
    (Derivation : Type uDerivation) where
  windingConstraint :
    PhaseWindingCirculationConstraint Description Regime Contour
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The explained phenomenon: the selected contour carries nonzero quantized
circulation while remaining locally irrotational. The phase-winding and
phase-flow premises stay in the constraint rather than being restated as the
phenomenon.
-/
structure QuantizedIrrotationalCirculationPhenomenon
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Contour : Type uContour) where
  description : Description
  regime : Regime
  contour : Contour
  winding : Int
  circulationQuantum : Real
  circulation : Real
  localVorticity : Real

structure PhaseWindingCirculationContext
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Contour : Type uContour) where
  selectedDescription : Description
  selectedRegime : Regime
  selectedContour : Contour
  phaseIncrement : Real
  winding : Int
  circulationQuantum : Real
  circulation : Real
  localVorticity : Real
  validity : ValidityContext Description Regime

namespace PhaseWindingCirculationContext

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {Contour : Type uContour}

/-- The exact proof-free winding constraint selected by this context. -/
def selectedPhaseWindingCirculationConstraint
    (context : PhaseWindingCirculationContext Description Regime Contour) :
    PhaseWindingCirculationConstraint Description Regime Contour where
  description := context.selectedDescription
  regime := context.selectedRegime
  contour := context.selectedContour
  phaseIncrement := context.phaseIncrement
  winding := context.winding
  circulationQuantum := context.circulationQuantum
  circulation := context.circulation
  localVorticity := context.localVorticity

/-- The selected winding constraint together with one source derivation. -/
def selectedPhaseWindingCirculationDerivationConstraint
    (context : PhaseWindingCirculationContext Description Regime Contour)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    PhaseWindingCirculationDerivationConstraint
      Description Regime Contour Derivation where
  windingConstraint := context.selectedPhaseWindingCirculationConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected nonzero, quantized, locally irrotational circulation. -/
def selectedQuantizedIrrotationalCirculationPhenomenon
    (context : PhaseWindingCirculationContext Description Regime Contour) :
    QuantizedIrrotationalCirculationPhenomenon
      Description Regime Contour where
  description := context.selectedDescription
  regime := context.selectedRegime
  contour := context.selectedContour
  winding := context.winding
  circulationQuantum := context.circulationQuantum
  circulation := context.circulation
  localVorticity := context.localVorticity

def PhaseWindingDomainAt
    (context : PhaseWindingCirculationContext Description Regime Contour) :
    Prop :=
  0 < context.circulationQuantum

def IntegerPhaseWindingAt
    (context : PhaseWindingCirculationContext Description Regime Contour) :
    Prop :=
  context.phaseIncrement = 2 * Real.pi * (context.winding : Real)

def PhaseFlowRelationAt
    (context : PhaseWindingCirculationContext Description Regime Contour) :
    Prop :=
  context.circulation =
    context.circulationQuantum *
      (context.phaseIncrement / (2 * Real.pi))

def LocallyIrrotationalAt
    (context : PhaseWindingCirculationContext Description Regime Contour) :
    Prop :=
  context.localVorticity = 0

def QuantizedCirculationAt
    (context : PhaseWindingCirculationContext Description Regime Contour) :
    Prop :=
  context.circulation =
    context.circulationQuantum * (context.winding : Real)

def ScopedPhaseWindingCirculationAt
    (context : PhaseWindingCirculationContext Description Regime Contour) :
    Prop :=
  context.validity.validAt
      context.selectedDescription context.selectedRegime ∧
    context.PhaseWindingDomainAt ∧ context.IntegerPhaseWindingAt ∧
      context.PhaseFlowRelationAt ∧ context.LocallyIrrotationalAt

def NonvacuousPhaseWindingCirculationAt
    (context : PhaseWindingCirculationContext Description Regime Contour) :
    Prop :=
  context.ScopedPhaseWindingCirculationAt ∧ context.winding ≠ 0

/--
Direct branch-independent content of the completed route. This is weaker
than retaining every premise: it records local irrotationality and the
selected nonzero quantized circulation that the route explains.
-/
def NonvacuousQuantizedIrrotationalCirculationAt
    (context : PhaseWindingCirculationContext Description Regime Contour) :
    Prop :=
  context.LocallyIrrotationalAt ∧ context.QuantizedCirculationAt ∧
    context.circulation ≠ 0

/--
Ordinary structural explanation requires the complete nonzero winding route
for the exact selected contour.
-/
def toStructuralExplanationContext
    (context : PhaseWindingCirculationContext Description Regime Contour) :
    StructuralExplanationContext
      (PhaseWindingCirculationContext Description Regime Contour)
      (PhaseWindingCirculationConstraint Description Regime Contour)
      (QuantizedIrrotationalCirculationPhenomenon
        Description Regime Contour)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint = candidate.selectedPhaseWindingCirculationConstraint /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousPhaseWindingCirculationAt
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = context /\
      phenomenon =
          candidate.selectedQuantizedIrrotationalCirculationPhenomenon /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousQuantizedIrrotationalCirculationAt

/--
Source-sensitive explanation adds one independently realized paper-local
derivation to the same complete winding route.
-/
def toSourceStructuralExplanationContext
    (context : PhaseWindingCirculationContext Description Regime Contour)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (PhaseWindingCirculationContext Description Regime Contour)
      (PhaseWindingCirculationDerivationConstraint
        Description Regime Contour Derivation)
      (QuantizedIrrotationalCirculationPhenomenon
        Description Regime Contour)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint =
          context.selectedPhaseWindingCirculationDerivationConstraint
            sourceDerivation derivationObtains /\
        regime = context.selectedRegime /\
          derivationObtains sourceDerivation /\
            context.toStructuralExplanationContext.satisfies
              candidate context.selectedPhaseWindingCirculationConstraint
                regime
  phenomenonObtains := context.toStructuralExplanationContext.phenomenonObtains

/-- Structural explanation of the selected nonzero quantized circulation. -/
def DirectStructuralPhaseWindingCirculationExplanationAt
    (context : PhaseWindingCirculationContext Description Regime Contour) :
    Prop :=
  context.toStructuralExplanationContext.StructurallyExplains
    context context.selectedQuantizedIrrotationalCirculationPhenomenon
      context.selectedRegime

/-- Structural explanation retaining one realized paper-local derivation. -/
def SourceStructuralPhaseWindingCirculationExplanationAt
    (context : PhaseWindingCirculationContext Description Regime Contour)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    |>.StructurallyExplains
      context context.selectedQuantizedIrrotationalCirculationPhenomenon
        context.selectedRegime

theorem phase_winding_and_flow_relation_quantize_circulation
    (context : PhaseWindingCirculationContext Description Regime Contour)
    (phase : context.IntegerPhaseWindingAt)
    (flow : context.PhaseFlowRelationAt) :
    context.QuantizedCirculationAt := by
  unfold QuantizedCirculationAt
  unfold PhaseFlowRelationAt at flow
  rw [phase] at flow
  have piNonzero : (2 * Real.pi : Real) ≠ 0 := by positivity
  simpa [mul_div_cancel_left₀, piNonzero] using flow

theorem nonzero_winding_forces_nonzero_circulation
    (context : PhaseWindingCirculationContext Description Regime Contour)
    (domain : context.PhaseWindingDomainAt)
    (quantized : context.QuantizedCirculationAt)
    (winding : context.winding ≠ 0) :
    context.circulation ≠ 0 := by
  rw [QuantizedCirculationAt] at quantized
  rw [quantized]
  exact mul_ne_zero (ne_of_gt domain) (by exact_mod_cast winding)

theorem scoped_phase_winding_retains_irrotational_quantized_circulation
    (context : PhaseWindingCirculationContext Description Regime Contour)
    (established : context.ScopedPhaseWindingCirculationAt) :
    context.LocallyIrrotationalAt ∧ context.QuantizedCirculationAt := by
  refine ⟨established.2.2.2.2, ?_⟩
  exact context.phase_winding_and_flow_relation_quantize_circulation
    established.2.2.1 established.2.2.2.1

theorem scoped_nonzero_winding_realizes_nonvacuous_phase_circulation
    (context : PhaseWindingCirculationContext Description Regime Contour)
    (established : context.ScopedPhaseWindingCirculationAt)
    (winding : context.winding ≠ 0) :
    context.NonvacuousPhaseWindingCirculationAt :=
  ⟨established, winding⟩

theorem nonvacuous_phase_winding_exposes_quantized_nonzero_circulation
    (context : PhaseWindingCirculationContext Description Regime Contour)
    (nonvacuous : context.NonvacuousPhaseWindingCirculationAt) :
    context.QuantizedCirculationAt ∧ context.circulation ≠ 0 := by
  have quantized :=
    (context.scoped_phase_winding_retains_irrotational_quantized_circulation
      nonvacuous.1).2
  exact ⟨quantized,
    context.nonzero_winding_forces_nonzero_circulation
      nonvacuous.1.2.1 quantized nonvacuous.2⟩

/--
The complete nonzero winding route establishes the direct locally
irrotational, quantized, nonzero circulation phenomenon.
-/
theorem
    nonvacuous_phase_winding_establishes_quantized_irrotational_circulation
    (context : PhaseWindingCirculationContext Description Regime Contour)
    (nonvacuous : context.NonvacuousPhaseWindingCirculationAt) :
    context.NonvacuousQuantizedIrrotationalCirculationAt := by
  have output :=
    context.nonvacuous_phase_winding_exposes_quantized_nonzero_circulation
      nonvacuous
  exact ⟨nonvacuous.1.2.2.2.2, output.1, output.2⟩

/--
A complete nonzero winding route structurally explains the selected
quantized, locally irrotational circulation.
-/
theorem
    nonvacuous_phase_winding_realizes_structural_phase_winding_circulation_explanation
    (context : PhaseWindingCirculationContext Description Regime Contour)
    (nonvacuous : context.NonvacuousPhaseWindingCirculationAt) :
    context.DirectStructuralPhaseWindingCirculationExplanationAt := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    context.toStructuralExplanationContext
    context context.selectedPhaseWindingCirculationConstraint
      context.selectedQuantizedIrrotationalCirculationPhenomenon
        context.selectedRegime
  · exact ⟨rfl, rfl, rfl, nonvacuous⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateNonvacuous⟩
    exact
      ⟨rfl, rfl, rfl,
        nonvacuous_phase_winding_establishes_quantized_irrotational_circulation
          candidate candidateNonvacuous⟩

/--
A realized paper-local derivation and raw nonzero winding route give the
source-sensitive explanation without consuming an ordinary explanation.
-/
theorem
    source_derivation_and_nonvacuous_phase_winding_realize_source_structural_phase_winding_circulation_explanation
    (context : PhaseWindingCirculationContext Description Regime Contour)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (nonvacuous : context.NonvacuousPhaseWindingCirculationAt) :
    context.SourceStructuralPhaseWindingCirculationExplanationAt
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    context
    (context.selectedPhaseWindingCirculationDerivationConstraint
      sourceDerivation derivationObtains)
    context.selectedQuantizedIrrotationalCirculationPhenomenon
      context.selectedRegime
  · exact ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl, rfl, nonvacuous⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateNonvacuous⟩
    exact
      ⟨rfl, rfl, rfl,
        nonvacuous_phase_winding_establishes_quantized_irrotational_circulation
          candidate candidateNonvacuous⟩

/-- A source-sensitive winding explanation exposes its derivation. -/
theorem source_structural_phase_winding_explanation_exposes_derivation
    (context : PhaseWindingCirculationContext Description Regime Contour)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralPhaseWindingCirculationExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper-local provenance retains the ordinary explanation. -/
theorem
    source_structural_phase_winding_explanation_entails_ordinary_explanation
    (context : PhaseWindingCirculationContext Description Regime Contour)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralPhaseWindingCirculationExplanationAt
        sourceDerivation derivationObtains) :
    context.DirectStructuralPhaseWindingCirculationExplanationAt := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_sameContext, _sourceConstraint, _sourceRegime, _sourceRealized,
      _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
        nonvacuous⟩
  exact
    context
      |>.nonvacuous_phase_winding_realizes_structural_phase_winding_circulation_explanation
        nonvacuous

/-- Ordinary structural explanation entails the direct circulation result. -/
theorem
    structural_phase_winding_explanation_entails_quantized_irrotational_circulation
    (context : PhaseWindingCirculationContext Description Regime Contour)
    (explanation :
      context.DirectStructuralPhaseWindingCirculationExplanationAt) :
    context.NonvacuousQuantizedIrrotationalCirculationAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      context.toStructuralExplanationContext
      context context.selectedQuantizedIrrotationalCirculationPhenomenon
        context.selectedRegime explanation
  exact obtains.2.2.2

theorem scoped_phase_winding_data_are_retained
    (context : PhaseWindingCirculationContext Description Regime Contour)
    (established : context.ScopedPhaseWindingCirculationAt) :
    context.validity.validAt
        context.selectedDescription context.selectedRegime ∧
      context.PhaseWindingDomainAt ∧ context.IntegerPhaseWindingAt ∧
        context.PhaseFlowRelationAt ∧ context.LocallyIrrotationalAt :=
  established

namespace Countermodels

private def testValidity : ValidityContext Unit Unit where
  validAt := fun _ _ => True

noncomputable def irrotationalWindingRing :
    PhaseWindingCirculationContext Unit Unit Unit where
  selectedDescription := ()
  selectedRegime := ()
  selectedContour := ()
  phaseIncrement := 2 * Real.pi
  winding := 1
  circulationQuantum := 1
  circulation := 1
  localVorticity := 0
  validity := testValidity

theorem local_irrotationality_is_compatible_with_nonzero_quantized_circulation :
    irrotationalWindingRing.ScopedPhaseWindingCirculationAt ∧
      irrotationalWindingRing.QuantizedCirculationAt ∧
      irrotationalWindingRing.circulation ≠ 0 := by
  norm_num [ScopedPhaseWindingCirculationAt, PhaseWindingDomainAt,
    IntegerPhaseWindingAt, PhaseFlowRelationAt, LocallyIrrotationalAt,
    QuantizedCirculationAt, irrotationalWindingRing, testValidity,
    Real.pi_ne_zero]

theorem irrotational_winding_ring_realizes_nonvacuous_phase_circulation :
    irrotationalWindingRing.NonvacuousPhaseWindingCirculationAt := by
  refine ⟨local_irrotationality_is_compatible_with_nonzero_quantized_circulation.1,
    ?_⟩
  norm_num [irrotationalWindingRing]

noncomputable def phaseWindingWithoutFlow :
    PhaseWindingCirculationContext Unit Unit Unit :=
  { irrotationalWindingRing with circulation := 0 }

theorem integer_phase_winding_without_flow_relation_does_not_supply_circulation :
    phaseWindingWithoutFlow.PhaseWindingDomainAt ∧
      phaseWindingWithoutFlow.IntegerPhaseWindingAt ∧
      phaseWindingWithoutFlow.LocallyIrrotationalAt ∧
      ¬phaseWindingWithoutFlow.PhaseFlowRelationAt ∧
      ¬phaseWindingWithoutFlow.QuantizedCirculationAt := by
  norm_num [PhaseWindingDomainAt, IntegerPhaseWindingAt,
    PhaseFlowRelationAt, LocallyIrrotationalAt, QuantizedCirculationAt,
    phaseWindingWithoutFlow, irrotationalWindingRing, Real.pi_ne_zero]

noncomputable def quantizedFlowWithoutPhaseWinding :
    PhaseWindingCirculationContext Unit Unit Unit :=
  { irrotationalWindingRing with phaseIncrement := 0 }

theorem quantized_circulation_without_phase_relation_does_not_supply_winding_setup :
    quantizedFlowWithoutPhaseWinding.PhaseWindingDomainAt ∧
      quantizedFlowWithoutPhaseWinding.QuantizedCirculationAt ∧
      quantizedFlowWithoutPhaseWinding.LocallyIrrotationalAt ∧
      ¬quantizedFlowWithoutPhaseWinding.IntegerPhaseWindingAt ∧
      ¬quantizedFlowWithoutPhaseWinding.PhaseFlowRelationAt := by
  norm_num [PhaseWindingDomainAt, IntegerPhaseWindingAt,
    PhaseFlowRelationAt, LocallyIrrotationalAt, QuantizedCirculationAt,
    quantizedFlowWithoutPhaseWinding, irrotationalWindingRing,
    Real.pi_ne_zero]

noncomputable def irrotationalZeroWinding :
    PhaseWindingCirculationContext Unit Unit Unit :=
  { irrotationalWindingRing with
      phaseIncrement := 0
      winding := 0
      circulation := 0 }

theorem local_irrotationality_alone_does_not_select_a_nonzero_winding_sector :
    irrotationalZeroWinding.ScopedPhaseWindingCirculationAt ∧
      irrotationalZeroWinding.QuantizedCirculationAt ∧
      irrotationalZeroWinding.winding = 0 ∧
      irrotationalZeroWinding.circulation = 0 := by
  norm_num [ScopedPhaseWindingCirculationAt, PhaseWindingDomainAt,
    IntegerPhaseWindingAt, PhaseFlowRelationAt, LocallyIrrotationalAt,
    QuantizedCirculationAt, irrotationalZeroWinding,
    irrotationalWindingRing, testValidity, Real.pi_ne_zero]

theorem scoped_zero_winding_does_not_establish_nonvacuous_circulation :
    irrotationalZeroWinding.ScopedPhaseWindingCirculationAt ∧
      ¬irrotationalZeroWinding.NonvacuousPhaseWindingCirculationAt := by
  refine ⟨local_irrotationality_alone_does_not_select_a_nonzero_winding_sector.1,
    ?_⟩
  intro nonvacuous
  exact nonvacuous.2 rfl

/-- A deliberately unrealized source token for the provenance countermodel. -/
inductive MissingPhaseWindingDerivation where
  | absent
deriving DecidableEq, Repr

def missingPhaseWindingDerivationObtains :
    MissingPhaseWindingDerivation -> Prop :=
  fun _sourceDerivation => False

/--
A complete nonzero winding route and ordinary explanation do not manufacture
a paper-local derivation.
-/
theorem
    completed_phase_winding_route_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    irrotationalWindingRing.NonvacuousPhaseWindingCirculationAt /\
      irrotationalWindingRing.DirectStructuralPhaseWindingCirculationExplanationAt /\
        ¬irrotationalWindingRing.SourceStructuralPhaseWindingCirculationExplanationAt
          .absent missingPhaseWindingDerivationObtains := by
  have nonvacuous :
      irrotationalWindingRing.NonvacuousPhaseWindingCirculationAt :=
    irrotational_winding_ring_realizes_nonvacuous_phase_circulation
  refine ⟨nonvacuous, ?_, ?_⟩
  · exact
      irrotationalWindingRing
        |>.nonvacuous_phase_winding_realizes_structural_phase_winding_circulation_explanation
          nonvacuous
  · intro sourceExplanation
    have missing :=
      irrotationalWindingRing
        |>.source_structural_phase_winding_explanation_exposes_derivation
          sourceExplanation
    change False at missing
    exact missing

inductive PhysicalWindingDescription where
  | feynmanNeutralHeliumToroidalRing
  | kosterlitzThoulessPlanarXYVortexGas
  | kosterlitzThoulessNeutralSuperfluidFilm
  | screenedChargedSuperconductingFilm
  | isotropicHeisenbergTwoAnglePlane
  | simplyConnectedHeliumVessel
deriving DecidableEq, Repr

inductive PhysicalWindingRegime where
  | feynmanLowTemperatureSlowBackgroundFlow
  | kosterlitzThoulessColdBoundVortexPhase
  | kosterlitzThoulessHotFreeVortexPhase
  | kosterlitzThoulessThermodynamicMetastableLimit
  | screenedChargedFilmRegime
  | heisenbergContinuouslyUnwoundRegime
  | uncontrolledLambdaTransitionRegime
deriving DecidableEq, Repr

inductive PhysicalWindingContour where
  | feynmanToroidalNoncontractibleRing
  | kosterlitzThoulessPlanarPositiveVortexLoop
  | kosterlitzThoulessNeutralFilmPeriodicLoop
  | simplyConnectedContractibleLoop
  | vortexCoreCrossingLoop
  | heisenbergContinuouslyUnwoundLoop
deriving DecidableEq, Repr

inductive PhysicalWindingTopology where
  | multiplyConnectedThreeDimensionalHeliumTorus
  | puncturedTwoDimensionalPlanarSpinDomain
  | periodicTwoDimensionalNeutralFilm
  | simplyConnectedCoreFreeDomain
  | finitePenetrationDepthChargedFilm
  | continuouslyUnwoundTwoAngleSphere
deriving DecidableEq, Repr

inductive PhysicalWindingPhaseField where
  | feynmanManyBodyNeutralHeliumPhase
  | kosterlitzThoulessCompactPlanarSpinAngle
  | kosterlitzThoulessLocalNeutralCondensatePhase
  | chargedGaugeCoupledOrderParameter
  | heisenbergTwoAngleMagnetizationTexture
deriving DecidableEq, Repr

inductive PhysicalWindingDefect where
  | feynmanPersistentToroidalFlowSector
  | kosterlitzThoulessPositiveUnitVortex
  | kosterlitzThoulessNegativeUnitAntivortex
  | kosterlitzThoulessNeutralBoundVortexPair
  | kosterlitzThoulessFreeIsolatedVortex
  | neutralFilmPersistentFlowSector
  | screenedChargedFiniteEnergyFluxLine
  | continuouslyUnwoundHeisenbergTexture
deriving DecidableEq, Repr

inductive PhysicalWindingCore where
  | multiplyConnectedHeliumTorusHole
  | excludedFinitePlanarVortexCore
  | excludedFiniteNeutralFilmVortexCore
  | crossedUnexcludedVortexCore
  | finitePenetrationDepthFluxCore
deriving DecidableEq, Repr

inductive PhysicalWindingSource where
  | feynman1954ManyBodyNeutralHeliumRing
  | kosterlitzThouless1973PlanarVortexAndNeutralFilm
deriving DecidableEq, Repr

inductive PhysicalWindingSourceBridge where
  | feynmanManyBodyGroundStatePhaseFactor
  | feynmanPhaseGradientDefinesBackgroundVelocity
  | feynmanLocallyIrrotationalBackgroundFlow
  | feynmanMultiplyConnectedToroidalRing
  | feynmanSingleValuedManyBodyWavefunction
  | feynmanIntegerPersistentRingWinding
  | feynmanCirculationQuantumTwoPiPlanckOverAtomicMass
  | feynmanFixedWallNormalComponentStationary
  | feynmanTwoFluidCurrentSplitIsArtificial
  | feynmanDiluteLowTemperatureExcitationScope
  | feynmanLambdaPointCriticalTheoryNotDerived
  | feynmanVortexfulFlowCalculationDeferred
  | feynmanHighVelocityCapillaryResistanceCanDampFlow
  | kosterlitzThoulessNearestNeighborPlanarXYHamiltonian
  | kosterlitzThoulessCompactSingleAnglePhase
  | kosterlitzThoulessIntegerClosedContourWinding
  | kosterlitzThoulessLocalIrrotationalityAwayFromCore
  | kosterlitzThoulessFiniteShortDistanceCoreCutoff
  | kosterlitzThoulessPositiveAndNegativeUnitVortices
  | kosterlitzThoulessGlobalNeutralityForFiniteEnergy
  | kosterlitzThoulessLowTemperatureNeutralBoundPairs
  | kosterlitzThoulessHighTemperatureFreeVortices
  | kosterlitzThoulessLogarithmicVortexEnergy
  | kosterlitzThoulessLogarithmicPairSeparationBarrier
  | kosterlitzThoulessPositiveTemperatureNoConventionalOrder
  | kosterlitzThoulessBoundPhaseTopologicalRigidity
  | kosterlitzThoulessThermodynamicLimitFlowMetastability
  | kosterlitzThoulessFiniteVolumeBarrierNotInfinite
  | kosterlitzThoulessNeutralFilmPeriodicBoundaryWinding
  | kosterlitzThoulessScreenedChargedFilmFiniteVortexEnergy
  | kosterlitzThoulessHeisenbergSecondAngleUnwindsTwist
  | kosterlitzThoulessMeanFieldScreeningApproximation
  | kosterlitzThoulessBareTransitionEstimateOnlyUpperBound
deriving DecidableEq, Repr

inductive PhysicalWindingScopeObligation where
  | sourceSpecificCirculationQuantum
  | localIrrotationalityAndCoreExclusion
  | noncontractibleContourTopology
  | neutralVortexPairRequirement
  | positiveTemperatureDimensionTwo
  | ordinaryLongRangeOrder
  | lowTemperatureTopologicalRigidity
  | highTemperatureFreeVortexFlow
  | absoluteFiniteVolumeMetastability
  | thermodynamicLimitMetastability
  | chargedSuperconductorApplicability
  | isotropicHeisenbergApplicability
  | feynmanLambdaTransitionDerivation
  | feynmanLiteralTwoFluidSpecies
  | exactUniversalTransitionTemperature
deriving DecidableEq, Repr

inductive PhysicalWindingScopeStatus where
  | heliumQuantumIsTwoPiPlanckOverAtomicMass
  | planarAngularQuantumIsTwoPi
  | irrotationalOnlyAwayFromExcludedCore
  | toroidalOrPeriodicContourIsNoncontractible
  | finiteEnergyRequiresGlobalVortexNeutrality
  | strictlyPositiveTemperatureTwoDimensionalScope
  | conventionalOrderAbsentAtPositiveTemperature
  | boundVortexPhaseRetainsTopologicalRigidity
  | freeVortexPhaseDestroysTopologicalRigidity
  | finiteSystemBarrierNotAbsolutelyInfinite
  | metastabilityAssertedInThermodynamicLimit
  | chargedFilmScreeningInvalidatesSameMechanism
  | heisenbergSecondAngleContinuouslyUnwinds
  | heliumLambdaTheoryExplicitlyUncontrolled
  | twoFluidSpeciesPartitionIsArtificial
  | bareEstimateIsUpperBoundNotExactTemperature
  | outsideSelectedSourceScope
deriving DecidableEq, Repr

inductive PhysicalWindingInterpretiveClaim where
  | feynmanMicroscopicallySeparateNormalAndSuperfluidParticles
  | feynmanDerivedLambdaCriticalTheory
  | feynmanFullyDerivedVortexfulFlow
  | kosterlitzThoulessExactUniversalCriticalTemperature
  | kosterlitzThoulessModernUniversalStiffnessJump
  | kosterlitzThoulessAbsoluteFiniteVolumeMetastability
  | chargedFilmHasTheSameUnbindingMechanism
  | heisenbergTwistDefinesSameTopologicalSector
deriving DecidableEq, Repr

inductive PhysicalWindingVolume where
  | finiteSmall
  | finiteLarge
deriving DecidableEq, Repr

inductive PhysicalWindingLimitDescription where
  | finiteSmallBoundVortexVolume
  | finiteLargeBoundVortexVolume
  | infiniteBoundVortexLimit
  | uncontrolledHotVortexLimit
deriving DecidableEq, Repr

inductive PhysicalWindingLimitProperty where
  | boundVortexTopologicalRigidity
  | absolutelyInfiniteWindingBarrier
  | conventionalSpontaneousMagnetization
deriving DecidableEq, Repr

def physicalWindingSourceBridgeAt :
    PhysicalWindingSource → PhysicalWindingSourceBridge → Prop
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanManyBodyGroundStatePhaseFactor => True
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanPhaseGradientDefinesBackgroundVelocity => True
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanLocallyIrrotationalBackgroundFlow => True
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanMultiplyConnectedToroidalRing => True
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanSingleValuedManyBodyWavefunction => True
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanIntegerPersistentRingWinding => True
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanCirculationQuantumTwoPiPlanckOverAtomicMass => True
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanFixedWallNormalComponentStationary => True
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanTwoFluidCurrentSplitIsArtificial => True
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanDiluteLowTemperatureExcitationScope => True
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanLambdaPointCriticalTheoryNotDerived => True
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanVortexfulFlowCalculationDeferred => True
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanHighVelocityCapillaryResistanceCanDampFlow => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessNearestNeighborPlanarXYHamiltonian => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessCompactSingleAnglePhase => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessIntegerClosedContourWinding => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessLocalIrrotationalityAwayFromCore => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessFiniteShortDistanceCoreCutoff => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessPositiveAndNegativeUnitVortices => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessGlobalNeutralityForFiniteEnergy => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessLowTemperatureNeutralBoundPairs => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessHighTemperatureFreeVortices => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessLogarithmicVortexEnergy => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessLogarithmicPairSeparationBarrier => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessPositiveTemperatureNoConventionalOrder => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessBoundPhaseTopologicalRigidity => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessThermodynamicLimitFlowMetastability => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessFiniteVolumeBarrierNotInfinite => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessNeutralFilmPeriodicBoundaryWinding => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessScreenedChargedFilmFiniteVortexEnergy => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessHeisenbergSecondAngleUnwindsTwist => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessMeanFieldScreeningApproximation => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessBareTransitionEstimateOnlyUpperBound => True
  | _, _ => False

def physicalWindingWithheldSourceBridgeAt
    (source : PhysicalWindingSource)
    (withheld bridge : PhysicalWindingSourceBridge) : Prop :=
  physicalWindingSourceBridgeAt source bridge ∧ bridge ≠ withheld

def physicalWindingDescriptionSourceAt :
    PhysicalWindingSource → PhysicalWindingDescription → Prop
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanNeutralHeliumToroidalRing => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessPlanarXYVortexGas => True
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessNeutralSuperfluidFilm => True
  | _, _ => False

def physicalWindingRegimeTemperatureValueAt : PhysicalWindingRegime → Real
  | .feynmanLowTemperatureSlowBackgroundFlow => 1
  | .kosterlitzThoulessColdBoundVortexPhase => 1
  | .kosterlitzThoulessHotFreeVortexPhase => 3
  | .kosterlitzThoulessThermodynamicMetastableLimit => 1
  | .screenedChargedFilmRegime => 1
  | .heisenbergContinuouslyUnwoundRegime => 1
  | .uncontrolledLambdaTransitionRegime => 2

def physicalWindingTransitionTemperatureValue : Real := 2

def physicalWindingDescriptionDimensionAt : PhysicalWindingDescription → Nat
  | .feynmanNeutralHeliumToroidalRing => 3
  | .kosterlitzThoulessPlanarXYVortexGas => 2
  | .kosterlitzThoulessNeutralSuperfluidFilm => 2
  | .screenedChargedSuperconductingFilm => 2
  | .isotropicHeisenbergTwoAnglePlane => 2
  | .simplyConnectedHeliumVessel => 3

def physicalWindingSourceDimensionAt : PhysicalWindingSource → Nat
  | .feynman1954ManyBodyNeutralHeliumRing => 3
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm => 2

def physicalWindingValidityAt :
    PhysicalWindingDescription → PhysicalWindingRegime → Prop
  | .feynmanNeutralHeliumToroidalRing,
      .feynmanLowTemperatureSlowBackgroundFlow => True
  | .kosterlitzThoulessPlanarXYVortexGas,
      .kosterlitzThoulessColdBoundVortexPhase => True
  | .kosterlitzThoulessPlanarXYVortexGas,
      .kosterlitzThoulessHotFreeVortexPhase => True
  | .kosterlitzThoulessNeutralSuperfluidFilm,
      .kosterlitzThoulessColdBoundVortexPhase => True
  | .kosterlitzThoulessNeutralSuperfluidFilm,
      .kosterlitzThoulessThermodynamicMetastableLimit => True
  | _, _ => False

def physicalWindingTopologySelectedAt :
    PhysicalWindingDescription → PhysicalWindingTopology →
      PhysicalWindingContour → Prop
  | .feynmanNeutralHeliumToroidalRing,
      .multiplyConnectedThreeDimensionalHeliumTorus,
        .feynmanToroidalNoncontractibleRing => True
  | .kosterlitzThoulessPlanarXYVortexGas,
      .puncturedTwoDimensionalPlanarSpinDomain,
        .kosterlitzThoulessPlanarPositiveVortexLoop => True
  | .kosterlitzThoulessNeutralSuperfluidFilm,
      .periodicTwoDimensionalNeutralFilm,
        .kosterlitzThoulessNeutralFilmPeriodicLoop => True
  | _, _, _ => False

def physicalWindingPhaseFieldSelectedAt :
    PhysicalWindingDescription → PhysicalWindingPhaseField → Prop
  | .feynmanNeutralHeliumToroidalRing,
      .feynmanManyBodyNeutralHeliumPhase =>
        physicalWindingSourceBridgeAt .feynman1954ManyBodyNeutralHeliumRing
          .feynmanManyBodyGroundStatePhaseFactor
  | .kosterlitzThoulessPlanarXYVortexGas,
      .kosterlitzThoulessCompactPlanarSpinAngle =>
        physicalWindingSourceBridgeAt
          .kosterlitzThouless1973PlanarVortexAndNeutralFilm
            .kosterlitzThoulessCompactSingleAnglePhase
  | .kosterlitzThoulessNeutralSuperfluidFilm,
      .kosterlitzThoulessLocalNeutralCondensatePhase =>
        physicalWindingSourceBridgeAt
          .kosterlitzThouless1973PlanarVortexAndNeutralFilm
            .kosterlitzThoulessNeutralFilmPeriodicBoundaryWinding
  | _, _ => False

def physicalWindingDefectSelectedAt :
    PhysicalWindingSource → PhysicalWindingDescription →
      PhysicalWindingDefect → Prop
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanNeutralHeliumToroidalRing,
        .feynmanPersistentToroidalFlowSector =>
          physicalWindingSourceBridgeAt .feynman1954ManyBodyNeutralHeliumRing
            .feynmanIntegerPersistentRingWinding
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessPlanarXYVortexGas,
        .kosterlitzThoulessPositiveUnitVortex =>
          physicalWindingSourceBridgeAt
            .kosterlitzThouless1973PlanarVortexAndNeutralFilm
              .kosterlitzThoulessPositiveAndNegativeUnitVortices
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessNeutralSuperfluidFilm,
        .neutralFilmPersistentFlowSector =>
          physicalWindingSourceBridgeAt
            .kosterlitzThouless1973PlanarVortexAndNeutralFilm
              .kosterlitzThoulessNeutralFilmPeriodicBoundaryWinding
  | _, _, _ => False

def physicalWindingCoreExcludedAt :
    PhysicalWindingDescription → PhysicalWindingCore →
      PhysicalWindingContour → Prop
  | .feynmanNeutralHeliumToroidalRing,
      .multiplyConnectedHeliumTorusHole,
        .feynmanToroidalNoncontractibleRing => True
  | .kosterlitzThoulessPlanarXYVortexGas,
      .excludedFinitePlanarVortexCore,
        .kosterlitzThoulessPlanarPositiveVortexLoop =>
          physicalWindingSourceBridgeAt
            .kosterlitzThouless1973PlanarVortexAndNeutralFilm
              .kosterlitzThoulessFiniteShortDistanceCoreCutoff
  | .kosterlitzThoulessNeutralSuperfluidFilm,
      .excludedFiniteNeutralFilmVortexCore,
        .kosterlitzThoulessNeutralFilmPeriodicLoop => True
  | _, _, _ => False

def physicalWindingDefectChargeAt : PhysicalWindingDefect → Int
  | .kosterlitzThoulessPositiveUnitVortex => 1
  | .kosterlitzThoulessNegativeUnitAntivortex => -1
  | .kosterlitzThoulessNeutralBoundVortexPair => 0
  | .kosterlitzThoulessFreeIsolatedVortex => 1
  | _ => 0

def physicalWindingNeutralPairAt :
    PhysicalWindingSource → PhysicalWindingDefect →
      PhysicalWindingDefect → Prop
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .kosterlitzThoulessPositiveUnitVortex,
        .kosterlitzThoulessNegativeUnitAntivortex =>
          physicalWindingSourceBridgeAt
            .kosterlitzThouless1973PlanarVortexAndNeutralFilm
              .kosterlitzThoulessGlobalNeutralityForFiniteEnergy
  | _, _, _ => False

def physicalWindingRigidityAt :
    PhysicalWindingDescription → PhysicalWindingRegime → Prop
  | .feynmanNeutralHeliumToroidalRing,
      .feynmanLowTemperatureSlowBackgroundFlow => True
  | .kosterlitzThoulessPlanarXYVortexGas,
      .kosterlitzThoulessColdBoundVortexPhase => True
  | .kosterlitzThoulessNeutralSuperfluidFilm,
      .kosterlitzThoulessColdBoundVortexPhase => True
  | .kosterlitzThoulessNeutralSuperfluidFilm,
      .kosterlitzThoulessThermodynamicMetastableLimit => True
  | _, _ => False

def physicalWindingConventionalLongRangeOrderAt :
    PhysicalWindingDescription → PhysicalWindingRegime → Prop
  | .feynmanNeutralHeliumToroidalRing,
      .feynmanLowTemperatureSlowBackgroundFlow => True
  | _, _ => False

def physicalWindingSourceCirculationQuantumAt : PhysicalWindingSource → Real
  | .feynman1954ManyBodyNeutralHeliumRing => 2 * Real.pi * 1 / 2
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm => 2 * Real.pi

def physicalWindingScopeStatusAt :
    PhysicalWindingSource → PhysicalWindingScopeObligation →
      PhysicalWindingScopeStatus
  | .feynman1954ManyBodyNeutralHeliumRing,
      .sourceSpecificCirculationQuantum =>
        .heliumQuantumIsTwoPiPlanckOverAtomicMass
  | .feynman1954ManyBodyNeutralHeliumRing,
      .localIrrotationalityAndCoreExclusion =>
        .irrotationalOnlyAwayFromExcludedCore
  | .feynman1954ManyBodyNeutralHeliumRing,
      .noncontractibleContourTopology =>
        .toroidalOrPeriodicContourIsNoncontractible
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanLambdaTransitionDerivation =>
        .heliumLambdaTheoryExplicitlyUncontrolled
  | .feynman1954ManyBodyNeutralHeliumRing,
      .feynmanLiteralTwoFluidSpecies =>
        .twoFluidSpeciesPartitionIsArtificial
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .sourceSpecificCirculationQuantum => .planarAngularQuantumIsTwoPi
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .localIrrotationalityAndCoreExclusion =>
        .irrotationalOnlyAwayFromExcludedCore
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .neutralVortexPairRequirement =>
        .finiteEnergyRequiresGlobalVortexNeutrality
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .positiveTemperatureDimensionTwo =>
        .strictlyPositiveTemperatureTwoDimensionalScope
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .ordinaryLongRangeOrder =>
        .conventionalOrderAbsentAtPositiveTemperature
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .lowTemperatureTopologicalRigidity =>
        .boundVortexPhaseRetainsTopologicalRigidity
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .highTemperatureFreeVortexFlow =>
        .freeVortexPhaseDestroysTopologicalRigidity
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .absoluteFiniteVolumeMetastability =>
        .finiteSystemBarrierNotAbsolutelyInfinite
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .thermodynamicLimitMetastability =>
        .metastabilityAssertedInThermodynamicLimit
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .chargedSuperconductorApplicability =>
        .chargedFilmScreeningInvalidatesSameMechanism
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .isotropicHeisenbergApplicability =>
        .heisenbergSecondAngleContinuouslyUnwinds
  | .kosterlitzThouless1973PlanarVortexAndNeutralFilm,
      .exactUniversalTransitionTemperature =>
        .bareEstimateIsUpperBoundNotExactTemperature
  | _, _ => .outsideSelectedSourceScope

def physicalWindingInterpretationPossibility :
    PossibilityStatusContext PhysicalWindingInterpretiveClaim
      PhysicalWindingSource where
  consideredPossibleAt
    | .feynmanDerivedLambdaCriticalTheory,
        .feynman1954ManyBodyNeutralHeliumRing => True
    | .feynmanFullyDerivedVortexfulFlow,
        .feynman1954ManyBodyNeutralHeliumRing => True
    | .kosterlitzThoulessExactUniversalCriticalTemperature,
        .kosterlitzThouless1973PlanarVortexAndNeutralFilm => True
    | .kosterlitzThoulessModernUniversalStiffnessJump,
        .kosterlitzThouless1973PlanarVortexAndNeutralFilm => True
    | .kosterlitzThoulessAbsoluteFiniteVolumeMetastability,
        .kosterlitzThouless1973PlanarVortexAndNeutralFilm => True
    | _, _ => False

def physicalWindingInterpretationEstablishment :
    EstablishmentStatusContext PhysicalWindingInterpretiveClaim
      PhysicalWindingSource where
  establishedAt := fun _ _ => False

def physicalWindingFiniteDescriptionAt :
    PhysicalWindingVolume → PhysicalWindingLimitDescription
  | .finiteSmall => .finiteSmallBoundVortexVolume
  | .finiteLarge => .finiteLargeBoundVortexVolume

def physicalWindingThermodynamicContext :
    FiniteVolumeLimitContext
      PhysicalWindingVolume PhysicalWindingLimitDescription
        PhysicalWindingLimitProperty where
  finiteDescription := physicalWindingFiniteDescriptionAt
  limitingDescription := .infiniteBoundVortexLimit
  volumeAdmissible := fun _ => True
  finiteFamilyAdmissibleFor := fun family property =>
    family .finiteSmall = .finiteSmallBoundVortexVolume ∧
      family .finiteLarge = .finiteLargeBoundVortexVolume ∧
        property = .boundVortexTopologicalRigidity
  finiteHasPropertyAt := fun description property =>
    (description = .finiteSmallBoundVortexVolume ∨
      description = .finiteLargeBoundVortexVolume) ∧
        property = .boundVortexTopologicalRigidity
  limitHasPropertyAt := fun description property =>
    description = .infiniteBoundVortexLimit ∧
      (property = .boundVortexTopologicalRigidity ∨
        property = .absolutelyInfiniteWindingBarrier)
  uniformInVolume := fun family property =>
    family .finiteSmall = .finiteSmallBoundVortexVolume ∧
      family .finiteLarge = .finiteLargeBoundVortexVolume ∧
        property = .boundVortexTopologicalRigidity
  thermodynamicLimitOf := fun description family =>
    description = .infiniteBoundVortexLimit ∧
      family .finiteSmall = .finiteSmallBoundVortexVolume ∧
        family .finiteLarge = .finiteLargeBoundVortexVolume

def PhysicalSourcePhaseWindingAt
    (source : PhysicalWindingSource)
    (context :
      PhaseWindingCirculationContext
        PhysicalWindingDescription PhysicalWindingRegime
          PhysicalWindingContour)
    (topology : PhysicalWindingTopology)
    (phase : PhysicalWindingPhaseField)
    (defect : PhysicalWindingDefect)
    (core : PhysicalWindingCore) : Prop :=
  context.NonvacuousPhaseWindingCirculationAt ∧
    physicalWindingDescriptionSourceAt source context.selectedDescription ∧
      physicalWindingTopologySelectedAt
          context.selectedDescription topology context.selectedContour ∧
        physicalWindingPhaseFieldSelectedAt
            context.selectedDescription phase ∧
          physicalWindingDefectSelectedAt
              source context.selectedDescription defect ∧
            physicalWindingCoreExcludedAt
                context.selectedDescription core context.selectedContour ∧
              physicalWindingDescriptionDimensionAt
                  context.selectedDescription =
                physicalWindingSourceDimensionAt source ∧
                0 < physicalWindingRegimeTemperatureValueAt
                      context.selectedRegime ∧
                  context.circulationQuantum =
                    physicalWindingSourceCirculationQuantumAt source

noncomputable def physicalFeynmanToroidalRingContext :
    PhaseWindingCirculationContext
      PhysicalWindingDescription PhysicalWindingRegime
        PhysicalWindingContour where
  selectedDescription := .feynmanNeutralHeliumToroidalRing
  selectedRegime := .feynmanLowTemperatureSlowBackgroundFlow
  selectedContour := .feynmanToroidalNoncontractibleRing
  phaseIncrement := 2 * Real.pi
  winding := 1
  circulationQuantum := Real.pi
  circulation := Real.pi
  localVorticity := 0
  validity := ⟨physicalWindingValidityAt⟩

noncomputable def physicalKosterlitzPlanarVortexContext :
    PhaseWindingCirculationContext
      PhysicalWindingDescription PhysicalWindingRegime
        PhysicalWindingContour where
  selectedDescription := .kosterlitzThoulessPlanarXYVortexGas
  selectedRegime := .kosterlitzThoulessColdBoundVortexPhase
  selectedContour := .kosterlitzThoulessPlanarPositiveVortexLoop
  phaseIncrement := 2 * Real.pi
  winding := 1
  circulationQuantum := 2 * Real.pi
  circulation := 2 * Real.pi
  localVorticity := 0
  validity := ⟨physicalWindingValidityAt⟩

noncomputable def physicalKosterlitzNeutralFilmContext :
    PhaseWindingCirculationContext
      PhysicalWindingDescription PhysicalWindingRegime
        PhysicalWindingContour where
  selectedDescription := .kosterlitzThoulessNeutralSuperfluidFilm
  selectedRegime := .kosterlitzThoulessThermodynamicMetastableLimit
  selectedContour := .kosterlitzThoulessNeutralFilmPeriodicLoop
  phaseIncrement := 2 * Real.pi
  winding := 1
  circulationQuantum := 2 * Real.pi
  circulation := 2 * Real.pi
  localVorticity := 0
  validity := ⟨physicalWindingValidityAt⟩

noncomputable def physicalFeynmanWithoutNoncontractibleContour :=
  { physicalFeynmanToroidalRingContext with
    selectedContour := PhysicalWindingContour.simplyConnectedContractibleLoop }

noncomputable def physicalFeynmanWithPlanarVortexSubstitution :=
  { physicalFeynmanToroidalRingContext with
    selectedDescription :=
      PhysicalWindingDescription.kosterlitzThoulessPlanarXYVortexGas }

noncomputable def physicalFeynmanWithPlanarAngularQuantum :=
  { physicalFeynmanToroidalRingContext with
    circulationQuantum := 2 * Real.pi
    circulation := 2 * Real.pi }

noncomputable def physicalFeynmanWithoutPhaseFlow :=
  { physicalFeynmanToroidalRingContext with circulation := 0 }

noncomputable def physicalFeynmanZeroWindingSector :=
  { physicalFeynmanToroidalRingContext with
    phaseIncrement := 0
    winding := 0
    circulation := 0 }

noncomputable def physicalKosterlitzCoreCrossingContour :=
  { physicalKosterlitzPlanarVortexContext with
    selectedContour := PhysicalWindingContour.vortexCoreCrossingLoop }

noncomputable def physicalKosterlitzChargedFilmSubstitution :=
  { physicalKosterlitzPlanarVortexContext with
    selectedDescription :=
      PhysicalWindingDescription.screenedChargedSuperconductingFilm
    selectedRegime := PhysicalWindingRegime.screenedChargedFilmRegime }

noncomputable def physicalKosterlitzHeisenbergSubstitution :=
  { physicalKosterlitzPlanarVortexContext with
    selectedDescription :=
      PhysicalWindingDescription.isotropicHeisenbergTwoAnglePlane
    selectedRegime :=
      PhysicalWindingRegime.heisenbergContinuouslyUnwoundRegime }

noncomputable def physicalKosterlitzHeliumQuantumSubstitution :=
  { physicalKosterlitzPlanarVortexContext with
    circulationQuantum := Real.pi
    circulation := Real.pi }

noncomputable def physicalKosterlitzZeroWindingSector :=
  { physicalKosterlitzPlanarVortexContext with
    phaseIncrement := 0
    winding := 0
    circulation := 0 }

noncomputable def physicalKosterlitzHotFreeVortexContext :=
  { physicalKosterlitzPlanarVortexContext with
    selectedRegime := PhysicalWindingRegime.kosterlitzThoulessHotFreeVortexPhase }

theorem physical_feynman_toroidal_phase_winding_is_nonvacuous :
    PhysicalSourcePhaseWindingAt
      .feynman1954ManyBodyNeutralHeliumRing
        physicalFeynmanToroidalRingContext
          .multiplyConnectedThreeDimensionalHeliumTorus
            .feynmanManyBodyNeutralHeliumPhase
              .feynmanPersistentToroidalFlowSector
                .multiplyConnectedHeliumTorusHole := by
  norm_num [PhysicalSourcePhaseWindingAt,
    NonvacuousPhaseWindingCirculationAt,
    ScopedPhaseWindingCirculationAt, PhaseWindingDomainAt,
    IntegerPhaseWindingAt, PhaseFlowRelationAt, LocallyIrrotationalAt,
    physicalFeynmanToroidalRingContext, physicalWindingValidityAt,
    physicalWindingDescriptionSourceAt, physicalWindingTopologySelectedAt,
    physicalWindingPhaseFieldSelectedAt, physicalWindingDefectSelectedAt,
    physicalWindingCoreExcludedAt, physicalWindingDescriptionDimensionAt,
    physicalWindingSourceDimensionAt,
    physicalWindingRegimeTemperatureValueAt,
    physicalWindingSourceCirculationQuantumAt,
    physicalWindingSourceBridgeAt, Real.pi_ne_zero, Real.pi_pos]

theorem physical_kosterlitz_planar_vortex_winding_is_nonvacuous :
    PhysicalSourcePhaseWindingAt
      .kosterlitzThouless1973PlanarVortexAndNeutralFilm
        physicalKosterlitzPlanarVortexContext
          .puncturedTwoDimensionalPlanarSpinDomain
            .kosterlitzThoulessCompactPlanarSpinAngle
              .kosterlitzThoulessPositiveUnitVortex
                .excludedFinitePlanarVortexCore := by
  norm_num [PhysicalSourcePhaseWindingAt,
    NonvacuousPhaseWindingCirculationAt,
    ScopedPhaseWindingCirculationAt, PhaseWindingDomainAt,
    IntegerPhaseWindingAt, PhaseFlowRelationAt, LocallyIrrotationalAt,
    physicalKosterlitzPlanarVortexContext, physicalWindingValidityAt,
    physicalWindingDescriptionSourceAt, physicalWindingTopologySelectedAt,
    physicalWindingPhaseFieldSelectedAt, physicalWindingDefectSelectedAt,
    physicalWindingCoreExcludedAt, physicalWindingDescriptionDimensionAt,
    physicalWindingSourceDimensionAt,
    physicalWindingRegimeTemperatureValueAt,
    physicalWindingSourceCirculationQuantumAt,
    physicalWindingSourceBridgeAt, Real.pi_ne_zero, Real.pi_pos]

theorem physical_kosterlitz_neutral_film_winding_is_nonvacuous :
    PhysicalSourcePhaseWindingAt
      .kosterlitzThouless1973PlanarVortexAndNeutralFilm
        physicalKosterlitzNeutralFilmContext
          .periodicTwoDimensionalNeutralFilm
            .kosterlitzThoulessLocalNeutralCondensatePhase
              .neutralFilmPersistentFlowSector
                .excludedFiniteNeutralFilmVortexCore := by
  norm_num [PhysicalSourcePhaseWindingAt,
    NonvacuousPhaseWindingCirculationAt,
    ScopedPhaseWindingCirculationAt, PhaseWindingDomainAt,
    IntegerPhaseWindingAt, PhaseFlowRelationAt, LocallyIrrotationalAt,
    physicalKosterlitzNeutralFilmContext, physicalWindingValidityAt,
    physicalWindingDescriptionSourceAt, physicalWindingTopologySelectedAt,
    physicalWindingPhaseFieldSelectedAt, physicalWindingDefectSelectedAt,
    physicalWindingCoreExcludedAt, physicalWindingDescriptionDimensionAt,
    physicalWindingSourceDimensionAt,
    physicalWindingRegimeTemperatureValueAt,
    physicalWindingSourceCirculationQuantumAt,
    physicalWindingSourceBridgeAt, Real.pi_ne_zero, Real.pi_pos]

theorem helium_and_planar_winding_quanta_are_physically_distinct :
    physicalFeynmanToroidalRingContext.circulationQuantum = Real.pi ∧
      physicalKosterlitzPlanarVortexContext.circulationQuantum =
          2 * Real.pi ∧
        physicalFeynmanToroidalRingContext.circulation = Real.pi ∧
          physicalKosterlitzPlanarVortexContext.circulation =
              2 * Real.pi ∧
            physicalFeynmanToroidalRingContext.circulationQuantum ≠
              physicalKosterlitzPlanarVortexContext.circulationQuantum := by
  norm_num [physicalFeynmanToroidalRingContext,
    physicalKosterlitzPlanarVortexContext, Real.pi_ne_zero]

theorem planar_bound_vortices_retain_rigidity_without_conventional_order :
    physicalWindingRigidityAt
          .kosterlitzThoulessPlanarXYVortexGas
            .kosterlitzThoulessColdBoundVortexPhase ∧
      ¬physicalWindingConventionalLongRangeOrderAt
          .kosterlitzThoulessPlanarXYVortexGas
            .kosterlitzThoulessColdBoundVortexPhase ∧
        ¬physicalWindingRigidityAt
            .kosterlitzThoulessPlanarXYVortexGas
              .kosterlitzThoulessHotFreeVortexPhase ∧
          physicalWindingRegimeTemperatureValueAt
              .kosterlitzThoulessColdBoundVortexPhase <
            physicalWindingTransitionTemperatureValue ∧
            physicalWindingTransitionTemperatureValue <
              physicalWindingRegimeTemperatureValueAt
                .kosterlitzThoulessHotFreeVortexPhase := by
  norm_num [physicalWindingRigidityAt,
    physicalWindingConventionalLongRangeOrderAt,
    physicalWindingRegimeTemperatureValueAt,
    physicalWindingTransitionTemperatureValue]

theorem finite_vortex_rigidity_transfers_but_absolute_metastability_is_only_limiting :
    physicalWindingThermodynamicContext.EstablishedThermodynamicPropertyAt
          .boundVortexTopologicalRigidity ∧
      physicalWindingThermodynamicContext.limitHasPropertyAt
          physicalWindingThermodynamicContext.limitingDescription
            .absolutelyInfiniteWindingBarrier ∧
        ¬physicalWindingThermodynamicContext.finiteHasPropertyAt
            (physicalWindingThermodynamicContext.finiteDescription
              .finiteLarge)
            .absolutelyInfiniteWindingBarrier ∧
          ¬physicalWindingThermodynamicContext.EstablishedThermodynamicPropertyAt
              .absolutelyInfiniteWindingBarrier ∧
            ¬physicalWindingThermodynamicContext.limitHasPropertyAt
                physicalWindingThermodynamicContext.limitingDescription
                  .conventionalSpontaneousMagnetization := by
  constructor
  · refine ⟨?_, ?_⟩
    · refine ⟨⟨.finiteSmall, trivial⟩, ?_, ?_, ?_, ?_⟩
      · simp [physicalWindingThermodynamicContext,
          physicalWindingFiniteDescriptionAt]
      · intro volume _admissible
        cases volume <;>
          simp [physicalWindingThermodynamicContext,
            physicalWindingFiniteDescriptionAt]
      · simp [physicalWindingThermodynamicContext,
          physicalWindingFiniteDescriptionAt]
      · simp [physicalWindingThermodynamicContext,
          physicalWindingFiniteDescriptionAt]
    · simp [physicalWindingThermodynamicContext]
  · simp [physicalWindingThermodynamicContext,
      physicalWindingFiniteDescriptionAt,
      FiniteVolumeLimitContext.EstablishedThermodynamicPropertyAt,
      FiniteVolumeLimitContext.ThermodynamicTransferSetupAt]

theorem feynman_and_kosterlitz_source_limitations_remain_epistemically_open :
    physicalWindingInterpretationPossibility.TentativeAt
          physicalWindingInterpretationEstablishment
            .feynmanDerivedLambdaCriticalTheory
              .feynman1954ManyBodyNeutralHeliumRing ∧
      physicalWindingInterpretationPossibility.TentativeAt
          physicalWindingInterpretationEstablishment
            .feynmanFullyDerivedVortexfulFlow
              .feynman1954ManyBodyNeutralHeliumRing ∧
        physicalWindingInterpretationPossibility.TentativeAt
          physicalWindingInterpretationEstablishment
            .kosterlitzThoulessExactUniversalCriticalTemperature
              .kosterlitzThouless1973PlanarVortexAndNeutralFilm ∧
          physicalWindingInterpretationPossibility.TentativeAt
            physicalWindingInterpretationEstablishment
              .kosterlitzThoulessModernUniversalStiffnessJump
                .kosterlitzThouless1973PlanarVortexAndNeutralFilm ∧
            physicalWindingInterpretationPossibility.TentativeAt
              physicalWindingInterpretationEstablishment
                .kosterlitzThoulessAbsoluteFiniteVolumeMetastability
                  .kosterlitzThouless1973PlanarVortexAndNeutralFilm := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalWindingInterpretationPossibility,
    physicalWindingInterpretationEstablishment]

theorem phase_winding_distinguishes_helium_tori_planar_vortices_film_topology_quanta_and_thermodynamic_scope :
    physicalFeynmanToroidalRingContext.selectedDescription ≠
        physicalKosterlitzPlanarVortexContext.selectedDescription ∧
      physicalFeynmanToroidalRingContext.selectedRegime ≠
          physicalKosterlitzPlanarVortexContext.selectedRegime ∧
        physicalFeynmanToroidalRingContext.selectedContour ≠
            physicalKosterlitzPlanarVortexContext.selectedContour ∧
          physicalKosterlitzPlanarVortexContext.selectedDescription ≠
              physicalKosterlitzNeutralFilmContext.selectedDescription ∧
            physicalKosterlitzPlanarVortexContext.selectedContour ≠
                physicalKosterlitzNeutralFilmContext.selectedContour ∧
              physicalWindingDescriptionDimensionAt
                  .feynmanNeutralHeliumToroidalRing = 3 ∧
                physicalWindingDescriptionDimensionAt
                    .kosterlitzThoulessPlanarXYVortexGas = 2 ∧
                  physicalWindingDescriptionDimensionAt
                      .kosterlitzThoulessNeutralSuperfluidFilm = 2 ∧
                    physicalFeynmanToroidalRingContext.winding = 1 ∧
                      physicalKosterlitzPlanarVortexContext.winding = 1 ∧
                        physicalWindingDefectChargeAt
                            .kosterlitzThoulessPositiveUnitVortex = 1 ∧
                          physicalWindingDefectChargeAt
                              .kosterlitzThoulessNegativeUnitAntivortex = -1 ∧
                            physicalWindingDefectChargeAt
                                  .kosterlitzThoulessPositiveUnitVortex +
                                physicalWindingDefectChargeAt
                                  .kosterlitzThoulessNegativeUnitAntivortex = 0 ∧
                              physicalWindingNeutralPairAt
                                  .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                    .kosterlitzThoulessPositiveUnitVortex
                                      .kosterlitzThoulessNegativeUnitAntivortex ∧
                                physicalFeynmanToroidalRingContext.circulationQuantum =
                                    Real.pi ∧
                                  physicalKosterlitzPlanarVortexContext.circulationQuantum =
                                      2 * Real.pi ∧
                                    physicalFeynmanToroidalRingContext.circulationQuantum ≠
                                      physicalKosterlitzPlanarVortexContext.circulationQuantum ∧
                                      physicalWindingSourceBridgeAt
                                          .feynman1954ManyBodyNeutralHeliumRing
                                            .feynmanManyBodyGroundStatePhaseFactor ∧
                                        physicalWindingSourceBridgeAt
                                            .feynman1954ManyBodyNeutralHeliumRing
                                              .feynmanTwoFluidCurrentSplitIsArtificial ∧
                                          ¬physicalWindingSourceBridgeAt
                                              .feynman1954ManyBodyNeutralHeliumRing
                                                .kosterlitzThoulessFiniteShortDistanceCoreCutoff ∧
                                            physicalWindingSourceBridgeAt
                                                .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                  .kosterlitzThoulessGlobalNeutralityForFiniteEnergy ∧
                                              physicalWindingSourceBridgeAt
                                                  .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                    .kosterlitzThoulessLogarithmicPairSeparationBarrier ∧
                                                physicalWindingSourceBridgeAt
                                                    .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                      .kosterlitzThoulessScreenedChargedFilmFiniteVortexEnergy ∧
                                                  physicalWindingSourceBridgeAt
                                                      .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                        .kosterlitzThoulessHeisenbergSecondAngleUnwindsTwist ∧
                                                    ¬physicalWindingSourceBridgeAt
                                                        .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                          .feynmanManyBodyGroundStatePhaseFactor ∧
                                                      physicalWindingRigidityAt
                                                          .kosterlitzThoulessPlanarXYVortexGas
                                                            .kosterlitzThoulessColdBoundVortexPhase ∧
                                                        ¬physicalWindingRigidityAt
                                                            .kosterlitzThoulessPlanarXYVortexGas
                                                              .kosterlitzThoulessHotFreeVortexPhase ∧
                                                          ¬physicalWindingConventionalLongRangeOrderAt
                                                              .kosterlitzThoulessPlanarXYVortexGas
                                                                .kosterlitzThoulessColdBoundVortexPhase ∧
                                                            physicalWindingScopeStatusAt
                                                                .feynman1954ManyBodyNeutralHeliumRing
                                                                  .feynmanLiteralTwoFluidSpecies =
                                                                    .twoFluidSpeciesPartitionIsArtificial ∧
                                                              physicalWindingScopeStatusAt
                                                                  .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                                    .absoluteFiniteVolumeMetastability =
                                                                      .finiteSystemBarrierNotAbsolutelyInfinite ∧
                                                                physicalWindingScopeStatusAt
                                                                    .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                                      .chargedSuperconductorApplicability =
                                                                        .chargedFilmScreeningInvalidatesSameMechanism ∧
                                                                  physicalWindingScopeStatusAt
                                                                      .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                                        .isotropicHeisenbergApplicability =
                                                                          .heisenbergSecondAngleContinuouslyUnwinds ∧
                                                                    physicalWindingInterpretationPossibility.TentativeAt
                                                                        physicalWindingInterpretationEstablishment
                                                                          .feynmanDerivedLambdaCriticalTheory
                                                                            .feynman1954ManyBodyNeutralHeliumRing ∧
                                                                      physicalWindingInterpretationPossibility.TentativeAt
                                                                          physicalWindingInterpretationEstablishment
                                                                            .kosterlitzThoulessModernUniversalStiffnessJump
                                                                              .kosterlitzThouless1973PlanarVortexAndNeutralFilm ∧
                                                                        ¬PhysicalSourcePhaseWindingAt
                                                                            .feynman1954ManyBodyNeutralHeliumRing
                                                                              physicalFeynmanWithoutNoncontractibleContour
                                                                                .multiplyConnectedThreeDimensionalHeliumTorus
                                                                                  .feynmanManyBodyNeutralHeliumPhase
                                                                                    .feynmanPersistentToroidalFlowSector
                                                                                      .multiplyConnectedHeliumTorusHole ∧
                                                                          ¬PhysicalSourcePhaseWindingAt
                                                                              .feynman1954ManyBodyNeutralHeliumRing
                                                                                physicalFeynmanWithPlanarVortexSubstitution
                                                                                  .multiplyConnectedThreeDimensionalHeliumTorus
                                                                                    .feynmanManyBodyNeutralHeliumPhase
                                                                                      .feynmanPersistentToroidalFlowSector
                                                                                        .multiplyConnectedHeliumTorusHole ∧
                                                                            ¬PhysicalSourcePhaseWindingAt
                                                                                .feynman1954ManyBodyNeutralHeliumRing
                                                                                  physicalFeynmanWithPlanarAngularQuantum
                                                                                    .multiplyConnectedThreeDimensionalHeliumTorus
                                                                                      .feynmanManyBodyNeutralHeliumPhase
                                                                                        .feynmanPersistentToroidalFlowSector
                                                                                          .multiplyConnectedHeliumTorusHole ∧
                                                                              ¬PhysicalSourcePhaseWindingAt
                                                                                  .feynman1954ManyBodyNeutralHeliumRing
                                                                                    physicalFeynmanWithoutPhaseFlow
                                                                                      .multiplyConnectedThreeDimensionalHeliumTorus
                                                                                        .feynmanManyBodyNeutralHeliumPhase
                                                                                          .feynmanPersistentToroidalFlowSector
                                                                                            .multiplyConnectedHeliumTorusHole ∧
                                                                                ¬PhysicalSourcePhaseWindingAt
                                                                                    .feynman1954ManyBodyNeutralHeliumRing
                                                                                      physicalFeynmanZeroWindingSector
                                                                                        .multiplyConnectedThreeDimensionalHeliumTorus
                                                                                          .feynmanManyBodyNeutralHeliumPhase
                                                                                            .feynmanPersistentToroidalFlowSector
                                                                                              .multiplyConnectedHeliumTorusHole ∧
                                                                                  ¬PhysicalSourcePhaseWindingAt
                                                                                      .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                                                        physicalKosterlitzCoreCrossingContour
                                                                                          .puncturedTwoDimensionalPlanarSpinDomain
                                                                                            .kosterlitzThoulessCompactPlanarSpinAngle
                                                                                              .kosterlitzThoulessPositiveUnitVortex
                                                                                                .excludedFinitePlanarVortexCore ∧
                                                                                    ¬PhysicalSourcePhaseWindingAt
                                                                                        .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                                                          physicalKosterlitzPlanarVortexContext
                                                                                            .puncturedTwoDimensionalPlanarSpinDomain
                                                                                              .kosterlitzThoulessCompactPlanarSpinAngle
                                                                                                .kosterlitzThoulessFreeIsolatedVortex
                                                                                                  .excludedFinitePlanarVortexCore ∧
                                                                                      ¬PhysicalSourcePhaseWindingAt
                                                                                          .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                                                            physicalKosterlitzChargedFilmSubstitution
                                                                                              .puncturedTwoDimensionalPlanarSpinDomain
                                                                                                .chargedGaugeCoupledOrderParameter
                                                                                                  .screenedChargedFiniteEnergyFluxLine
                                                                                                    .finitePenetrationDepthFluxCore ∧
                                                                                        ¬PhysicalSourcePhaseWindingAt
                                                                                            .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                                                              physicalKosterlitzHeisenbergSubstitution
                                                                                                .continuouslyUnwoundTwoAngleSphere
                                                                                                  .heisenbergTwoAngleMagnetizationTexture
                                                                                                    .continuouslyUnwoundHeisenbergTexture
                                                                                                      .excludedFinitePlanarVortexCore ∧
                                                                                          ¬PhysicalSourcePhaseWindingAt
                                                                                              .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                                                                physicalKosterlitzHeliumQuantumSubstitution
                                                                                                  .puncturedTwoDimensionalPlanarSpinDomain
                                                                                                    .kosterlitzThoulessCompactPlanarSpinAngle
                                                                                                      .kosterlitzThoulessPositiveUnitVortex
                                                                                                        .excludedFinitePlanarVortexCore ∧
                                                                                            ¬PhysicalSourcePhaseWindingAt
                                                                                                .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                                                                  physicalKosterlitzZeroWindingSector
                                                                                                    .puncturedTwoDimensionalPlanarSpinDomain
                                                                                                      .kosterlitzThoulessCompactPlanarSpinAngle
                                                                                                        .kosterlitzThoulessPositiveUnitVortex
                                                                                                          .excludedFinitePlanarVortexCore ∧
                                                                                              PhysicalSourcePhaseWindingAt
                                                                                                  .feynman1954ManyBodyNeutralHeliumRing
                                                                                                    physicalFeynmanToroidalRingContext
                                                                                                      .multiplyConnectedThreeDimensionalHeliumTorus
                                                                                                        .feynmanManyBodyNeutralHeliumPhase
                                                                                                          .feynmanPersistentToroidalFlowSector
                                                                                                            .multiplyConnectedHeliumTorusHole ∧
                                                                                                PhysicalSourcePhaseWindingAt
                                                                                                    .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                                                                      physicalKosterlitzPlanarVortexContext
                                                                                                        .puncturedTwoDimensionalPlanarSpinDomain
                                                                                                          .kosterlitzThoulessCompactPlanarSpinAngle
                                                                                                            .kosterlitzThoulessPositiveUnitVortex
                                                                                                              .excludedFinitePlanarVortexCore ∧
                                                                                                  PhysicalSourcePhaseWindingAt
                                                                                                      .kosterlitzThouless1973PlanarVortexAndNeutralFilm
                                                                                                        physicalKosterlitzNeutralFilmContext
                                                                                                          .periodicTwoDimensionalNeutralFilm
                                                                                                            .kosterlitzThoulessLocalNeutralCondensatePhase
                                                                                                              .neutralFilmPersistentFlowSector
                                                                                                                .excludedFiniteNeutralFilmVortexCore := by
  norm_num [PhysicalSourcePhaseWindingAt,
    NonvacuousPhaseWindingCirculationAt,
    ScopedPhaseWindingCirculationAt, PhaseWindingDomainAt,
    IntegerPhaseWindingAt, PhaseFlowRelationAt, LocallyIrrotationalAt,
    physicalFeynmanToroidalRingContext,
    physicalKosterlitzPlanarVortexContext,
    physicalKosterlitzNeutralFilmContext,
    physicalFeynmanWithoutNoncontractibleContour,
    physicalFeynmanWithPlanarVortexSubstitution,
    physicalFeynmanWithPlanarAngularQuantum,
    physicalFeynmanWithoutPhaseFlow,
    physicalFeynmanZeroWindingSector,
    physicalKosterlitzCoreCrossingContour,
    physicalKosterlitzChargedFilmSubstitution,
    physicalKosterlitzHeisenbergSubstitution,
    physicalKosterlitzHeliumQuantumSubstitution,
    physicalKosterlitzZeroWindingSector,
    physicalWindingValidityAt,
    physicalWindingDescriptionSourceAt,
    physicalWindingTopologySelectedAt,
    physicalWindingPhaseFieldSelectedAt,
    physicalWindingDefectSelectedAt,
    physicalWindingCoreExcludedAt,
    physicalWindingDescriptionDimensionAt,
    physicalWindingSourceDimensionAt,
    physicalWindingRegimeTemperatureValueAt,
    physicalWindingSourceCirculationQuantumAt,
    physicalWindingSourceBridgeAt,
    physicalWindingDefectChargeAt,
    physicalWindingNeutralPairAt,
    physicalWindingRigidityAt,
    physicalWindingConventionalLongRangeOrderAt,
    physicalWindingScopeStatusAt,
    PossibilityStatusContext.TentativeAt,
    physicalWindingInterpretationPossibility,
    physicalWindingInterpretationEstablishment,
    Real.pi_ne_zero, Real.pi_pos]
  simp
  exact ne_of_lt Real.pi_pos

end Countermodels

end PhaseWindingCirculationContext

end

end PhysicsLogic.Framework
