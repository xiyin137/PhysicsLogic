import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Paradigm.ThermodynamicLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum

/-!
# Correlation-Decay Channels

The original Kosterlitz-Thouless planar-spin analysis and the
Hastings-Koma spectral-gap analysis independently use the same narrow
large-distance step. A specified correlation channel has a nonnegative
readout bounded, beyond a selected separation, by either an algebraically
or exponentially decreasing envelope. A positive exponent or rate then
suppresses that channel in the large-distance limit.

The channel is intentionally explicit. Kosterlitz-Thouless applies the
algebraic statement to a spin-wave factor and needs a separate factorization
bridge for the full correlation. Hastings-Koma applies its bounds to the
ground-sector-corrected bosonic correlation and does not thereby establish
decay of the unsubtracted correlation. Microscopic dynamics, correlation
construction, and those interpretation bridges remain paper-local.
-/

set_option autoImplicit false

open Filter Topology

namespace PhysicsLogic.Framework

open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ThermodynamicLimit

noncomputable section

universe uDescription uRegime uChannel uDerivation

/--
The two genuinely different envelope routes kept by the shared channel
contract. This tag selects a proof obligation; it does not identify
algebraic and exponential decay.
-/
inductive CorrelationDecayEnvelopeKind where
  | algebraic
  | exponential
deriving DecidableEq, Repr

/--
Proof-free physical data selected by one correlation-decay route. The
envelope kind and all numerical envelope parameters remain explicit, so a
source using an algebraic tail is not silently reclassified as exponential.
-/
structure CorrelationDecayChannelConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Channel : Type uChannel) where
  description : Description
  regime : Regime
  channel : Channel
  minimumSeparation : Real
  algebraicOffset : Real
  algebraicScale : Real
  algebraicExponent : Real
  exponentialRate : Real
  prefactor : Real
  correlationNorm : Real -> Real
  envelopeKind : CorrelationDecayEnvelopeKind

/--
The selected channel constraint paired with one typed paper-local
derivation. The source relation is independent of the shared asymptotic
endpoint.
-/
structure CorrelationDecayChannelDerivationConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Channel : Type uChannel)
    (Derivation : Type uDerivation) where
  decayConstraint :
    CorrelationDecayChannelConstraint Description Regime Channel
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The branch-independent physical phenomenon: one explicitly selected,
nonvacuous correlation channel is suppressed at large separation. No claim
about a full, raw, or otherwise unrelated correlator is stored here.
-/
structure SuppressedCorrelationChannelPhenomenon
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Channel : Type uChannel) where
  description : Description
  regime : Regime
  channel : Channel
  minimumSeparation : Real
  correlationNorm : Real -> Real

structure CorrelationDecayChannelContext
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Channel : Type uChannel) where
  selectedDescription : Description
  selectedRegime : Regime
  selectedChannel : Channel
  minimumSeparation : Real
  algebraicOffset : Real
  algebraicScale : Real
  algebraicExponent : Real
  exponentialRate : Real
  prefactor : Real
  correlationNorm : Real -> Real
  validity : ValidityContext Description Regime

namespace CorrelationDecayChannelContext

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {Channel : Type uChannel}

/-- The exact proof-free channel constraint selected by this context. -/
def selectedCorrelationDecayConstraint
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (envelopeKind : CorrelationDecayEnvelopeKind) :
    CorrelationDecayChannelConstraint Description Regime Channel where
  description := context.selectedDescription
  regime := context.selectedRegime
  channel := context.selectedChannel
  minimumSeparation := context.minimumSeparation
  algebraicOffset := context.algebraicOffset
  algebraicScale := context.algebraicScale
  algebraicExponent := context.algebraicExponent
  exponentialRate := context.exponentialRate
  prefactor := context.prefactor
  correlationNorm := context.correlationNorm
  envelopeKind := envelopeKind

/-- The selected channel constraint together with one source derivation. -/
def selectedCorrelationDecayDerivationConstraint
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (envelopeKind : CorrelationDecayEnvelopeKind)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    CorrelationDecayChannelDerivationConstraint
      Description Regime Channel Derivation where
  decayConstraint := context.selectedCorrelationDecayConstraint envelopeKind
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected nonvacuously suppressed channel phenomenon. -/
def selectedSuppressedCorrelationChannelPhenomenon
    (context : CorrelationDecayChannelContext Description Regime Channel) :
    SuppressedCorrelationChannelPhenomenon Description Regime Channel where
  description := context.selectedDescription
  regime := context.selectedRegime
  channel := context.selectedChannel
  minimumSeparation := context.minimumSeparation
  correlationNorm := context.correlationNorm

def CorrelationDecayDomainAt
    (context : CorrelationDecayChannelContext Description Regime Channel) :
    Prop :=
  0 <= context.minimumSeparation /\
    0 <= context.algebraicOffset /\
      0 < context.algebraicScale /\ 0 <= context.prefactor

def AlgebraicCorrelationBoundAt
    (context : CorrelationDecayChannelContext Description Regime Channel) :
    Prop :=
  0 < context.algebraicExponent /\
    forall separation,
      context.minimumSeparation < separation ->
        0 <= context.correlationNorm separation /\
          context.correlationNorm separation <=
            context.prefactor *
              (context.algebraicOffset +
                separation / context.algebraicScale) ^
                  (-context.algebraicExponent)

def ExponentialCorrelationBoundAt
    (context : CorrelationDecayChannelContext Description Regime Channel) :
    Prop :=
  0 < context.exponentialRate /\
    forall separation,
      context.minimumSeparation < separation ->
        0 <= context.correlationNorm separation /\
          context.correlationNorm separation <=
            context.prefactor *
              Real.exp (-context.exponentialRate * separation)

def ScopedAlgebraicCorrelationDecayAt
    (context : CorrelationDecayChannelContext Description Regime Channel) :
    Prop :=
  context.validity.validAt
      context.selectedDescription context.selectedRegime /\
    context.CorrelationDecayDomainAt /\
      context.AlgebraicCorrelationBoundAt

def ScopedExponentialCorrelationDecayAt
    (context : CorrelationDecayChannelContext Description Regime Channel) :
    Prop :=
  context.validity.validAt
      context.selectedDescription context.selectedRegime /\
    context.CorrelationDecayDomainAt /\
      context.ExponentialCorrelationBoundAt

def NonvacuousAlgebraicCorrelationDecayAt
    (context : CorrelationDecayChannelContext Description Regime Channel) :
    Prop :=
  context.ScopedAlgebraicCorrelationDecayAt /\
    exists separation,
      context.minimumSeparation < separation /\
        Not (context.correlationNorm separation = 0)

def NonvacuousExponentialCorrelationDecayAt
    (context : CorrelationDecayChannelContext Description Regime Channel) :
    Prop :=
  context.ScopedExponentialCorrelationDecayAt /\
    exists separation,
      context.minimumSeparation < separation /\
        Not (context.correlationNorm separation = 0)

/--
Branch-independent direct content of a completed decay claim: the selected
channel has a nonzero witness outside the core and tends to zero at long
distance.
-/
def NonvacuousSuppressedCorrelationChannelAt
    (context : CorrelationDecayChannelContext Description Regime Channel) :
    Prop :=
  (exists separation,
    context.minimumSeparation < separation /\
      Not (context.correlationNorm separation = 0)) /\
    Tendsto context.correlationNorm atTop (nhds 0)

/--
The selected route keeps algebraic and exponential envelopes separate while
sharing their final channel-suppression phenomenon.
-/
def CorrelationDecayRouteAt
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (envelopeKind : CorrelationDecayEnvelopeKind) : Prop :=
  match envelopeKind with
  | .algebraic => context.NonvacuousAlgebraicCorrelationDecayAt
  | .exponential => context.NonvacuousExponentialCorrelationDecayAt

/--
Ordinary structural explanation retains the exact selected channel and
branch-specific nonvacuous route, without paper-local derivational
provenance.
-/
def toStructuralExplanationContext
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (envelopeKind : CorrelationDecayEnvelopeKind) :
    StructuralExplanationContext
      (CorrelationDecayChannelContext Description Regime Channel)
      (CorrelationDecayChannelConstraint Description Regime Channel)
      (SuppressedCorrelationChannelPhenomenon Description Regime Channel)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint = candidate.selectedCorrelationDecayConstraint envelopeKind /\
        regime = candidate.selectedRegime /\
          candidate.CorrelationDecayRouteAt envelopeKind
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = context /\
      phenomenon = candidate.selectedSuppressedCorrelationChannelPhenomenon /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousSuppressedCorrelationChannelAt

/--
Source-sensitive structural explanation adds one independently realized
paper-local derivation to the same ordinary channel route.
-/
def toSourceStructuralExplanationContext
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (envelopeKind : CorrelationDecayEnvelopeKind)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (CorrelationDecayChannelContext Description Regime Channel)
      (CorrelationDecayChannelDerivationConstraint
        Description Regime Channel Derivation)
      (SuppressedCorrelationChannelPhenomenon Description Regime Channel)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint =
          context.selectedCorrelationDecayDerivationConstraint
            envelopeKind sourceDerivation derivationObtains /\
        regime = context.selectedRegime /\
          derivationObtains sourceDerivation /\
            (context.toStructuralExplanationContext envelopeKind).satisfies
              candidate
                (context.selectedCorrelationDecayConstraint envelopeKind)
                  regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext envelopeKind).phenomenonObtains

/-- Structural explanation of the selected nonvacuously suppressed channel. -/
def DirectStructuralCorrelationDecayExplanationAt
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (envelopeKind : CorrelationDecayEnvelopeKind) : Prop :=
  (context.toStructuralExplanationContext envelopeKind).StructurallyExplains
    context context.selectedSuppressedCorrelationChannelPhenomenon
      context.selectedRegime

/-- Structural explanation retaining one realized paper-local derivation. -/
def SourceStructuralCorrelationDecayExplanationAt
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (envelopeKind : CorrelationDecayEnvelopeKind)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      envelopeKind sourceDerivation derivationObtains)
    |>.StructurallyExplains
      context context.selectedSuppressedCorrelationChannelPhenomenon
        context.selectedRegime

/-- Algebraic specialization of the ordinary explanation contract. -/
def DirectStructuralAlgebraicCorrelationDecayExplanationAt
    (context : CorrelationDecayChannelContext Description Regime Channel) :
    Prop :=
  context.DirectStructuralCorrelationDecayExplanationAt .algebraic

/-- Exponential specialization of the ordinary explanation contract. -/
def DirectStructuralExponentialCorrelationDecayExplanationAt
    (context : CorrelationDecayChannelContext Description Regime Channel) :
    Prop :=
  context.DirectStructuralCorrelationDecayExplanationAt .exponential

/-- Algebraic specialization of the source-sensitive explanation contract. -/
def SourceStructuralAlgebraicCorrelationDecayExplanationAt
    (context : CorrelationDecayChannelContext Description Regime Channel)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  context.SourceStructuralCorrelationDecayExplanationAt
    .algebraic sourceDerivation derivationObtains

/-- Exponential specialization of the source-sensitive explanation contract. -/
def SourceStructuralExponentialCorrelationDecayExplanationAt
    (context : CorrelationDecayChannelContext Description Regime Channel)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  context.SourceStructuralCorrelationDecayExplanationAt
    .exponential sourceDerivation derivationObtains

theorem algebraic_correlation_bound_suppresses_long_range_channel
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (domain : context.CorrelationDecayDomainAt)
    (bound : context.AlgebraicCorrelationBoundAt) :
    Tendsto context.correlationNorm atTop (nhds 0) := by
  have scale : 0 < context.algebraicScale := domain.2.2.1
  have exponent : 0 < context.algebraicExponent := bound.1
  have baseAtTop :
      Tendsto
        (fun separation : Real =>
          context.algebraicOffset +
            separation / context.algebraicScale)
        atTop atTop := by
    have separation := tendsto_id.atTop_div_const scale
    simpa [add_comm] using
      separation.atTop_add
        (tendsto_const_nhds (x := context.algebraicOffset))
  have envelope :
      Tendsto
        (fun separation : Real =>
          context.prefactor *
            (context.algebraicOffset +
              separation / context.algebraicScale) ^
                (-context.algebraicExponent))
        atTop (nhds 0) := by
    simpa using
      ((tendsto_rpow_neg_atTop exponent).comp baseAtTop).const_mul
        context.prefactor
  apply squeeze_zero'
  · filter_upwards [eventually_gt_atTop context.minimumSeparation]
      with separation outsideCore
    exact (bound.2 separation outsideCore).1
  · filter_upwards [eventually_gt_atTop context.minimumSeparation]
      with separation outsideCore
    exact (bound.2 separation outsideCore).2
  · exact envelope

theorem exponential_correlation_bound_suppresses_long_range_channel
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (_domain : context.CorrelationDecayDomainAt)
    (bound : context.ExponentialCorrelationBoundAt) :
    Tendsto context.correlationNorm atTop (nhds 0) := by
  have rate : 0 < context.exponentialRate := bound.1
  have rateAtTop :
      Tendsto
        (fun separation : Real => context.exponentialRate * separation)
        atTop atTop := by
    simpa [mul_comm] using tendsto_id.const_mul_atTop rate
  have envelope :
      Tendsto
        (fun separation : Real =>
          context.prefactor *
            Real.exp (-context.exponentialRate * separation))
        atTop (nhds 0) := by
    simpa [neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp rateAtTop).const_mul
        context.prefactor
  apply squeeze_zero'
  · filter_upwards [eventually_gt_atTop context.minimumSeparation]
      with separation outsideCore
    exact (bound.2 separation outsideCore).1
  · filter_upwards [eventually_gt_atTop context.minimumSeparation]
      with separation outsideCore
    exact (bound.2 separation outsideCore).2
  · exact envelope

theorem scoped_algebraic_decay_suppresses_long_range_channel
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (established : context.ScopedAlgebraicCorrelationDecayAt) :
    Tendsto context.correlationNorm atTop (nhds 0) :=
  context.algebraic_correlation_bound_suppresses_long_range_channel
    established.2.1 established.2.2

theorem scoped_exponential_decay_suppresses_long_range_channel
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (established : context.ScopedExponentialCorrelationDecayAt) :
    Tendsto context.correlationNorm atTop (nhds 0) :=
  context.exponential_correlation_bound_suppresses_long_range_channel
    established.2.1 established.2.2

theorem scoped_algebraic_decay_with_nonzero_correlation_is_nonvacuous
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (established : context.ScopedAlgebraicCorrelationDecayAt)
    (separation : Real)
    (outside : context.minimumSeparation < separation)
    (nonzero : Not (context.correlationNorm separation = 0)) :
    context.NonvacuousAlgebraicCorrelationDecayAt :=
  ⟨established, separation, outside, nonzero⟩

theorem scoped_exponential_decay_with_nonzero_correlation_is_nonvacuous
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (established : context.ScopedExponentialCorrelationDecayAt)
    (separation : Real)
    (outside : context.minimumSeparation < separation)
    (nonzero : Not (context.correlationNorm separation = 0)) :
    context.NonvacuousExponentialCorrelationDecayAt :=
  ⟨established, separation, outside, nonzero⟩

theorem nonvacuous_algebraic_decay_exposes_channel_and_suppression
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (nonvacuous : context.NonvacuousAlgebraicCorrelationDecayAt) :
    (exists separation,
      context.minimumSeparation < separation /\
        Not (context.correlationNorm separation = 0)) /\
      Tendsto context.correlationNorm atTop (nhds 0) :=
  ⟨nonvacuous.2,
    context.scoped_algebraic_decay_suppresses_long_range_channel
      nonvacuous.1⟩

theorem nonvacuous_exponential_decay_exposes_channel_and_suppression
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (nonvacuous : context.NonvacuousExponentialCorrelationDecayAt) :
    (exists separation,
      context.minimumSeparation < separation /\
        Not (context.correlationNorm separation = 0)) /\
      Tendsto context.correlationNorm atTop (nhds 0) :=
  ⟨nonvacuous.2,
    context.scoped_exponential_decay_suppresses_long_range_channel
      nonvacuous.1⟩

/--
Either explicitly selected envelope route establishes the same
branch-independent, nonvacuously suppressed channel phenomenon.
-/
theorem correlation_decay_route_establishes_nonvacuous_suppressed_channel
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (envelopeKind : CorrelationDecayEnvelopeKind)
    (route : context.CorrelationDecayRouteAt envelopeKind) :
    context.NonvacuousSuppressedCorrelationChannelAt := by
  cases envelopeKind with
  | algebraic =>
      simpa [CorrelationDecayRouteAt,
        NonvacuousSuppressedCorrelationChannelAt] using
          context.nonvacuous_algebraic_decay_exposes_channel_and_suppression
            route
  | exponential =>
      simpa [CorrelationDecayRouteAt,
        NonvacuousSuppressedCorrelationChannelAt] using
          context.nonvacuous_exponential_decay_exposes_channel_and_suppression
            route

/--
A complete nonvacuous branch-specific route structurally explains the
selected suppressed channel.
-/
theorem
    nonvacuous_decay_route_realizes_structural_correlation_decay_explanation
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (envelopeKind : CorrelationDecayEnvelopeKind)
    (route : context.CorrelationDecayRouteAt envelopeKind) :
    context.DirectStructuralCorrelationDecayExplanationAt envelopeKind := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext envelopeKind)
    context (context.selectedCorrelationDecayConstraint envelopeKind)
      context.selectedSuppressedCorrelationChannelPhenomenon
        context.selectedRegime
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        correlation_decay_route_establishes_nonvacuous_suppressed_channel
          candidate envelopeKind candidateRoute⟩

/--
A realized paper-local derivation and the raw nonvacuous route give the
source-sensitive explanation without consuming an ordinary explanation.
-/
theorem
    source_derivation_and_nonvacuous_decay_route_realize_source_structural_correlation_decay_explanation
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (envelopeKind : CorrelationDecayEnvelopeKind)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.CorrelationDecayRouteAt envelopeKind) :
    context.SourceStructuralCorrelationDecayExplanationAt
      envelopeKind sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      envelopeKind sourceDerivation derivationObtains)
    context
    (context.selectedCorrelationDecayDerivationConstraint
      envelopeKind sourceDerivation derivationObtains)
    context.selectedSuppressedCorrelationChannelPhenomenon
      context.selectedRegime
  · exact ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        correlation_decay_route_establishes_nonvacuous_suppressed_channel
          candidate envelopeKind candidateRoute⟩

/-- A source-sensitive channel explanation exposes its derivation. -/
theorem source_structural_correlation_decay_explanation_exposes_derivation
    (context : CorrelationDecayChannelContext Description Regime Channel)
    {envelopeKind : CorrelationDecayEnvelopeKind}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCorrelationDecayExplanationAt
        envelopeKind sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper-local provenance retains the ordinary explanation. -/
theorem
    source_structural_correlation_decay_explanation_entails_ordinary_explanation
    (context : CorrelationDecayChannelContext Description Regime Channel)
    {envelopeKind : CorrelationDecayEnvelopeKind}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCorrelationDecayExplanationAt
        envelopeKind sourceDerivation derivationObtains) :
    context.DirectStructuralCorrelationDecayExplanationAt envelopeKind := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_sameContext, _sourceConstraint, _sourceRegime, _sourceRealized,
      _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime, route⟩
  exact
    context
      |>.nonvacuous_decay_route_realizes_structural_correlation_decay_explanation
        envelopeKind route

/-- Ordinary structural explanation entails the direct channel phenomenon. -/
theorem
    structural_correlation_decay_explanation_entails_nonvacuous_suppressed_channel
    (context : CorrelationDecayChannelContext Description Regime Channel)
    {envelopeKind : CorrelationDecayEnvelopeKind}
    (explanation :
      context.DirectStructuralCorrelationDecayExplanationAt envelopeKind) :
    context.NonvacuousSuppressedCorrelationChannelAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext envelopeKind)
      context context.selectedSuppressedCorrelationChannelPhenomenon
        context.selectedRegime explanation
  exact obtains.2.2.2

theorem scoped_algebraic_decay_data_are_retained
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (established : context.ScopedAlgebraicCorrelationDecayAt) :
    context.validity.validAt
        context.selectedDescription context.selectedRegime /\
      context.CorrelationDecayDomainAt /\
        context.AlgebraicCorrelationBoundAt :=
  established

theorem scoped_exponential_decay_data_are_retained
    (context : CorrelationDecayChannelContext Description Regime Channel)
    (established : context.ScopedExponentialCorrelationDecayAt) :
    context.validity.validAt
        context.selectedDescription context.selectedRegime /\
      context.CorrelationDecayDomainAt /\
        context.ExponentialCorrelationBoundAt :=
  established

namespace Countermodels

private def testValidity : ValidityContext Unit Unit where
  validAt := fun _ _ => True

noncomputable def algebraicDecayChannel :
    CorrelationDecayChannelContext Unit Unit Unit where
  selectedDescription := ()
  selectedRegime := ()
  selectedChannel := ()
  minimumSeparation := 0
  algebraicOffset := 0
  algebraicScale := 1
  algebraicExponent := 1
  exponentialRate := 0
  prefactor := 1
  correlationNorm := fun separation => separation ^ (-1 : Real)
  validity := testValidity

theorem positive_algebraic_decay_exhibits_channel_suppression :
    algebraicDecayChannel.ScopedAlgebraicCorrelationDecayAt /\
      Tendsto algebraicDecayChannel.correlationNorm atTop (nhds 0) := by
  have established :
      algebraicDecayChannel.ScopedAlgebraicCorrelationDecayAt := by
    refine ⟨trivial, by norm_num [CorrelationDecayDomainAt,
      algebraicDecayChannel], ?_⟩
    refine ⟨by norm_num [algebraicDecayChannel], ?_⟩
    intro separation outsideCore
    change 0 <= separation ^ (-1 : Real) /\
      separation ^ (-1 : Real) <=
        (1 : Real) * ((0 : Real) + separation / 1) ^ (-1 : Real)
    constructor
    · exact Real.rpow_nonneg outsideCore.le _
    · norm_num
  exact ⟨established,
    algebraicDecayChannel.scoped_algebraic_decay_suppresses_long_range_channel
      established⟩

theorem positive_algebraic_decay_realizes_nonvacuous_channel :
    algebraicDecayChannel.NonvacuousAlgebraicCorrelationDecayAt := by
  refine ⟨positive_algebraic_decay_exhibits_channel_suppression.1,
    1, ?_, ?_⟩
  · norm_num [algebraicDecayChannel]
  · change Not ((1 : Real) ^ (-1 : Real) = 0)
    exact ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)

noncomputable def exponentialDecayChannel :
    CorrelationDecayChannelContext Unit Unit Unit where
  selectedDescription := ()
  selectedRegime := ()
  selectedChannel := ()
  minimumSeparation := 0
  algebraicOffset := 0
  algebraicScale := 1
  algebraicExponent := 0
  exponentialRate := 1
  prefactor := 1
  correlationNorm := fun separation => Real.exp (-separation)
  validity := testValidity

theorem positive_exponential_decay_exhibits_channel_suppression :
    exponentialDecayChannel.ScopedExponentialCorrelationDecayAt /\
      Tendsto exponentialDecayChannel.correlationNorm atTop (nhds 0) := by
  have established :
      exponentialDecayChannel.ScopedExponentialCorrelationDecayAt := by
    refine ⟨trivial, by norm_num [CorrelationDecayDomainAt,
      exponentialDecayChannel], ?_⟩
    refine ⟨by norm_num [exponentialDecayChannel], ?_⟩
    intro separation _outsideCore
    change 0 <= Real.exp (-separation) /\
      Real.exp (-separation) <=
        (1 : Real) * Real.exp (-(1 : Real) * separation)
    constructor
    · exact (Real.exp_pos _).le
    · norm_num
  exact ⟨established,
    exponentialDecayChannel.scoped_exponential_decay_suppresses_long_range_channel
      established⟩

theorem positive_exponential_decay_realizes_nonvacuous_channel :
    exponentialDecayChannel.NonvacuousExponentialCorrelationDecayAt := by
  refine ⟨positive_exponential_decay_exhibits_channel_suppression.1,
    1, ?_, ?_⟩
  · norm_num [exponentialDecayChannel]
  · change Not (Real.exp (-(1 : Real)) = 0)
    exact ne_of_gt (Real.exp_pos _)

noncomputable def zeroAlgebraicChannel :
    CorrelationDecayChannelContext Unit Unit Unit :=
  { algebraicDecayChannel with correlationNorm := fun _ => 0 }

theorem a_zero_algebraic_channel_can_decay_vacuously :
    zeroAlgebraicChannel.ScopedAlgebraicCorrelationDecayAt /\
      Not zeroAlgebraicChannel.NonvacuousAlgebraicCorrelationDecayAt := by
  have established : zeroAlgebraicChannel.ScopedAlgebraicCorrelationDecayAt := by
    refine ⟨trivial, by norm_num [CorrelationDecayDomainAt,
      zeroAlgebraicChannel, algebraicDecayChannel], ?_⟩
    refine ⟨by norm_num [zeroAlgebraicChannel, algebraicDecayChannel], ?_⟩
    intro separation outside
    change (0 : Real) < separation at outside
    change (0 : Real) <= 0 /\
      (0 : Real) <= (1 : Real) *
        ((0 : Real) + separation / 1) ^ (-1 : Real)
    exact ⟨le_rfl, by
      simpa using Real.rpow_nonneg outside.le (-1 : Real)⟩
  refine ⟨established, ?_⟩
  rintro ⟨_scoped, separation, _outside, nonzero⟩
  exact nonzero rfl

noncomputable def zeroExponentialChannel :
    CorrelationDecayChannelContext Unit Unit Unit :=
  { exponentialDecayChannel with correlationNorm := fun _ => 0 }

theorem a_zero_exponential_channel_can_decay_vacuously :
    zeroExponentialChannel.ScopedExponentialCorrelationDecayAt /\
      Not zeroExponentialChannel.NonvacuousExponentialCorrelationDecayAt := by
  have established :
      zeroExponentialChannel.ScopedExponentialCorrelationDecayAt := by
    refine ⟨trivial, by norm_num [CorrelationDecayDomainAt,
      zeroExponentialChannel, exponentialDecayChannel], ?_⟩
    refine ⟨by norm_num [zeroExponentialChannel,
      exponentialDecayChannel], ?_⟩
    intro separation _outside
    change (0 : Real) <= 0 /\
      (0 : Real) <= (1 : Real) * Real.exp (-(1 : Real) * separation)
    exact ⟨le_rfl, by simpa using (Real.exp_pos (-separation)).le⟩
  refine ⟨established, ?_⟩
  rintro ⟨_scoped, separation, _outside, nonzero⟩
  exact nonzero rfl

noncomputable def algebraicZeroExponent :
    CorrelationDecayChannelContext Unit Unit Unit :=
  { algebraicDecayChannel with
      algebraicExponent := 0
      correlationNorm := fun _ => 1 }

theorem zero_algebraic_exponent_does_not_suppress_a_channel :
    algebraicZeroExponent.CorrelationDecayDomainAt /\
      (forall separation,
        algebraicZeroExponent.minimumSeparation < separation ->
          0 <= algebraicZeroExponent.correlationNorm separation /\
            algebraicZeroExponent.correlationNorm separation <=
              algebraicZeroExponent.prefactor *
                (algebraicZeroExponent.algebraicOffset +
                  separation / algebraicZeroExponent.algebraicScale) ^
                    (-algebraicZeroExponent.algebraicExponent)) /\
      Not algebraicZeroExponent.AlgebraicCorrelationBoundAt /\
        Not (Tendsto algebraicZeroExponent.correlationNorm atTop (nhds 0)) := by
  refine ⟨by norm_num [CorrelationDecayDomainAt, algebraicZeroExponent,
    algebraicDecayChannel], ?_, ?_, ?_⟩
  · intro separation _outsideCore
    norm_num [algebraicZeroExponent, algebraicDecayChannel]
  · intro bound
    have positive := bound.1
    norm_num [algebraicZeroExponent, algebraicDecayChannel] at positive
  · intro suppressed
    have one : (1 : Real) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds suppressed
    norm_num at one

noncomputable def exponentialZeroRate :
    CorrelationDecayChannelContext Unit Unit Unit :=
  { exponentialDecayChannel with
      exponentialRate := 0
      correlationNorm := fun _ => 1 }

theorem zero_exponential_rate_does_not_suppress_a_channel :
    exponentialZeroRate.CorrelationDecayDomainAt /\
      (forall separation,
        exponentialZeroRate.minimumSeparation < separation ->
          0 <= exponentialZeroRate.correlationNorm separation /\
            exponentialZeroRate.correlationNorm separation <=
              exponentialZeroRate.prefactor *
                Real.exp
                  (-exponentialZeroRate.exponentialRate * separation)) /\
      Not exponentialZeroRate.ExponentialCorrelationBoundAt /\
        Not (Tendsto exponentialZeroRate.correlationNorm atTop (nhds 0)) := by
  refine ⟨by norm_num [CorrelationDecayDomainAt, exponentialZeroRate,
    exponentialDecayChannel], ?_, ?_, ?_⟩
  · intro separation _outsideCore
    norm_num [exponentialZeroRate, exponentialDecayChannel]
  · intro bound
    have positive := bound.1
    norm_num [exponentialZeroRate, exponentialDecayChannel] at positive
  · intro suppressed
    have one : (1 : Real) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds suppressed
    norm_num at one

theorem decay_of_a_selected_channel_does_not_suppress_an_unrelated_channel :
    exponentialDecayChannel.ScopedExponentialCorrelationDecayAt /\
      Tendsto exponentialDecayChannel.correlationNorm atTop (nhds 0) /\
        Not (Tendsto (fun _separation : Real => (1 : Real)) atTop (nhds 0)) := by
  refine ⟨positive_exponential_decay_exhibits_channel_suppression.1,
    positive_exponential_decay_exhibits_channel_suppression.2, ?_⟩
  intro suppressed
  have one : (1 : Real) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds suppressed
  norm_num at one

theorem finite_separation_bound_does_not_supply_asymptotic_decay :
    (0 <= (1 : Real) /\
      (1 : Real) <= 1 * Real.exp (-(1 : Real) * 0)) /\
      Not (Tendsto (fun _separation : Real => (1 : Real)) atTop (nhds 0)) := by
  refine ⟨?_, ?_⟩
  · constructor
    · norm_num
    · simp only [mul_zero, Real.exp_zero, one_mul, le_refl]
  intro suppressed
  have one : (1 : Real) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds suppressed
  norm_num at one

/-- A deliberately unrealized source token for the provenance countermodel. -/
inductive MissingCorrelationDecayDerivation where
  | absent
deriving DecidableEq, Repr

def missingCorrelationDecayDerivationObtains :
    MissingCorrelationDecayDerivation -> Prop :=
  fun _sourceDerivation => False

/--
Completing an algebraic channel route and its ordinary explanation does not
manufacture a paper-local source derivation.
-/
theorem
    completed_correlation_decay_route_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    algebraicDecayChannel.NonvacuousAlgebraicCorrelationDecayAt /\
      algebraicDecayChannel.DirectStructuralAlgebraicCorrelationDecayExplanationAt /\
        ¬algebraicDecayChannel.SourceStructuralAlgebraicCorrelationDecayExplanationAt
          .absent missingCorrelationDecayDerivationObtains := by
  have route :
      algebraicDecayChannel.NonvacuousAlgebraicCorrelationDecayAt :=
    positive_algebraic_decay_realizes_nonvacuous_channel
  refine ⟨route, ?_, ?_⟩
  · exact
      algebraicDecayChannel
        |>.nonvacuous_decay_route_realizes_structural_correlation_decay_explanation
          .algebraic route
  · intro sourceExplanation
    have missing :=
      algebraicDecayChannel
        |>.source_structural_correlation_decay_explanation_exposes_derivation
          sourceExplanation
    change False at missing
    exact missing

inductive PhysicalCorrelationDescription where
  | kosterlitzThoulessCompactPlanarSpinField
  | hastingsKomaPowerLawQuantumLattice
  | hastingsKomaExponentialQuantumLattice
  | unsubtractedBosonicControl
deriving DecidableEq, Repr

inductive PhysicalCorrelationRegime where
  | positiveTemperatureBeyondVortexCore
  | uniformGapPowerLawThermodynamicLimit
  | uniformGapExponentialThermodynamicLimit
  | gaplessFiniteVolumeControl
deriving DecidableEq, Repr

inductive PhysicalCorrelationChannel where
  | compactPlanarSpinWaveFactor
  | fullPlanarSpinCorrelation
  | vortexCorrelationFactor
  | groundSectorCorrectedBosonicCorrelation
  | unsubtractedBosonicCorrelation
  | anticommutingFermionicCorrelation
deriving DecidableEq, Repr

inductive PhysicalCorrelationSource where
  | kosterlitzThouless1973SpinWavePowerLaw
  | hastingsKoma2006PowerLawCorrectedBosonicClustering
  | hastingsKoma2006ExponentialCorrectedBosonicClustering
deriving DecidableEq, Repr

inductive PhysicalInteractionBranch where
  | classicalThermalSpinWaves
  | powerLawQuantumInteraction
  | exponentiallyDecayingQuantumInteraction
deriving DecidableEq, Repr

inductive PhysicalCorrelationSourceBridge where
  | ktCompactPlanarSpinAngle
  | ktPositiveTemperatureAndSpinStiffness
  | ktAlgebraicSpinWaveFactorOnly
  | ktFullCorrelationNeedsSeparateVortexFactorization
  | ktNoConventionalOrderDoesNotEraseTopologicalResponse
  | hkUniformGapAbovePossiblyDegenerateGroundSector
  | hkUniformFiniteVolumeBoundAndWeakStarLimit
  | hkPowerLawInteractionProducesDressedAlgebraicTail
  | hkExponentialInteractionProducesDressedExponentialTail
  | hkGroundSectorProjectorContributionIsExplicitlySubtracted
  | hkCommutingBosonicRawCorrelationNeedsAdditionalCancellation
  | hkAnticommutingFermionicRawCorrelationUsesDistinctRoute
  | hkSelfSimilarityRequiresGroundDegeneracySquaredCopies
  | hkUOneVectorSymmetryCanRemoveGroundSectorContribution
deriving DecidableEq, Repr

inductive PhysicalCorrelationInterpretiveClaim where
  | ktSelectedSpinWaveFactorDecayEstablished
  | hkSelectedCorrectedPowerLawDecayEstablished
  | hkSelectedCorrectedExponentialDecayEstablished
  | ktFullCorrelationDecayWithoutVortexFactorization
  | hkRawBosonicDecayWithoutGroundSectorCancellation
  | hkRequiredSelfSimilarityAutomaticallyHoldsOnEveryLattice
  | hkSpectralGapInferredFromExponentialClustering
deriving DecidableEq, Repr

structure PhysicalCorrelationSourceReadout where
  interactionBranch : PhysicalInteractionBranch
  temperature : Real
  spinStiffness : Real
  spectralGap : Real
  uniformFiniteVolumeGap : Bool
  finiteVolumeBoundUniform : Bool
  weakStarThermodynamicLimit : Bool
  groundSectorDegeneracy : Nat
  interactionBareExponent : Real
  interactionBareRate : Real
  informationVelocity : Real
  effectiveExponent : Real
  effectiveRate : Real
  forwardGroundSectorContribution : Real
  reverseGroundSectorContribution : Real
  selfSimilarCopyCount : Nat
  uOneVectorObservable : Bool

noncomputable def physicalKTSpinWaveReadout : PhysicalCorrelationSourceReadout where
  interactionBranch := .classicalThermalSpinWaves
  temperature := 1
  spinStiffness := 1
  spectralGap := 0
  uniformFiniteVolumeGap := false
  finiteVolumeBoundUniform := false
  weakStarThermodynamicLimit := false
  groundSectorDegeneracy := 0
  interactionBareExponent := 0
  interactionBareRate := 0
  informationVelocity := 0
  effectiveExponent := 1 / 4
  effectiveRate := 0
  forwardGroundSectorContribution := 0
  reverseGroundSectorContribution := 0
  selfSimilarCopyCount := 0
  uOneVectorObservable := false

noncomputable def physicalHKPowerLawReadout : PhysicalCorrelationSourceReadout where
  interactionBranch := .powerLawQuantumInteraction
  temperature := 0
  spinStiffness := 0
  spectralGap := 2
  uniformFiniteVolumeGap := true
  finiteVolumeBoundUniform := true
  weakStarThermodynamicLimit := true
  groundSectorDegeneracy := 2
  interactionBareExponent := 4
  interactionBareRate := 2
  informationVelocity := 1
  effectiveExponent := 2
  effectiveRate := 1
  forwardGroundSectorContribution := 1
  reverseGroundSectorContribution := 1
  selfSimilarCopyCount := 0
  uOneVectorObservable := false

noncomputable def physicalHKExponentialReadout : PhysicalCorrelationSourceReadout :=
  { physicalHKPowerLawReadout with
      interactionBranch := .exponentiallyDecayingQuantumInteraction }

noncomputable def physicalCorrelationValidity :
    ValidityContext PhysicalCorrelationDescription PhysicalCorrelationRegime where
  validAt := fun description regime =>
    (description = .kosterlitzThoulessCompactPlanarSpinField ∧
        regime = .positiveTemperatureBeyondVortexCore) ∨
      (description = .hastingsKomaPowerLawQuantumLattice ∧
        regime = .uniformGapPowerLawThermodynamicLimit) ∨
        (description = .hastingsKomaExponentialQuantumLattice ∧
          regime = .uniformGapExponentialThermodynamicLimit)

noncomputable def physicalKTAlgebraicSpinWaveChannel :
    CorrelationDecayChannelContext
      PhysicalCorrelationDescription PhysicalCorrelationRegime
      PhysicalCorrelationChannel where
  selectedDescription := .kosterlitzThoulessCompactPlanarSpinField
  selectedRegime := .positiveTemperatureBeyondVortexCore
  selectedChannel := .compactPlanarSpinWaveFactor
  minimumSeparation := 1
  algebraicOffset := 0
  algebraicScale := 1
  algebraicExponent := 1 / 4
  exponentialRate := 0
  prefactor := 1
  correlationNorm := fun separation => separation ^ (-(1 / 4 : Real))
  validity := physicalCorrelationValidity

noncomputable def physicalHKPowerLawCorrectedBosonicChannel :
    CorrelationDecayChannelContext
      PhysicalCorrelationDescription PhysicalCorrelationRegime
      PhysicalCorrelationChannel where
  selectedDescription := .hastingsKomaPowerLawQuantumLattice
  selectedRegime := .uniformGapPowerLawThermodynamicLimit
  selectedChannel := .groundSectorCorrectedBosonicCorrelation
  minimumSeparation := 0
  algebraicOffset := 1
  algebraicScale := 1
  algebraicExponent := 2
  exponentialRate := 1
  prefactor := 1
  correlationNorm := fun separation =>
    (1 + separation) ^ (-(2 : Real))
  validity := physicalCorrelationValidity

noncomputable def physicalHKExponentialCorrectedBosonicChannel :
    CorrelationDecayChannelContext
      PhysicalCorrelationDescription PhysicalCorrelationRegime
      PhysicalCorrelationChannel where
  selectedDescription := .hastingsKomaExponentialQuantumLattice
  selectedRegime := .uniformGapExponentialThermodynamicLimit
  selectedChannel := .groundSectorCorrectedBosonicCorrelation
  minimumSeparation := 0
  algebraicOffset := 1
  algebraicScale := 1
  algebraicExponent := 2
  exponentialRate := 1
  prefactor := 1
  correlationNorm := fun separation => Real.exp (-separation)
  validity := physicalCorrelationValidity

def PhysicalUniformGroundSectorGapAt
    (readout : PhysicalCorrelationSourceReadout) : Prop :=
  0 < readout.spectralGap ∧
    readout.uniformFiniteVolumeGap = true ∧
      readout.finiteVolumeBoundUniform = true ∧
        readout.weakStarThermodynamicLimit = true ∧
          0 < readout.groundSectorDegeneracy

def PhysicalGapDressedDecayRatesAt
    (readout : PhysicalCorrelationSourceReadout) : Prop :=
  readout.effectiveExponent =
      readout.interactionBareExponent /
        (1 + 2 * readout.informationVelocity / readout.spectralGap) ∧
    readout.effectiveRate =
      readout.interactionBareRate /
        (1 + 2 * readout.informationVelocity / readout.spectralGap)

def PhysicalRawBosonicDecayUpgradeAt
    (readout : PhysicalCorrelationSourceReadout) : Prop :=
  readout.groundSectorDegeneracy ^ 2 ≤ readout.selfSimilarCopyCount ∧
    readout.uOneVectorObservable = true ∧
      readout.forwardGroundSectorContribution = 0 ∧
        readout.reverseGroundSectorContribution = 0

def physicalCorrelationSourceDescriptionAt :
    PhysicalCorrelationSource → PhysicalCorrelationDescription
  | .kosterlitzThouless1973SpinWavePowerLaw =>
      .kosterlitzThoulessCompactPlanarSpinField
  | .hastingsKoma2006PowerLawCorrectedBosonicClustering =>
      .hastingsKomaPowerLawQuantumLattice
  | .hastingsKoma2006ExponentialCorrectedBosonicClustering =>
      .hastingsKomaExponentialQuantumLattice

def physicalCorrelationSourceRegimeAt :
    PhysicalCorrelationSource → PhysicalCorrelationRegime
  | .kosterlitzThouless1973SpinWavePowerLaw =>
      .positiveTemperatureBeyondVortexCore
  | .hastingsKoma2006PowerLawCorrectedBosonicClustering =>
      .uniformGapPowerLawThermodynamicLimit
  | .hastingsKoma2006ExponentialCorrectedBosonicClustering =>
      .uniformGapExponentialThermodynamicLimit

def physicalCorrelationSourceChannelAt :
    PhysicalCorrelationSource → PhysicalCorrelationChannel
  | .kosterlitzThouless1973SpinWavePowerLaw =>
      .compactPlanarSpinWaveFactor
  | .hastingsKoma2006PowerLawCorrectedBosonicClustering =>
      .groundSectorCorrectedBosonicCorrelation
  | .hastingsKoma2006ExponentialCorrectedBosonicClustering =>
      .groundSectorCorrectedBosonicCorrelation

def PhysicalSourceCorrelationDecayAt
    (source : PhysicalCorrelationSource)
    (readout : PhysicalCorrelationSourceReadout)
    (context : CorrelationDecayChannelContext
      PhysicalCorrelationDescription PhysicalCorrelationRegime
      PhysicalCorrelationChannel) : Prop :=
  context.selectedDescription = physicalCorrelationSourceDescriptionAt source ∧
    context.selectedRegime = physicalCorrelationSourceRegimeAt source ∧
      context.selectedChannel = physicalCorrelationSourceChannelAt source ∧
        ((source = .kosterlitzThouless1973SpinWavePowerLaw ∧
            readout.interactionBranch = .classicalThermalSpinWaves ∧
              0 < readout.temperature ∧
                0 < readout.spinStiffness ∧
                  context.algebraicExponent =
                    readout.temperature / (4 * readout.spinStiffness) ∧
                    context.NonvacuousAlgebraicCorrelationDecayAt) ∨
          (source = .hastingsKoma2006PowerLawCorrectedBosonicClustering ∧
            readout.interactionBranch = .powerLawQuantumInteraction ∧
              PhysicalUniformGroundSectorGapAt readout ∧
                PhysicalGapDressedDecayRatesAt readout ∧
                  context.algebraicExponent = readout.effectiveExponent ∧
                    context.NonvacuousAlgebraicCorrelationDecayAt) ∨
            (source = .hastingsKoma2006ExponentialCorrectedBosonicClustering ∧
              readout.interactionBranch =
                  .exponentiallyDecayingQuantumInteraction ∧
                PhysicalUniformGroundSectorGapAt readout ∧
                  PhysicalGapDressedDecayRatesAt readout ∧
                    context.exponentialRate = readout.effectiveRate ∧
                      context.NonvacuousExponentialCorrelationDecayAt))

def physicalCorrelationSourceBridges :
    PhysicalCorrelationSource → List PhysicalCorrelationSourceBridge
  | .kosterlitzThouless1973SpinWavePowerLaw =>
      [.ktCompactPlanarSpinAngle,
        .ktPositiveTemperatureAndSpinStiffness,
        .ktAlgebraicSpinWaveFactorOnly,
        .ktFullCorrelationNeedsSeparateVortexFactorization,
        .ktNoConventionalOrderDoesNotEraseTopologicalResponse]
  | .hastingsKoma2006PowerLawCorrectedBosonicClustering =>
      [.hkUniformGapAbovePossiblyDegenerateGroundSector,
        .hkUniformFiniteVolumeBoundAndWeakStarLimit,
        .hkPowerLawInteractionProducesDressedAlgebraicTail,
        .hkGroundSectorProjectorContributionIsExplicitlySubtracted,
        .hkCommutingBosonicRawCorrelationNeedsAdditionalCancellation,
        .hkAnticommutingFermionicRawCorrelationUsesDistinctRoute,
        .hkSelfSimilarityRequiresGroundDegeneracySquaredCopies,
        .hkUOneVectorSymmetryCanRemoveGroundSectorContribution]
  | .hastingsKoma2006ExponentialCorrectedBosonicClustering =>
      [.hkUniformGapAbovePossiblyDegenerateGroundSector,
        .hkUniformFiniteVolumeBoundAndWeakStarLimit,
        .hkExponentialInteractionProducesDressedExponentialTail,
        .hkGroundSectorProjectorContributionIsExplicitlySubtracted,
        .hkCommutingBosonicRawCorrelationNeedsAdditionalCancellation,
        .hkAnticommutingFermionicRawCorrelationUsesDistinctRoute,
        .hkSelfSimilarityRequiresGroundDegeneracySquaredCopies,
        .hkUOneVectorSymmetryCanRemoveGroundSectorContribution]

def physicalCorrelationSourceBridgeAt
    (source : PhysicalCorrelationSource)
    (bridge : PhysicalCorrelationSourceBridge) : Prop :=
  bridge ∈ physicalCorrelationSourceBridges source

def physicalCorrelationInterpretationPossibility :
    PossibilityStatusContext
      PhysicalCorrelationInterpretiveClaim PhysicalCorrelationSource where
  consideredPossibleAt := fun claim source =>
    (claim = .ktFullCorrelationDecayWithoutVortexFactorization ∧
        source = .kosterlitzThouless1973SpinWavePowerLaw) ∨
      (claim = .hkRawBosonicDecayWithoutGroundSectorCancellation ∧
        source = .hastingsKoma2006ExponentialCorrectedBosonicClustering) ∨
        (claim = .hkRequiredSelfSimilarityAutomaticallyHoldsOnEveryLattice ∧
          source = .hastingsKoma2006ExponentialCorrectedBosonicClustering) ∨
          (claim = .hkSpectralGapInferredFromExponentialClustering ∧
            source = .hastingsKoma2006ExponentialCorrectedBosonicClustering)

def physicalCorrelationInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalCorrelationInterpretiveClaim PhysicalCorrelationSource where
  establishedAt := fun claim source =>
    (claim = .ktSelectedSpinWaveFactorDecayEstablished ∧
        source = .kosterlitzThouless1973SpinWavePowerLaw) ∨
      (claim = .hkSelectedCorrectedPowerLawDecayEstablished ∧
        source = .hastingsKoma2006PowerLawCorrectedBosonicClustering) ∨
        (claim = .hkSelectedCorrectedExponentialDecayEstablished ∧
          source = .hastingsKoma2006ExponentialCorrectedBosonicClustering)

inductive PhysicalCorrelationVolume where
  | firstFiniteLattice
  | secondFiniteLattice
deriving DecidableEq, Repr

inductive PhysicalCorrelationLimitDescription where
  | firstFiniteGroundSector
  | secondFiniteGroundSector
  | infiniteWeakStarGroundSector
deriving DecidableEq, Repr

inductive PhysicalCorrelationLimitProperty where
  | uniformGroundSectorCorrectedDecay
  | unsubtractedBosonicDecay
deriving DecidableEq, Repr

def physicalCorrelationFiniteDescriptionAt :
    PhysicalCorrelationVolume → PhysicalCorrelationLimitDescription
  | .firstFiniteLattice => .firstFiniteGroundSector
  | .secondFiniteLattice => .secondFiniteGroundSector

def physicalHKFiniteVolumeCorrelationLimit :
    FiniteVolumeLimitContext PhysicalCorrelationVolume
      PhysicalCorrelationLimitDescription PhysicalCorrelationLimitProperty where
  finiteDescription := physicalCorrelationFiniteDescriptionAt
  limitingDescription := .infiniteWeakStarGroundSector
  volumeAdmissible := fun volume =>
    volume = .firstFiniteLattice ∨ volume = .secondFiniteLattice
  finiteFamilyAdmissibleFor := fun _ property =>
    property = .uniformGroundSectorCorrectedDecay
  finiteHasPropertyAt := fun description property =>
    (description = .firstFiniteGroundSector ∨
      description = .secondFiniteGroundSector) ∧
        property = .uniformGroundSectorCorrectedDecay
  limitHasPropertyAt := fun description property =>
    description = .infiniteWeakStarGroundSector ∧
      property = .uniformGroundSectorCorrectedDecay
  uniformInVolume := fun _ property =>
    property = .uniformGroundSectorCorrectedDecay
  thermodynamicLimitOf := fun description _ =>
    description = .infiniteWeakStarGroundSector

noncomputable def physicalKTFullCorrelationSubstitution :=
  { physicalKTAlgebraicSpinWaveChannel with
      selectedChannel := PhysicalCorrelationChannel.fullPlanarSpinCorrelation }

noncomputable def physicalKTZeroTemperatureReadout :=
  { physicalKTSpinWaveReadout with temperature := 0 }

noncomputable def physicalKTZeroStiffnessReadout :=
  { physicalKTSpinWaveReadout with spinStiffness := 0 }

noncomputable def physicalHKGaplessExponentialReadout :=
  { physicalHKExponentialReadout with spectralGap := 0 }

noncomputable def physicalHKNonuniformGapReadout :=
  { physicalHKExponentialReadout with uniformFiniteVolumeGap := false }

noncomputable def physicalHKNoWeakStarLimitReadout :=
  { physicalHKExponentialReadout with weakStarThermodynamicLimit := false }

noncomputable def physicalHKWrongDressedRateReadout :=
  { physicalHKExponentialReadout with effectiveRate := 2 }

noncomputable def physicalHKPowerLawAsExponentialReadout :=
  { physicalHKExponentialReadout with
      interactionBranch := .powerLawQuantumInteraction }

noncomputable def physicalHKRawBosonicSubstitution :=
  { physicalHKExponentialCorrectedBosonicChannel with
      selectedChannel := PhysicalCorrelationChannel.unsubtractedBosonicCorrelation
      correlationNorm := fun separation => 1 + Real.exp (-separation) }

noncomputable def physicalHKCorrectedZeroChannel :=
  { physicalHKExponentialCorrectedBosonicChannel with
      correlationNorm := fun _ => 0 }

noncomputable def physicalHKSymmetryUpgradedReadout :=
  { physicalHKExponentialReadout with
      forwardGroundSectorContribution := 0
      reverseGroundSectorContribution := 0
      selfSimilarCopyCount := 4
      uOneVectorObservable := true }

theorem physical_kt_spin_wave_channel_realizes_nonvacuous_algebraic_decay :
    PhysicalSourceCorrelationDecayAt
      .kosterlitzThouless1973SpinWavePowerLaw
        physicalKTSpinWaveReadout physicalKTAlgebraicSpinWaveChannel := by
  have establishedScope :
      physicalKTAlgebraicSpinWaveChannel.ScopedAlgebraicCorrelationDecayAt := by
    refine ⟨by simp [physicalKTAlgebraicSpinWaveChannel,
      physicalCorrelationValidity], ?_, ?_⟩
    · norm_num [CorrelationDecayDomainAt, physicalKTAlgebraicSpinWaveChannel]
    · refine ⟨by norm_num [physicalKTAlgebraicSpinWaveChannel], ?_⟩
      intro separation outside
      change (1 : Real) < separation at outside
      change 0 ≤ separation ^ (-(1 / 4 : Real)) ∧
        separation ^ (-(1 / 4 : Real)) ≤
          (1 : Real) *
            ((0 : Real) + separation / 1) ^ (-(1 / 4 : Real))
      exact ⟨Real.rpow_nonneg (by linarith) _, by norm_num⟩
  have nonzero :
      physicalKTAlgebraicSpinWaveChannel.correlationNorm 2 ≠ 0 := by
    change (2 : Real) ^ (-(1 / 4 : Real)) ≠ 0
    exact ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  have nonvacuous :=
    physicalKTAlgebraicSpinWaveChannel
      |>.scoped_algebraic_decay_with_nonzero_correlation_is_nonvacuous
        establishedScope 2
          (by norm_num [physicalKTAlgebraicSpinWaveChannel]) nonzero
  refine ⟨rfl, rfl, rfl, Or.inl ?_⟩
  exact ⟨rfl, rfl, by norm_num [physicalKTSpinWaveReadout],
    by norm_num [physicalKTSpinWaveReadout],
    by norm_num [physicalKTAlgebraicSpinWaveChannel,
      physicalKTSpinWaveReadout], nonvacuous⟩

theorem physical_hk_power_law_corrected_channel_realizes_nonvacuous_decay :
    PhysicalSourceCorrelationDecayAt
      .hastingsKoma2006PowerLawCorrectedBosonicClustering
        physicalHKPowerLawReadout physicalHKPowerLawCorrectedBosonicChannel := by
  have establishedScope :
      physicalHKPowerLawCorrectedBosonicChannel.ScopedAlgebraicCorrelationDecayAt := by
    refine ⟨by simp [physicalHKPowerLawCorrectedBosonicChannel,
      physicalCorrelationValidity], ?_, ?_⟩
    · norm_num [CorrelationDecayDomainAt,
        physicalHKPowerLawCorrectedBosonicChannel]
    · refine ⟨by norm_num [physicalHKPowerLawCorrectedBosonicChannel], ?_⟩
      intro separation outside
      change (0 : Real) < separation at outside
      change 0 ≤ (1 + separation) ^ (-(2 : Real)) ∧
        (1 + separation) ^ (-(2 : Real)) ≤
          (1 : Real) *
            ((1 : Real) + separation / 1) ^ (-(2 : Real))
      exact ⟨Real.rpow_nonneg (by linarith) _, by norm_num⟩
  have nonzero :
      physicalHKPowerLawCorrectedBosonicChannel.correlationNorm 1 ≠ 0 := by
    change (1 + (1 : Real)) ^ (-(2 : Real)) ≠ 0
    exact ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  have nonvacuous :=
    physicalHKPowerLawCorrectedBosonicChannel
      |>.scoped_algebraic_decay_with_nonzero_correlation_is_nonvacuous
        establishedScope 1
          (by norm_num [physicalHKPowerLawCorrectedBosonicChannel]) nonzero
  refine ⟨rfl, rfl, rfl, Or.inr (Or.inl ?_)⟩
  exact ⟨rfl, rfl,
    by norm_num [PhysicalUniformGroundSectorGapAt, physicalHKPowerLawReadout],
    by
      norm_num [PhysicalGapDressedDecayRatesAt, physicalHKPowerLawReadout]
      rfl,
    by norm_num [physicalHKPowerLawCorrectedBosonicChannel,
      physicalHKPowerLawReadout], nonvacuous⟩

theorem physical_hk_exponential_corrected_channel_realizes_nonvacuous_decay :
    PhysicalSourceCorrelationDecayAt
      .hastingsKoma2006ExponentialCorrectedBosonicClustering
        physicalHKExponentialReadout
          physicalHKExponentialCorrectedBosonicChannel := by
  have establishedScope :
      physicalHKExponentialCorrectedBosonicChannel.ScopedExponentialCorrelationDecayAt := by
    refine ⟨by simp [physicalHKExponentialCorrectedBosonicChannel,
      physicalCorrelationValidity], ?_, ?_⟩
    · norm_num [CorrelationDecayDomainAt,
        physicalHKExponentialCorrectedBosonicChannel]
    · refine ⟨by norm_num [physicalHKExponentialCorrectedBosonicChannel], ?_⟩
      intro separation _outside
      change 0 ≤ Real.exp (-separation) ∧
        Real.exp (-separation) ≤
          (1 : Real) * Real.exp (-(1 : Real) * separation)
      exact ⟨(Real.exp_pos _).le, by norm_num⟩
  have nonzero :
      physicalHKExponentialCorrectedBosonicChannel.correlationNorm 1 ≠ 0 := by
    change Real.exp (-(1 : Real)) ≠ 0
    exact ne_of_gt (Real.exp_pos _)
  have nonvacuous :=
    physicalHKExponentialCorrectedBosonicChannel
      |>.scoped_exponential_decay_with_nonzero_correlation_is_nonvacuous
        establishedScope 1
          (by norm_num [physicalHKExponentialCorrectedBosonicChannel]) nonzero
  refine ⟨rfl, rfl, rfl, Or.inr (Or.inr ?_)⟩
  exact ⟨rfl, rfl,
    by norm_num [PhysicalUniformGroundSectorGapAt,
      physicalHKExponentialReadout, physicalHKPowerLawReadout],
    by
      norm_num [PhysicalGapDressedDecayRatesAt,
        physicalHKExponentialReadout, physicalHKPowerLawReadout]
      rfl,
    by norm_num [physicalHKExponentialCorrectedBosonicChannel,
      physicalHKExponentialReadout, physicalHKPowerLawReadout], nonvacuous⟩

theorem corrected_bosonic_decay_does_not_remove_a_nonzero_ground_sector_background :
    PhysicalSourceCorrelationDecayAt
          .hastingsKoma2006ExponentialCorrectedBosonicClustering
            physicalHKExponentialReadout
              physicalHKExponentialCorrectedBosonicChannel ∧
      physicalHKExponentialReadout.forwardGroundSectorContribution = 1 ∧
        physicalHKExponentialReadout.reverseGroundSectorContribution = 1 ∧
          ¬Tendsto (fun separation : Real => 1 + Real.exp (-separation))
              atTop (nhds 0) := by
  refine ⟨physical_hk_exponential_corrected_channel_realizes_nonvacuous_decay,
    by norm_num [physicalHKExponentialReadout, physicalHKPowerLawReadout],
    by norm_num [physicalHKExponentialReadout, physicalHKPowerLawReadout], ?_⟩
  have rawLimit :
      Tendsto (fun separation : Real => 1 + Real.exp (-separation))
        atTop (nhds 1) := by
    simpa using
      (tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero)
  intro decay
  have impossible : (1 : Real) = 0 := tendsto_nhds_unique rawLimit decay
  norm_num at impossible

theorem uniform_finite_volume_corrected_bounds_transfer_but_raw_decay_does_not :
    physicalHKFiniteVolumeCorrelationLimit.EstablishedThermodynamicPropertyAt
        .uniformGroundSectorCorrectedDecay ∧
      ¬physicalHKFiniteVolumeCorrelationLimit.limitHasPropertyAt
          .infiniteWeakStarGroundSector .unsubtractedBosonicDecay := by
  have setup :
      physicalHKFiniteVolumeCorrelationLimit.ThermodynamicTransferSetupAt
        .uniformGroundSectorCorrectedDecay := by
    refine ⟨⟨.firstFiniteLattice, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp [physicalHKFiniteVolumeCorrelationLimit]
    · simp [physicalHKFiniteVolumeCorrelationLimit]
    · intro volume _admissible
      cases volume <;>
        simp [physicalHKFiniteVolumeCorrelationLimit,
          physicalCorrelationFiniteDescriptionAt]
    · simp [physicalHKFiniteVolumeCorrelationLimit]
    · simp [physicalHKFiniteVolumeCorrelationLimit]
  have bridge :
      physicalHKFiniteVolumeCorrelationLimit.UniformPropertyTransferBridge := by
    intro property propertySetup
    have selected : property = .uniformGroundSectorCorrectedDecay :=
      propertySetup.2.1
    subst property
    simp [physicalHKFiniteVolumeCorrelationLimit]
  exact ⟨uniform_finite_volume_property_transfers_through_limit_bridge
      physicalHKFiniteVolumeCorrelationLimit
        .uniformGroundSectorCorrectedDecay setup bridge,
    by simp [physicalHKFiniteVolumeCorrelationLimit]⟩

theorem correlation_source_overclaims_remain_epistemically_open :
    physicalCorrelationInterpretationPossibility.TentativeAt
          physicalCorrelationInterpretationEstablishment
            .ktFullCorrelationDecayWithoutVortexFactorization
              .kosterlitzThouless1973SpinWavePowerLaw ∧
      physicalCorrelationInterpretationPossibility.TentativeAt
          physicalCorrelationInterpretationEstablishment
            .hkRawBosonicDecayWithoutGroundSectorCancellation
              .hastingsKoma2006ExponentialCorrectedBosonicClustering ∧
        physicalCorrelationInterpretationPossibility.TentativeAt
            physicalCorrelationInterpretationEstablishment
              .hkRequiredSelfSimilarityAutomaticallyHoldsOnEveryLattice
                .hastingsKoma2006ExponentialCorrectedBosonicClustering ∧
          physicalCorrelationInterpretationPossibility.TentativeAt
              physicalCorrelationInterpretationEstablishment
                .hkSpectralGapInferredFromExponentialClustering
                  .hastingsKoma2006ExponentialCorrectedBosonicClustering := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalCorrelationInterpretationPossibility,
    physicalCorrelationInterpretationEstablishment]

theorem correlation_decay_distinguishes_spin_waves_corrected_ground_sectors_interaction_tails_and_thermodynamic_scope :
    physicalKTAlgebraicSpinWaveChannel.selectedDescription ≠
        physicalHKPowerLawCorrectedBosonicChannel.selectedDescription ∧
      physicalKTAlgebraicSpinWaveChannel.selectedChannel ≠
          physicalHKExponentialCorrectedBosonicChannel.selectedChannel ∧
        physicalKTAlgebraicSpinWaveChannel.algebraicExponent = 1 / 4 ∧
          physicalHKPowerLawCorrectedBosonicChannel.algebraicExponent = 2 ∧
            physicalHKExponentialCorrectedBosonicChannel.exponentialRate = 1 ∧
              physicalHKExponentialReadout.groundSectorDegeneracy = 2 ∧
                physicalCorrelationSourceBridgeAt
                    .kosterlitzThouless1973SpinWavePowerLaw
                      .ktFullCorrelationNeedsSeparateVortexFactorization ∧
                  ¬physicalCorrelationSourceBridgeAt
                      .kosterlitzThouless1973SpinWavePowerLaw
                        .hkGroundSectorProjectorContributionIsExplicitlySubtracted ∧
                    physicalCorrelationSourceBridgeAt
                        .hastingsKoma2006PowerLawCorrectedBosonicClustering
                          .hkPowerLawInteractionProducesDressedAlgebraicTail ∧
                      ¬physicalCorrelationSourceBridgeAt
                          .hastingsKoma2006PowerLawCorrectedBosonicClustering
                            .hkExponentialInteractionProducesDressedExponentialTail ∧
                        physicalCorrelationSourceBridgeAt
                            .hastingsKoma2006ExponentialCorrectedBosonicClustering
                              .hkExponentialInteractionProducesDressedExponentialTail ∧
                          physicalCorrelationSourceBridgeAt
                              .hastingsKoma2006ExponentialCorrectedBosonicClustering
                                .hkCommutingBosonicRawCorrelationNeedsAdditionalCancellation ∧
                            ¬PhysicalSourceCorrelationDecayAt
                                .kosterlitzThouless1973SpinWavePowerLaw
                                  physicalKTSpinWaveReadout
                                    physicalKTFullCorrelationSubstitution ∧
                              ¬PhysicalSourceCorrelationDecayAt
                                  .kosterlitzThouless1973SpinWavePowerLaw
                                    physicalKTZeroTemperatureReadout
                                      physicalKTAlgebraicSpinWaveChannel ∧
                                ¬PhysicalSourceCorrelationDecayAt
                                    .kosterlitzThouless1973SpinWavePowerLaw
                                      physicalKTZeroStiffnessReadout
                                        physicalKTAlgebraicSpinWaveChannel ∧
                                  ¬PhysicalSourceCorrelationDecayAt
                                      .hastingsKoma2006ExponentialCorrectedBosonicClustering
                                        physicalHKGaplessExponentialReadout
                                          physicalHKExponentialCorrectedBosonicChannel ∧
                                    ¬PhysicalSourceCorrelationDecayAt
                                        .hastingsKoma2006ExponentialCorrectedBosonicClustering
                                          physicalHKNonuniformGapReadout
                                            physicalHKExponentialCorrectedBosonicChannel ∧
                                      ¬PhysicalSourceCorrelationDecayAt
                                          .hastingsKoma2006ExponentialCorrectedBosonicClustering
                                            physicalHKNoWeakStarLimitReadout
                                              physicalHKExponentialCorrectedBosonicChannel ∧
                                        ¬PhysicalSourceCorrelationDecayAt
                                            .hastingsKoma2006ExponentialCorrectedBosonicClustering
                                              physicalHKWrongDressedRateReadout
                                                physicalHKExponentialCorrectedBosonicChannel ∧
                                          ¬PhysicalSourceCorrelationDecayAt
                                              .hastingsKoma2006ExponentialCorrectedBosonicClustering
                                                physicalHKPowerLawAsExponentialReadout
                                                  physicalHKExponentialCorrectedBosonicChannel ∧
                                            ¬PhysicalSourceCorrelationDecayAt
                                                .hastingsKoma2006ExponentialCorrectedBosonicClustering
                                                  physicalHKExponentialReadout
                                                    physicalHKRawBosonicSubstitution ∧
                                              ¬PhysicalSourceCorrelationDecayAt
                                                  .hastingsKoma2006ExponentialCorrectedBosonicClustering
                                                    physicalHKExponentialReadout
                                                      physicalHKCorrectedZeroChannel ∧
                                                ¬PhysicalRawBosonicDecayUpgradeAt
                                                    physicalHKExponentialReadout ∧
                                                  PhysicalRawBosonicDecayUpgradeAt
                                                      physicalHKSymmetryUpgradedReadout ∧
                                                    PhysicalSourceCorrelationDecayAt
                                                        .kosterlitzThouless1973SpinWavePowerLaw
                                                          physicalKTSpinWaveReadout
                                                            physicalKTAlgebraicSpinWaveChannel ∧
                                                      PhysicalSourceCorrelationDecayAt
                                                          .hastingsKoma2006PowerLawCorrectedBosonicClustering
                                                            physicalHKPowerLawReadout
                                                              physicalHKPowerLawCorrectedBosonicChannel ∧
                                                        PhysicalSourceCorrelationDecayAt
                                                            .hastingsKoma2006ExponentialCorrectedBosonicClustering
                                                              physicalHKExponentialReadout
                                                                physicalHKExponentialCorrectedBosonicChannel := by
  have actualKT := physical_kt_spin_wave_channel_realizes_nonvacuous_algebraic_decay
  have actualPower :=
    physical_hk_power_law_corrected_channel_realizes_nonvacuous_decay
  have actualExponential :=
    physical_hk_exponential_corrected_channel_realizes_nonvacuous_decay
  simp [PhysicalSourceCorrelationDecayAt,
    physicalCorrelationSourceDescriptionAt, physicalCorrelationSourceRegimeAt,
    physicalCorrelationSourceChannelAt, PhysicalUniformGroundSectorGapAt,
    PhysicalGapDressedDecayRatesAt, PhysicalRawBosonicDecayUpgradeAt,
    NonvacuousAlgebraicCorrelationDecayAt,
    NonvacuousExponentialCorrelationDecayAt,
    physicalCorrelationSourceBridgeAt, physicalCorrelationSourceBridges,
    physicalKTSpinWaveReadout, physicalHKPowerLawReadout,
    physicalHKExponentialReadout, physicalKTAlgebraicSpinWaveChannel,
    physicalHKPowerLawCorrectedBosonicChannel,
    physicalHKExponentialCorrectedBosonicChannel,
    physicalKTFullCorrelationSubstitution,
    physicalKTZeroTemperatureReadout, physicalKTZeroStiffnessReadout,
    physicalHKGaplessExponentialReadout, physicalHKNonuniformGapReadout,
    physicalHKNoWeakStarLimitReadout, physicalHKWrongDressedRateReadout,
    physicalHKPowerLawAsExponentialReadout, physicalHKRawBosonicSubstitution,
    physicalHKCorrectedZeroChannel, physicalHKSymmetryUpgradedReadout]
  refine ⟨?_, ?_, ?_⟩
  · simpa [PhysicalSourceCorrelationDecayAt,
      physicalCorrelationSourceDescriptionAt,
      physicalCorrelationSourceRegimeAt, physicalCorrelationSourceChannelAt,
      physicalKTAlgebraicSpinWaveChannel, physicalKTSpinWaveReadout,
      NonvacuousAlgebraicCorrelationDecayAt] using actualKT
  · simpa [PhysicalSourceCorrelationDecayAt,
      physicalCorrelationSourceDescriptionAt,
      physicalCorrelationSourceRegimeAt, physicalCorrelationSourceChannelAt,
      PhysicalUniformGroundSectorGapAt, PhysicalGapDressedDecayRatesAt,
      physicalHKPowerLawCorrectedBosonicChannel, physicalHKPowerLawReadout,
      NonvacuousAlgebraicCorrelationDecayAt] using actualPower
  · simpa [PhysicalSourceCorrelationDecayAt,
      physicalCorrelationSourceDescriptionAt,
      physicalCorrelationSourceRegimeAt, physicalCorrelationSourceChannelAt,
      PhysicalUniformGroundSectorGapAt, PhysicalGapDressedDecayRatesAt,
      physicalHKExponentialCorrectedBosonicChannel,
      physicalHKExponentialReadout, physicalHKPowerLawReadout,
      NonvacuousExponentialCorrelationDecayAt] using actualExponential

end Countermodels

end CorrelationDecayChannelContext

end

end PhysicsLogic.Framework
