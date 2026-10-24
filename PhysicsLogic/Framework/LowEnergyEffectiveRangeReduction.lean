import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.EffectiveTheory
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ReductionAndEmergence
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-Energy Effective-Range Reduction

Bethe 1949 and Blatt-Jackson 1949 independently realize the same narrow
physical inference for short-range neutral S-wave scattering. A valid
low-energy setup admits a controlled zero-energy reference and defines the
scattering length. A paper-local reduction then returns the effective-range
definition and two-parameter phase law as sibling outputs. A separate
higher-order assessment can establish accuracy in the selected regime while
leaving the detailed interaction shape unresolved.

The two papers do not share a derivation mechanism. Bethe uses an exact
finite-range comparison identity followed by a controlled interior-wave
replacement. Blatt and Jackson use Schwinger's stationary scattering
functional and the quadratic error of a zero-energy trial wave. The generic
route keeps radial integrals, variational functionals, potentials, Coulomb
functions, and experimental fits paper-local; its source-qualified finite
readouts retain their physical phase laws, nonzero shape remainders, bound
state approximations, distinct potential families, charged-channel scope,
and unresolved experimental or tensor-force qualifications.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.EffectiveTheory
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.ScaleAndRegime

/-!
Bethe 1949, pp. 39-40, (12)-(16), and Blatt-Jackson 1949, pp. 19 and 22,
independently use a low-energy phase expansion with a fourth-order remainder.
The shared statement keeps its uniform constants, positive-momentum approach,
and actual limiting coefficients. Radial comparison, stationary functionals,
and the calculation establishing the error bound remain paper-local.
-/
namespace EffectiveRangeExpansion

noncomputable section

open Filter PhysicsLogic.Paradigm.ScaleAndRegime
open scoped Topology

def approach : Filter Real := nhdsWithin 0 (Set.Ioi 0)

theorem the_positive_energy_approach_is_nontrivial : approach.NeBot := by
  change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
  infer_instance

theorem the_approach_really_tends_to_zero : Tendsto (fun momentum : Real => momentum) approach (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

def HasQuarticError (approximate target : Real → Real) : Prop :=
  ∃ radius coefficient, 0 < radius ∧ 0 ≤ coefficient ∧
    ∀ momentum, 0 < momentum → momentum < radius →
      |approximate momentum - target momentum| ≤ coefficient * momentum ^ 4

/-- The quadratic limit also determines the constant coefficient on the
positive-momentum approach. No value at zero or extra continuity is required. -/
def HasFirstTwoCoefficients (phase : Real → Real) (constant quadratic : Real) : Prop :=
  Tendsto (fun momentum => (phase momentum - constant) / momentum ^ 2) approach (𝓝 quadratic)

theorem HasFirstTwoCoefficients.constant_limit
    {phase : Real → Real} {constant quadratic : Real}
    (coefficients : HasFirstTwoCoefficients phase constant quadratic) :
    Tendsto phase approach (𝓝 constant) := by
  have positive : ∀ᶠ momentum in approach, 0 < momentum := self_mem_nhdsWithin
  have equal : (fun momentum =>
      (phase momentum - constant) / momentum ^ 2 * momentum ^ 2) =ᶠ[approach]
        (fun momentum => phase momentum - constant) := by
    filter_upwards [positive] with momentum h
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt h))
  have difference : Tendsto (fun momentum => phase momentum - constant) approach (𝓝 0) := by
    simpa using (coefficients.mul (the_approach_really_tends_to_zero.pow 2)).congr' equal
  simpa using difference.const_add constant

/-- Exact preservation of the former two-limit specification, for every real
function, not just an analytic phase function or a controlled remainder. -/
theorem first_two_coefficients_iff_explicit_limits
    (phase : Real → Real) (constant quadratic : Real) :
    HasFirstTwoCoefficients phase constant quadratic ↔
      Tendsto phase approach (𝓝 constant) ∧
        Tendsto (fun momentum => (phase momentum - constant) / momentum ^ 2)
          approach (𝓝 quadratic) :=
  ⟨fun coefficients => ⟨coefficients.constant_limit, coefficients⟩, fun limits => limits.2⟩

def scaledPhaseContext : ApproximationContext (Real → Real) (Set Real) Real Real Real where
  predictions :=
    { observableIn := fun momentum band => momentum ∈ band
      predicts := fun phase momentum value => value = phase momentum / momentum ^ 4 }
  validity := { validAt := fun _ band => ∀ momentum ∈ band, 0 < momentum }
  agreesWithin := fun coefficient left right => |left - right| ≤ coefficient

theorem a_quartic_bound_realizes_controlled_approximation
    (approximate target : Real → Real) (radius coefficient : Real) (positive : 0 < radius)
    (bound : ∀ momentum, 0 < momentum → momentum < radius →
      |approximate momentum - target momentum| ≤ coefficient * momentum ^ 4) :
    scaledPhaseContext.ControlledApproximation approximate target (Set.Ioo 0 radius)
      (fun _ => True) coefficient := by
  refine ⟨fun _ physical => physical.1, fun _ physical => physical.1,
    ⟨radius / 2, target (radius / 2) / (radius / 2) ^ 4, trivial,
      ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
  intro momentum _selected physical value predicted
  change value = target momentum / momentum ^ 4 at predicted
  subst value
  refine ⟨approximate momentum / momentum ^ 4, rfl, ?_⟩
  change |approximate momentum / momentum ^ 4 - target momentum / momentum ^ 4| ≤ coefficient
  rw [← sub_div, abs_div, abs_of_nonneg (pow_nonneg physical.1.le 4)]
  exact (div_le_iff₀ (pow_pos physical.1 4)).2 (bound momentum physical.1 physical.2)

theorem controlled_approximation_recovers_the_quartic_bound
    (approximate target : Real → Real) (radius coefficient : Real)
    (controlled : scaledPhaseContext.ControlledApproximation approximate target (Set.Ioo 0 radius)
      (fun _ => True) coefficient) :
    ∀ momentum, 0 < momentum → momentum < radius →
      |approximate momentum - target momentum| ≤ coefficient * momentum ^ 4 := by
  intro momentum positive small
  obtain ⟨value, predicted, bound⟩ := controlled.2.2.2 momentum trivial ⟨positive, small⟩
    (target momentum / momentum ^ 4) rfl
  change value = approximate momentum / momentum ^ 4 at predicted
  subst value
  change |approximate momentum / momentum ^ 4 - target momentum / momentum ^ 4| ≤ coefficient at bound
  rw [← sub_div, abs_div, abs_of_nonneg (pow_nonneg positive.le 4)] at bound
  exact (div_le_iff₀ (pow_pos positive 4)).mp bound

theorem independent_quartic_errors_compose_through_the_shared_paradigm
    (approximate intermediate target : Real → Real)
    (first : HasQuarticError approximate intermediate)
    (second : HasQuarticError intermediate target) : HasQuarticError approximate target := by
  obtain ⟨firstRadius, firstCoefficient, firstPositive, firstNonnegative, firstBound⟩ := first
  obtain ⟨secondRadius, secondCoefficient, secondPositive, secondNonnegative, secondBound⟩ := second
  have positive : 0 < min firstRadius secondRadius := lt_min firstPositive secondPositive
  have firstControlled := a_quartic_bound_realizes_controlled_approximation approximate intermediate
    (min firstRadius secondRadius) firstCoefficient positive (fun momentum hpos hsmall =>
      firstBound momentum hpos (lt_of_lt_of_le hsmall (min_le_left _ _)))
  have secondControlled := a_quartic_bound_realizes_controlled_approximation intermediate target
    (min firstRadius secondRadius) secondCoefficient positive (fun momentum hpos hsmall =>
      secondBound momentum hpos (lt_of_lt_of_le hsmall (min_le_right _ _)))
  have combined := controlled_approximations_compose_with_an_explicit_accuracy_rule
    scaledPhaseContext approximate intermediate target (Set.Ioo 0 (min firstRadius secondRadius))
    (fun _ => True) firstCoefficient secondCoefficient (firstCoefficient + secondCoefficient)
    firstControlled secondControlled (fun left middle right firstAgreement secondAgreement =>
      (abs_sub_le left middle right).trans (add_le_add firstAgreement secondAgreement))
  exact ⟨min firstRadius secondRadius, firstCoefficient + secondCoefficient, positive,
    add_nonneg firstNonnegative secondNonnegative,
    controlled_approximation_recovers_the_quartic_bound approximate target _ _ combined⟩

theorem reversing_the_comparison_preserves_the_quartic_error
    (approximate target : Real → Real) (controlled : HasQuarticError approximate target) :
    HasQuarticError target approximate := by
  obtain ⟨radius, coefficient, positive, nonnegative, bound⟩ := controlled
  refine ⟨radius, coefficient, positive, nonnegative, ?_⟩
  intro momentum hpos hsmall
  simpa only [abs_sub_comm] using bound momentum hpos hsmall

theorem every_positive_control_radius_contains_the_actual_approach (radius : Real) (positive : 0 < radius) :
    ∀ᶠ momentum in approach, 0 < momentum ∧ momentum < radius := by
  have inDomain : ∀ᶠ momentum in approach, 0 < momentum := self_mem_nhdsWithin
  have small : ∀ᶠ momentum in approach, momentum < radius :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds positive)
  exact Filter.Eventually.and inDomain small

theorem a_quartic_remainder_determines_the_first_two_actual_coefficients
    (phase : Real → Real) (constant quadratic : Real)
    (remainder : HasQuarticError phase (fun momentum => constant + quadratic * momentum ^ 2)) :
    HasFirstTwoCoefficients phase constant quadratic := by
  obtain ⟨radius, coefficient, positive, _nonnegative, bound⟩ := remainder
  have domain := every_positive_control_radius_contains_the_actual_approach radius positive
  have scaledError : Tendsto (fun momentum =>
      (phase momentum - (constant + quadratic * momentum ^ 2)) / momentum ^ 2) approach (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) ?_
      (by simpa using (the_approach_really_tends_to_zero.pow 2).const_mul coefficient)
    filter_upwards [domain] with momentum physical
    rw [abs_div, abs_of_nonneg (sq_nonneg momentum)]
    apply (div_le_iff₀ (sq_pos_of_pos physical.1)).2
    convert bound momentum physical.1 physical.2 using 1
    ring
  have limit := scaledError.const_add quadratic
  have equality : (fun momentum => quadratic +
      (phase momentum - (constant + quadratic * momentum ^ 2)) / momentum ^ 2) =ᶠ[approach]
        (fun momentum => (phase momentum - constant) / momentum ^ 2) := by
    filter_upwards [domain] with momentum physical
    field_simp [ne_of_gt physical.1]
    ring
  simpa using limit.congr' equality


/-- The phase function is k cot(delta), not the phase angle itself. -/
def twoParameterPhaseFunction (inverseLength effectiveRange momentum : Real) : Real :=
  -inverseLength + effectiveRange / 2 * momentum ^ 2

/-- A positive control radius makes the momentum sector inhabited. The
actual coefficient limits follow from this bound; they are not a second
independently supplied clause. The constants are existential, not a chosen
error budget at an arbitrary prediction momentum. -/
def NonvacuousEffectiveRangeExpansionAt
    (phase : Real -> Real) (inverseLength effectiveRange : Real) : Prop :=
  HasQuarticError phase (twoParameterPhaseFunction inverseLength effectiveRange)

/-- Complete equivalence to the former two-clause contract, using the
actual phase rather than coefficients assigned to the reference polynomial. -/
theorem nonvacuous_expansion_iff_control_and_actual_coefficients
    (phase : Real -> Real) (inverseLength effectiveRange : Real) :
    NonvacuousEffectiveRangeExpansionAt phase inverseLength effectiveRange ↔
      HasQuarticError phase (twoParameterPhaseFunction inverseLength effectiveRange) ∧
        HasFirstTwoCoefficients phase (-inverseLength) (effectiveRange / 2) := by
  constructor
  · intro controlled
    exact ⟨controlled, a_quartic_remainder_determines_the_first_two_actual_coefficients
      phase (-inverseLength) (effectiveRange / 2) controlled⟩
  · exact fun retained => retained.1

theorem quartic_control_establishes_nonvacuous_effective_range_expansion
    (phase : Real -> Real) (inverseLength effectiveRange : Real)
    (controlled : HasQuarticError phase (twoParameterPhaseFunction inverseLength effectiveRange)) :
    NonvacuousEffectiveRangeExpansionAt phase inverseLength effectiveRange := controlled

theorem nonvacuous_expansion_has_a_matched_positive_momentum
    (phase : Real -> Real) (inverseLength effectiveRange : Real)
    (expansion : NonvacuousEffectiveRangeExpansionAt phase inverseLength effectiveRange) :
    ∃ momentum coefficient, 0 < momentum ∧ 0 <= coefficient ∧
      |phase momentum - twoParameterPhaseFunction inverseLength effectiveRange momentum| <=
        coefficient * momentum ^ 4 := by
  obtain ⟨radius, coefficient, positive, nonnegative, bound⟩ := expansion
  exact ⟨radius / 2, coefficient, by linarith, nonnegative,
    bound (radius / 2) (by linarith) (by linarith)⟩

theorem the_actual_effective_range_coefficients_are_unique
    (phase : Real -> Real) (firstInverse secondInverse firstRange secondRange : Real)
    (first : NonvacuousEffectiveRangeExpansionAt phase firstInverse firstRange)
    (second : NonvacuousEffectiveRangeExpansionAt phase secondInverse secondRange) :
    firstInverse = secondInverse ∧ firstRange = secondRange := by
  have first := (nonvacuous_expansion_iff_control_and_actual_coefficients
    phase firstInverse firstRange).mp first
  have second := (nonvacuous_expansion_iff_control_and_actual_coefficients
    phase secondInverse secondRange).mp second
  letI : approach.NeBot := the_positive_energy_approach_is_nontrivial
  have sameConstant : -firstInverse = -secondInverse :=
    tendsto_nhds_unique first.2.constant_limit second.2.constant_limit
  have sameInverse : firstInverse = secondInverse := by linarith
  subst secondInverse
  have sameQuadratic : firstRange / 2 = secondRange / 2 :=
    tendsto_nhds_unique first.2 second.2
  exact ⟨rfl, by linarith⟩

end

/-! These scalar controls test the error contract; no fixed-potential
realization or measured nuclear parameter is asserted. -/
namespace Countermodels

noncomputable section

def cubicPhase (momentum : Real) : Real := -3 + 2 * momentum ^ 2 + momentum ^ 3

theorem the_cubic_phase_has_the_first_two_actual_coefficients :
    HasFirstTwoCoefficients cubicPhase (-3) 2 := by
  have domain := every_positive_control_radius_contains_the_actual_approach 1 (by norm_num)
  have quotient : (fun momentum => (cubicPhase momentum - (-3)) / momentum ^ 2) =ᶠ[approach]
      (fun momentum => 2 + momentum) := by
    filter_upwards [domain] with momentum physical
    dsimp [cubicPhase]
    field_simp [ne_of_gt physical.1]
    ring
  simpa [HasFirstTwoCoefficients] using
    (the_approach_really_tends_to_zero.const_add 2).congr' quotient.symm

theorem exact_first_coefficients_do_not_give_quartic_control :
    HasFirstTwoCoefficients cubicPhase (-3) 2 ∧
      ¬HasQuarticError cubicPhase (twoParameterPhaseFunction 3 4) := by
  refine ⟨the_cubic_phase_has_the_first_two_actual_coefficients, ?_⟩
  rintro ⟨radius, coefficient, positive, nonnegative, controlled⟩
  let momentum := min radius (1 / (coefficient + 1)) / 2
  have inversePositive : 0 < 1 / (coefficient + 1) := one_div_pos.mpr (by linarith)
  have minimumPositive : 0 < min radius (1 / (coefficient + 1)) := lt_min positive inversePositive
  have momentumPositive : 0 < momentum := half_pos minimumPositive
  have momentumSmall : momentum < radius :=
    lt_of_lt_of_le (half_lt_self minimumPositive) (min_le_left _ _)
  have inverseSmall : momentum < 1 / (coefficient + 1) :=
    lt_of_lt_of_le (half_lt_self minimumPositive) (min_le_right _ _)
  have scaled : momentum * (coefficient + 1) < 1 :=
    (lt_div_iff₀ (by linarith : 0 < coefficient + 1)).mp inverseSmall
  have error := controlled momentum momentumPositive momentumSmall
  have residual : cubicPhase momentum - twoParameterPhaseFunction 3 4 momentum = momentum ^ 3 := by
    dsimp [cubicPhase, twoParameterPhaseFunction]
    ring
  rw [residual, abs_of_pos (pow_pos momentumPositive 3)] at error
  have impossible : 0 < momentum ^ 3 * (1 - coefficient * momentum) :=
    mul_pos (pow_pos momentumPositive 3) (by nlinarith)
  nlinarith

def quarticPhase (momentum : Real) : Real := twoParameterPhaseFunction 3 4 momentum + momentum ^ 4

theorem a_controlled_expansion_retains_a_nonzero_shape_remainder :
    NonvacuousEffectiveRangeExpansionAt quarticPhase 3 4 ∧
      quarticPhase (1 / 2) ≠ twoParameterPhaseFunction 3 4 (1 / 2) := by
  refine ⟨quartic_control_establishes_nonvacuous_effective_range_expansion _ _ _ ?_, ?_⟩
  · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro momentum positive _small
    simp [quarticPhase, abs_of_nonneg (pow_nonneg positive.le 4)]
  · norm_num [quarticPhase, twoParameterPhaseFunction]

end

end Countermodels

end EffectiveRangeExpansion

universe
  uChannel uEnergy uRegime uParameterization uTheory uWorld uDerivation

/-- The selected short-range scattering data before effective reduction. -/
structure ShortRangeScatteringDescription
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime) where
  channel : Channel
  zeroEnergy : Energy
  selectedEnergy : Energy
  regime : Regime

/-- The selected two-parameter low-energy description. -/
structure TwoParameterEffectiveRangeDescription
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Parameterization : Type uParameterization) where
  channel : Channel
  selectedEnergy : Energy
  regime : Regime
  twoParameterLaw : Parameterization

/--
The controlled phase behavior obtained from the selected effective-range law.
This proof-free type contains no phase-law, correction, or shape-resolution
proposition.
-/
structure ControlledEffectiveRangePhaseBehavior
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Parameterization : Type uParameterization) where
  channel : Channel
  selectedEnergy : Energy
  regime : Regime
  twoParameterLaw : Parameterization

/--
Proof-free data selected from one effective-range reduction. Besides the five
physical indices, the model retains exactly the eleven proposition-valued
relation families used by the shared route.
-/
structure EffectiveRangeReductionCalculationModel
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Parameterization : Type uParameterization) where
  channel : Channel
  zeroEnergy : Energy
  selectedEnergy : Energy
  regime : Regime
  twoParameterLaw : Parameterization
  validAt : (Channel × Energy) → Regime → Prop
  neutralSWaveChannelAt : Channel → Regime → Prop
  shortRangeInteractionAt : Channel → Regime → Prop
  lowEnergyRelativeToInteractionRangeAt :
    Channel → Energy → Regime → Prop
  zeroEnergyReferenceControlledAt :
    Channel → Energy → Energy → Regime → Prop
  scatteringLengthDefinedAt : Channel → Regime → Prop
  effectiveRangeDefinedAt : Channel → Regime → Prop
  twoParameterPhaseLawObtainedAt :
    Parameterization → Channel → Energy → Regime → Prop
  higherOrderCorrectionCalculatedAt :
    Channel → Energy → Regime → Prop
  higherOrderCorrectionSmallAt :
    Channel → Energy → Regime → Prop
  detailedInteractionShapeResolvedAt :
    Channel → Energy → Regime → Prop

/--
Proof-free source description of one paper-local effective-range derivation.
It retains the exact selected model and a typed derivation token, but no
calculation proof, reduced output, or controlled-behavior conclusion.
-/
structure EffectiveRangeReductionSourceDescription
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Parameterization : Type uParameterization)
    (Derivation : Type uDerivation) where
  model :
    EffectiveRangeReductionCalculationModel
      Channel Energy Regime Parameterization
  sourceDerivation : Derivation

/--
Source-sensitive structural-explanation constraint for one selected
low-energy scattering problem. It retains the proof-free short-range
description, one typed paper derivation, and its proposition-valued
realization relation, but no reduced law, controlled behavior, or endpoint.
-/
structure EffectiveRangeReductionExplanationSourceConstraint
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  shortRangeScattering :
    ShortRangeScatteringDescription Channel Energy Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

structure EffectiveRangeReductionTheory
    (Theory : Type uTheory)
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Parameterization : Type uParameterization) where
  theory : Theory
  calculation :
    EffectiveRangeReductionCalculationModel
      Channel Energy Regime Parameterization

structure EffectiveRangeReductionWorld
    (World : Type uWorld)
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Parameterization : Type uParameterization) where
  world : World
  calculation :
    EffectiveRangeReductionCalculationModel
      Channel Energy Regime Parameterization

inductive EffectiveRangeReductionClaim where
  | selectedEffectiveRangeReductionSemantics
  | selectedLowEnergySetup
  | zeroEnergyReferenceCalculation
  | zeroEnergyReferenceControlled
  | scatteringLengthDefined
  | effectiveRangeDefined
  | twoParameterReductionCalculation
  | twoParameterLawObtained
  | establishedTwoParameterLaw
  | higherOrderAssessment
  | correctionSmall
  | detailedShapeUnresolved
  | establishedReduction
deriving DecidableEq, Repr

/-- Explicit bridges from a selected calculation to theory and world claims. -/
structure EffectiveRangeReductionInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Parameterization : Type uParameterization) where
  theoryUsesEffectiveRangeModel :
    Theory →
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization →
      Prop
  effectiveRangeModelRepresentsWorld :
    EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization →
      World → Prop
  theoryClaim :
    Theory →
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization →
      EffectiveRangeReductionClaim → Prop
  physicalClaim :
    World →
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization →
      EffectiveRangeReductionClaim → Prop

/--
Shared semantics for the repeated low-energy reduction. The meanings of the
parameters and the derivation supplying each calculation remain paper-local.
-/
structure LowEnergyEffectiveRangeContext
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Parameterization : Type uParameterization) where
  selectedChannel : Channel
  selectedZeroEnergy : Energy
  selectedEnergy : Energy
  selectedRegime : Regime
  selectedTwoParameterLaw : Parameterization
  validity : ValidityContext (Channel × Energy) Regime
  neutralSWaveChannelAt : Channel → Regime → Prop
  shortRangeInteractionAt : Channel → Regime → Prop
  lowEnergyRelativeToInteractionRangeAt :
    Channel → Energy → Regime → Prop
  zeroEnergyReferenceControlledAt :
    Channel → Energy → Energy → Regime → Prop
  scatteringLengthDefinedAt : Channel → Regime → Prop
  effectiveRangeDefinedAt : Channel → Regime → Prop
  twoParameterPhaseLawObtainedAt :
    Parameterization → Channel → Energy → Regime → Prop
  higherOrderCorrectionCalculatedAt :
    Channel → Energy → Regime → Prop
  higherOrderCorrectionSmallAt :
    Channel → Energy → Regime → Prop
  detailedInteractionShapeResolvedAt :
    Channel → Energy → Regime → Prop

namespace EffectiveRangeReductionCalculationModel

variable
  {Channel : Type uChannel}
  {Energy : Type uEnergy}
  {Regime : Type uRegime}
  {Parameterization : Type uParameterization}

def LowEnergySetup
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  model.validAt (model.channel, model.selectedEnergy) model.regime ∧
    model.neutralSWaveChannelAt model.channel model.regime ∧
      model.shortRangeInteractionAt model.channel model.regime ∧
        model.lowEnergyRelativeToInteractionRangeAt
          model.channel model.selectedEnergy model.regime

/--
The source-local zero-energy calculation consumes the selected low-energy
setup and returns control of the reference together with the scattering-length
definition. Bethe identifies the scattering length in equation (11), and
Blatt-Jackson identify it from the asymptote of their zero-energy wave before
the effective-range integral is introduced.
-/
def ZeroEnergyReferenceCalculation
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  model.LowEnergySetup →
    model.zeroEnergyReferenceControlledAt
          model.channel model.zeroEnergy model.selectedEnergy model.regime ∧
      model.scatteringLengthDefinedAt model.channel model.regime

/--
The source-local reduction consumes the controlled reference and prior
scattering-length definition, then returns the effective-range definition and
phase law together. The shared order follows both original papers without
inventing a dependency between those two sibling outputs.
-/
def TwoParameterReductionCalculation
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  model.LowEnergySetup →
    model.zeroEnergyReferenceControlledAt
        model.channel model.zeroEnergy model.selectedEnergy model.regime →
      model.scatteringLengthDefinedAt model.channel model.regime →
        model.effectiveRangeDefinedAt model.channel model.regime ∧
          model.twoParameterPhaseLawObtainedAt
            model.twoParameterLaw model.channel model.selectedEnergy
              model.regime

def HigherOrderAssessmentCalculation
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  model.LowEnergySetup →
    model.twoParameterPhaseLawObtainedAt
        model.twoParameterLaw model.channel model.selectedEnergy
          model.regime →
      model.higherOrderCorrectionCalculatedAt
          model.channel model.selectedEnergy model.regime ∧
        model.higherOrderCorrectionSmallAt
            model.channel model.selectedEnergy model.regime ∧
          ¬model.detailedInteractionShapeResolvedAt
            model.channel model.selectedEnergy model.regime

def TechnicalRouteApplicable
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  model.LowEnergySetup ∧
    model.ZeroEnergyReferenceCalculation ∧
      model.TwoParameterReductionCalculation ∧
        model.HigherOrderAssessmentCalculation

/-
The direct physical content of a completed low-energy reduction, without the
context-equality certificate used at paper boundaries. The inhabited setup and
all seven outputs are retained, but the implication-valued calculations that
produced them are not part of the completed result.
-/
def NonvacuousEffectiveRangeReductionAt
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  model.LowEnergySetup ∧
    model.zeroEnergyReferenceControlledAt
        model.channel model.zeroEnergy model.selectedEnergy model.regime ∧
      model.scatteringLengthDefinedAt model.channel model.regime ∧
        model.effectiveRangeDefinedAt model.channel model.regime ∧
          model.twoParameterPhaseLawObtainedAt
              model.twoParameterLaw model.channel model.selectedEnergy
                model.regime ∧
            model.higherOrderCorrectionCalculatedAt
                model.channel model.selectedEnergy model.regime ∧
              model.higherOrderCorrectionSmallAt
                  model.channel model.selectedEnergy model.regime ∧
                ¬model.detailedInteractionShapeResolvedAt
                  model.channel model.selectedEnergy model.regime

/-- Exact source-side data selected by the low-energy reduction. -/
def selectedShortRangeScatteringDescription
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) :
    ShortRangeScatteringDescription Channel Energy Regime where
  channel := model.channel
  zeroEnergy := model.zeroEnergy
  selectedEnergy := model.selectedEnergy
  regime := model.regime

/-- Exact reduced two-parameter description selected by the model. -/
def selectedTwoParameterEffectiveRangeDescription
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) :
    TwoParameterEffectiveRangeDescription
      Channel Energy Regime Parameterization where
  channel := model.channel
  selectedEnergy := model.selectedEnergy
  regime := model.regime
  twoParameterLaw := model.twoParameterLaw

/-- Exact controlled phase behavior selected by the model. -/
def selectedControlledEffectiveRangePhaseBehavior
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) :
    ControlledEffectiveRangePhaseBehavior
      Channel Energy Regime Parameterization where
  channel := model.channel
  selectedEnergy := model.selectedEnergy
  regime := model.regime
  twoParameterLaw := model.twoParameterLaw

/-- The exact model and typed paper-local derivation selected as source. -/
def selectedEffectiveRangeReductionSourceDescription
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation) :
    EffectiveRangeReductionSourceDescription
      Channel Energy Regime Parameterization Derivation where
  model := model
  sourceDerivation := sourceDerivation

/-- Source-sensitive structural constraint selected by this reduction model. -/
def selectedEffectiveRangeReductionExplanationSourceConstraint
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    EffectiveRangeReductionExplanationSourceConstraint
      Channel Energy Regime Derivation where
  shortRangeScattering := model.selectedShortRangeScatteringDescription
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-!
The derivational projection follows the common source order. Realization
requires the inhabited short-range low-energy setup. Source support requires
the calculated zero-energy reference and scattering-length definition. The
reduced description exhibits controlled phase behavior only after the
effective range and two-parameter law are obtained, the higher-order
correction is calculated and small, and detailed interaction shape remains
unresolved.
-/
def toDerivationalReductionContext
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) :
    RealizationContext
      (ShortRangeScatteringDescription Channel Energy Regime)
      (TwoParameterEffectiveRangeDescription
        Channel Energy Regime Parameterization)
      (ControlledEffectiveRangePhaseBehavior
        Channel Energy Regime Parameterization) where
  realizes := fun source reduced =>
    source = model.selectedShortRangeScatteringDescription ∧
      reduced = model.selectedTwoParameterEffectiveRangeDescription ∧
        model.LowEnergySetup
  microSupports := fun source behavior =>
    source = model.selectedShortRangeScatteringDescription ∧
      behavior = model.selectedControlledEffectiveRangePhaseBehavior ∧
        model.zeroEnergyReferenceControlledAt
            model.channel model.zeroEnergy model.selectedEnergy model.regime ∧
          model.scatteringLengthDefinedAt model.channel model.regime
  macroExhibits := fun reduced behavior =>
    reduced = model.selectedTwoParameterEffectiveRangeDescription ∧
      behavior = model.selectedControlledEffectiveRangePhaseBehavior ∧
        model.effectiveRangeDefinedAt model.channel model.regime ∧
          model.twoParameterPhaseLawObtainedAt
              model.twoParameterLaw model.channel model.selectedEnergy
                model.regime ∧
            model.higherOrderCorrectionCalculatedAt
                model.channel model.selectedEnergy model.regime ∧
              model.higherOrderCorrectionSmallAt
                  model.channel model.selectedEnergy model.regime ∧
                ¬model.detailedInteractionShapeResolvedAt
                  model.channel model.selectedEnergy model.regime

/--
One actual source/reduced pair, its derivation bridge, source support, and
controlled reduced behavior. The endpoint deliberately retains failure to
resolve detailed interaction shape.
-/
def DirectEffectiveRangeDerivationalReductionAt
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  model.toDerivationalReductionContext.DerivationBridge ∧
    model.toDerivationalReductionContext.realizes
        model.selectedShortRangeScatteringDescription
          model.selectedTwoParameterEffectiveRangeDescription ∧
      model.toDerivationalReductionContext.microSupports
          model.selectedShortRangeScatteringDescription
            model.selectedControlledEffectiveRangePhaseBehavior ∧
        model.toDerivationalReductionContext.macroExhibits
          model.selectedTwoParameterEffectiveRangeDescription
            model.selectedControlledEffectiveRangePhaseBehavior

/--
The source-ordered reference, reduction, and remainder calculations directly
realize derivational reduction without consuming an established endpoint.
-/
theorem realized_effective_range_route_establishes_derivational_reduction
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    (setup : model.LowEnergySetup)
    (referenceControlled :
      model.zeroEnergyReferenceControlledAt
        model.channel model.zeroEnergy model.selectedEnergy model.regime)
    (scatteringLength :
      model.scatteringLengthDefinedAt model.channel model.regime)
    (reductionCalculation : model.TwoParameterReductionCalculation)
    (higherOrderCalculation : model.HigherOrderAssessmentCalculation) :
    model.DirectEffectiveRangeDerivationalReductionAt := by
  have reduced :=
    reductionCalculation setup referenceControlled scatteringLength
  have higherOrder := higherOrderCalculation setup reduced.2
  refine
    ⟨?_, ⟨rfl, rfl, setup⟩,
      ⟨rfl, rfl, referenceControlled, scatteringLength⟩,
      ⟨rfl, rfl, reduced.1, reduced.2, higherOrder.1,
        higherOrder.2.1, higherOrder.2.2⟩⟩
  intro source reducedDescription behavior realizes supports
  rcases realizes with ⟨rfl, rfl, candidateSetup⟩
  rcases supports with
    ⟨_selectedSource, rfl, candidateReference, candidateLength⟩
  have candidateReduced :=
    reductionCalculation candidateSetup candidateReference candidateLength
  have candidateHigher :=
    higherOrderCalculation candidateSetup candidateReduced.2
  exact
    ⟨rfl, rfl, candidateReduced.1, candidateReduced.2,
      candidateHigher.1, candidateHigher.2.1, candidateHigher.2.2⟩

/-!
The source-sensitive projection has the same reduced description and behavior
as the route-only projection, but its source is the exact selected model plus
one paper-local derivation token. Source support requires that derivation and
all three raw calculation contracts. No completed effective-range output is
stored in the source description.
-/
def toSourceDerivationalReductionContext
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    RealizationContext
      (EffectiveRangeReductionSourceDescription
        Channel Energy Regime Parameterization Derivation)
      (TwoParameterEffectiveRangeDescription
        Channel Energy Regime Parameterization)
      (ControlledEffectiveRangePhaseBehavior
        Channel Energy Regime Parameterization) where
  realizes := fun source reduced =>
    source =
        model.selectedEffectiveRangeReductionSourceDescription
          sourceDerivation ∧
      reduced = model.selectedTwoParameterEffectiveRangeDescription ∧
        model.LowEnergySetup
  microSupports := fun source behavior =>
    source =
        model.selectedEffectiveRangeReductionSourceDescription
          sourceDerivation ∧
      behavior = model.selectedControlledEffectiveRangePhaseBehavior ∧
        derivationObtains sourceDerivation ∧
          model.ZeroEnergyReferenceCalculation ∧
            model.TwoParameterReductionCalculation ∧
              model.HigherOrderAssessmentCalculation
  macroExhibits := fun reduced behavior =>
    reduced = model.selectedTwoParameterEffectiveRangeDescription ∧
      behavior = model.selectedControlledEffectiveRangePhaseBehavior ∧
        model.effectiveRangeDefinedAt model.channel model.regime ∧
          model.twoParameterPhaseLawObtainedAt
              model.twoParameterLaw model.channel model.selectedEnergy
                model.regime ∧
            model.higherOrderCorrectionCalculatedAt
                model.channel model.selectedEnergy model.regime ∧
              model.higherOrderCorrectionSmallAt
                  model.channel model.selectedEnergy model.regime ∧
                ¬model.detailedInteractionShapeResolvedAt
                  model.channel model.selectedEnergy model.regime

/-- Source-sensitive derivational reduction of the selected scattering model. -/
def DirectSourceEffectiveRangeDerivationalReductionAt
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  let context :=
    model.toSourceDerivationalReductionContext
      sourceDerivation derivationObtains
  context.DerivationBridge ∧
    context.realizes
        (model.selectedEffectiveRangeReductionSourceDescription
          sourceDerivation)
        model.selectedTwoParameterEffectiveRangeDescription ∧
      context.microSupports
          (model.selectedEffectiveRangeReductionSourceDescription
            sourceDerivation)
          model.selectedControlledEffectiveRangePhaseBehavior ∧
        context.macroExhibits
          model.selectedTwoParameterEffectiveRangeDescription
            model.selectedControlledEffectiveRangePhaseBehavior

/--
One realized paper derivation and the raw technical route establish the
source-sensitive reduction without consuming an established or nonvacuous
effective-range endpoint.
-/
theorem source_derivation_and_technical_route_realize_effective_range_derivational_reduction
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : model.TechnicalRouteApplicable) :
    model.DirectSourceEffectiveRangeDerivationalReductionAt
      sourceDerivation derivationObtains := by
  rcases route with
    ⟨setup, referenceCalculation, reductionCalculation,
      higherOrderCalculation⟩
  rcases referenceCalculation setup with
    ⟨referenceControlled, scatteringLength⟩
  rcases reductionCalculation setup referenceControlled scatteringLength with
    ⟨effectiveRange, phaseLaw⟩
  rcases higherOrderCalculation setup phaseLaw with
    ⟨higherOrder, correctionSmall, shapeUnresolved⟩
  refine
    ⟨?_, ⟨rfl, rfl, setup⟩,
      ⟨rfl, rfl, sourceRealized, referenceCalculation,
        reductionCalculation, higherOrderCalculation⟩,
      ⟨rfl, rfl, effectiveRange, phaseLaw, higherOrder,
        correctionSmall, shapeUnresolved⟩⟩
  intro source reducedDescription behavior realizes supports
  rcases realizes with ⟨rfl, rfl, candidateSetup⟩
  rcases supports with
    ⟨_sourceEq, rfl, _sourceObtains, candidateReferenceCalculation,
      candidateReductionCalculation, candidateHigherOrderCalculation⟩
  rcases candidateReferenceCalculation candidateSetup with
    ⟨candidateReference, candidateLength⟩
  rcases
      candidateReductionCalculation candidateSetup candidateReference
        candidateLength
    with ⟨candidateRange, candidateLaw⟩
  rcases candidateHigherOrderCalculation candidateSetup candidateLaw with
    ⟨candidateHigherOrder, candidateSmall, candidateUnresolved⟩
  exact
    ⟨rfl, rfl, candidateRange, candidateLaw, candidateHigherOrder,
      candidateSmall, candidateUnresolved⟩

/-- A source-sensitive reduction exposes its paper-local derivation. -/
theorem
    source_effective_range_derivational_reduction_exposes_source_derivation
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (reduction :
      model.DirectSourceEffectiveRangeDerivationalReductionAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation :=
  reduction.2.2.1.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary
effective-range derivational reduction.
-/
theorem
    source_effective_range_derivational_reduction_entails_ordinary_reduction
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (sourceReduction :
      model.DirectSourceEffectiveRangeDerivationalReductionAt
        sourceDerivation derivationObtains) :
    model.DirectEffectiveRangeDerivationalReductionAt := by
  rcases sourceReduction with
    ⟨sourceBridge, sourceRealizes, sourceSupports, sourceExhibits⟩
  rcases sourceRealizes with
    ⟨_selectedSource, _selectedTarget, setup⟩
  rcases sourceSupports with
    ⟨_selectedSourceAgain, _selectedBehavior, sourceRealized,
      referenceCalculation, reductionCalculation,
      higherOrderCalculation⟩
  rcases referenceCalculation setup with
    ⟨referenceControlled, scatteringLength⟩
  refine
    ⟨?_, ⟨rfl, rfl, setup⟩,
      ⟨rfl, rfl, referenceControlled, scatteringLength⟩,
      sourceExhibits⟩
  intro source reducedDescription behavior realizes supports
  rcases realizes with
    ⟨_ordinarySource, targetEq, candidateSetup⟩
  rcases supports with
    ⟨_ordinarySourceAgain, behaviorEq, _candidateReference,
      _candidateLength⟩
  exact
    sourceBridge
      (model.selectedEffectiveRangeReductionSourceDescription
        sourceDerivation)
      reducedDescription behavior
      ⟨rfl, targetEq, candidateSetup⟩
      ⟨rfl, behaviorEq, sourceRealized, referenceCalculation,
        reductionCalculation, higherOrderCalculation⟩

theorem source_effective_range_derivational_reduction_exposes_controlled_behavior
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (reduction :
      model.DirectSourceEffectiveRangeDerivationalReductionAt
        sourceDerivation derivationObtains) :
    (model.toSourceDerivationalReductionContext
      sourceDerivation derivationObtains).macroExhibits
        model.selectedTwoParameterEffectiveRangeDescription
          model.selectedControlledEffectiveRangePhaseBehavior :=
  reduction.2.2.2

/--
The direct order-`k^2` law available before either paper's later shape-term
analysis. It retains the inhabited low-energy setup, controlled zero-energy
reference, both parameter definitions, and the two-parameter phase law, but
assumes no calculated or small higher-order correction and no shape conclusion.
-/
def NonvacuousTwoParameterEffectiveRangeLawAt
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  model.LowEnergySetup ∧
    model.zeroEnergyReferenceControlledAt
        model.channel model.zeroEnergy model.selectedEnergy model.regime ∧
      model.scatteringLengthDefinedAt model.channel model.regime ∧
        model.effectiveRangeDefinedAt model.channel model.regime ∧
          model.twoParameterPhaseLawObtainedAt
            model.twoParameterLaw model.channel model.selectedEnergy
              model.regime

/--
Interpret the selected two-parameter law and its calculated higher-order
correction in the generic truncation-assessment vocabulary. Calculation
completeness retains the inhabited order-`k^2` law and the actual higher-order
calculation. Remainder control is the source-backed smallness of that
correction. The shared route makes no independent empirical-adequacy claim.
-/
def toEffectiveRangeTruncationAssessmentContext
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) :
    TruncationAssessmentContext Parameterization Regime where
  calculationCompleteAt := fun law regime =>
    law = model.twoParameterLaw ∧
      regime = model.regime ∧
        model.NonvacuousTwoParameterEffectiveRangeLawAt ∧
          model.higherOrderCorrectionCalculatedAt
            model.channel model.selectedEnergy model.regime
  remainderControlledAt := fun law regime =>
    law = model.twoParameterLaw ∧
      regime = model.regime ∧
        model.higherOrderCorrectionSmallAt
          model.channel model.selectedEnergy model.regime
  empiricallyAdequateAt := fun _ _ => False

/--
A completed shared effective-range reduction realizes a controlled finite
truncation. This conclusion uses only the calculated and small higher-order
correction; it does not infer empirical adequacy or interaction-shape
determination.
-/
theorem nonvacuous_effective_range_reduction_realizes_controlled_truncation
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    (established : model.NonvacuousEffectiveRangeReductionAt) :
    model.toEffectiveRangeTruncationAssessmentContext.ControlledAt
      model.twoParameterLaw model.regime := by
  rcases established with
    ⟨setup, referenceControlled, scatteringLength, effectiveRange, law,
      higherOrder, correctionSmall, _shapeUnresolved⟩
  exact
    ⟨⟨rfl, rfl,
        ⟨setup, referenceControlled, scatteringLength, effectiveRange,
          law⟩,
        higherOrder⟩,
      ⟨rfl, rfl, correctionSmall⟩⟩

end EffectiveRangeReductionCalculationModel

namespace LowEnergyEffectiveRangeContext

variable
  {Channel : Type uChannel}
  {Energy : Type uEnergy}
  {Regime : Type uRegime}
  {Parameterization : Type uParameterization}
  (context :
    LowEnergyEffectiveRangeContext
      Channel Energy Regime Parameterization)

def modelAt
    (channel : Channel) (zeroEnergy selectedEnergy : Energy)
    (regime : Regime) (twoParameterLaw : Parameterization) :
    EffectiveRangeReductionCalculationModel
      Channel Energy Regime Parameterization where
  channel := channel
  zeroEnergy := zeroEnergy
  selectedEnergy := selectedEnergy
  regime := regime
  twoParameterLaw := twoParameterLaw
  validAt := context.validity.validAt
  neutralSWaveChannelAt := context.neutralSWaveChannelAt
  shortRangeInteractionAt := context.shortRangeInteractionAt
  lowEnergyRelativeToInteractionRangeAt :=
    context.lowEnergyRelativeToInteractionRangeAt
  zeroEnergyReferenceControlledAt :=
    context.zeroEnergyReferenceControlledAt
  scatteringLengthDefinedAt := context.scatteringLengthDefinedAt
  effectiveRangeDefinedAt := context.effectiveRangeDefinedAt
  twoParameterPhaseLawObtainedAt :=
    context.twoParameterPhaseLawObtainedAt
  higherOrderCorrectionCalculatedAt :=
    context.higherOrderCorrectionCalculatedAt
  higherOrderCorrectionSmallAt :=
    context.higherOrderCorrectionSmallAt
  detailedInteractionShapeResolvedAt :=
    context.detailedInteractionShapeResolvedAt

/--
The unique reduction model fixed by the context's five selected physical
values and eleven route-defining relation families.
-/
def selectedModel :
    EffectiveRangeReductionCalculationModel
      Channel Energy Regime Parameterization :=
  context.modelAt
    context.selectedChannel context.selectedZeroEnergy context.selectedEnergy
      context.selectedRegime context.selectedTwoParameterLaw

/--
Exact reduction semantics requires the supplied model to be the unique model
selected by the context, rather than one reconstructed from its own indices.
-/
def SelectedEffectiveRangeReductionSemanticsAt
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  model = context.selectedModel

/--
The exact pre-output setup used for theory/model/world grounding. It fixes the
context-selected model and requires validity, a neutral S-wave channel, a
short-range interaction, and the selected low-energy regime, but assumes none
of the controlled-reference, two-parameter, or higher-order outputs.
-/
def SelectedLowEnergyEffectiveRangeSetupAt
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  context.SelectedEffectiveRangeReductionSemanticsAt model ∧
    model.LowEnergySetup

def TwoParameterEffectiveRangeRouteApplicableAt
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  context.SelectedEffectiveRangeReductionSemanticsAt model ∧
    model.LowEnergySetup ∧
      model.ZeroEnergyReferenceCalculation ∧
        model.TwoParameterReductionCalculation

def EstablishedTwoParameterEffectiveRangeLawAt
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  context.SelectedEffectiveRangeReductionSemanticsAt model ∧
    model.NonvacuousTwoParameterEffectiveRangeLawAt

theorem established_two_parameter_law_iff_selected_and_nonvacuous
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization} :
    context.EstablishedTwoParameterEffectiveRangeLawAt model ↔
      context.SelectedEffectiveRangeReductionSemanticsAt model ∧
        model.NonvacuousTwoParameterEffectiveRangeLawAt :=
  Iff.rfl

def EffectiveRangeReductionRouteApplicableAt
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  context.SelectedEffectiveRangeReductionSemanticsAt model ∧
    model.TechnicalRouteApplicable

/--
Ordinary structural semantics for one selected controlled effective-range
reduction. Satisfaction requires the complete raw source-ordered route from
the proof-free short-range description; the explained phenomenon is the
controlled phase behavior at the same selected model.
-/
def toStructuralExplanationContext
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) :
    StructuralExplanationContext
      (EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
      (ShortRangeScatteringDescription Channel Energy Regime)
      (ControlledEffectiveRangePhaseBehavior
        Channel Energy Regime Parameterization)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedShortRangeScatteringDescription ∧
        scope = () ∧
          context.EffectiveRangeReductionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedControlledEffectiveRangePhaseBehavior ∧
        scope = () ∧
          candidate.NonvacuousEffectiveRangeReductionAt

/-- Ordinary structural explanation of one controlled effective-range route. -/
def DirectStructuralEffectiveRangeReductionExplanationAt
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedControlledEffectiveRangePhaseBehavior ()

/--
Source-sensitive structural semantics for one controlled effective-range
route. The source constraint adds one typed paper derivation without storing
the reduced law, controlled behavior, established endpoint, or derivational
reduction.
-/
def toSourceStructuralExplanationContext
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
      (EffectiveRangeReductionExplanationSourceConstraint
        Channel Energy Regime Derivation)
      (ControlledEffectiveRangePhaseBehavior
        Channel Energy Regime Parameterization)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedEffectiveRangeReductionExplanationSourceConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            context.EffectiveRangeReductionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedControlledEffectiveRangePhaseBehavior ∧
        scope = () ∧
          candidate.NonvacuousEffectiveRangeReductionAt

/-- Source-sensitive explanation of one controlled effective-range route. -/
def DirectSourceStructuralEffectiveRangeReductionExplanationAt
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedControlledEffectiveRangePhaseBehavior ()

def EstablishedEffectiveRangeReductionAt
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  context.SelectedEffectiveRangeReductionSemanticsAt model ∧
    model.NonvacuousEffectiveRangeReductionAt

theorem established_reduction_iff_selected_and_nonvacuous
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization} :
    context.EstablishedEffectiveRangeReductionAt model ↔
      context.SelectedEffectiveRangeReductionSemanticsAt model ∧
        model.NonvacuousEffectiveRangeReductionAt :=
  Iff.rfl

def SharedClaimHoldsAt
    (calculation :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) :
    EffectiveRangeReductionClaim → Prop
  | .selectedEffectiveRangeReductionSemantics =>
      context.SelectedEffectiveRangeReductionSemanticsAt calculation
  | .selectedLowEnergySetup =>
      calculation.LowEnergySetup
  | .zeroEnergyReferenceCalculation =>
      calculation.ZeroEnergyReferenceCalculation
  | .zeroEnergyReferenceControlled =>
      calculation.zeroEnergyReferenceControlledAt
        calculation.channel calculation.zeroEnergy calculation.selectedEnergy
          calculation.regime
  | .scatteringLengthDefined =>
      calculation.scatteringLengthDefinedAt
        calculation.channel calculation.regime
  | .effectiveRangeDefined =>
      calculation.effectiveRangeDefinedAt
        calculation.channel calculation.regime
  | .twoParameterReductionCalculation =>
      calculation.TwoParameterReductionCalculation
  | .twoParameterLawObtained =>
      calculation.twoParameterPhaseLawObtainedAt
        calculation.twoParameterLaw calculation.channel
          calculation.selectedEnergy calculation.regime
  | .establishedTwoParameterLaw =>
      context.EstablishedTwoParameterEffectiveRangeLawAt calculation
  | .higherOrderAssessment =>
      calculation.HigherOrderAssessmentCalculation
  | .correctionSmall =>
      calculation.higherOrderCorrectionSmallAt
        calculation.channel calculation.selectedEnergy calculation.regime
  | .detailedShapeUnresolved =>
      ¬calculation.detailedInteractionShapeResolvedAt
        calculation.channel calculation.selectedEnergy calculation.regime
  | .establishedReduction =>
      context.EstablishedEffectiveRangeReductionAt calculation

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveRangeReductionInterpretation
        Theory World Channel Energy Regime Parameterization) :
    TheoryModelContext
      (EffectiveRangeReductionWorld
        World Channel Energy Regime Parameterization)
      (EffectiveRangeReductionTheory
        Theory Channel Energy Regime Parameterization)
      (EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
      EffectiveRangeReductionClaim
      Unit where
  modelOf calculation theoryUse :=
    theoryUse.calculation = calculation ∧
      context.SelectedLowEnergyEffectiveRangeSetupAt calculation ∧
        interpretation.theoryUsesEffectiveRangeModel
          theoryUse.theory calculation
  represents calculation representedWorld _ :=
    representedWorld.calculation = calculation ∧
      context.SelectedLowEnergyEffectiveRangeSetupAt calculation ∧
        interpretation.effectiveRangeModelRepresentsWorld
          calculation representedWorld.world
  modelEntails calculation claim _ :=
    context.SharedClaimHoldsAt calculation claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesEffectiveRangeModel
        theoryUse.theory theoryUse.calculation ∧
      interpretation.theoryClaim
        theoryUse.theory theoryUse.calculation claim
  trueIn representedWorld claim _ :=
    interpretation.effectiveRangeModelRepresentsWorld
        representedWorld.calculation representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.calculation claim

def effectiveRangeTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (calculation :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) :
    EffectiveRangeReductionTheory
      Theory Channel Energy Regime Parameterization :=
  ⟨theory, calculation⟩

def effectiveRangeWorldAt
    {World : Type uWorld}
    (world : World)
    (calculation :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) :
    EffectiveRangeReductionWorld
      World Channel Energy Regime Parameterization :=
  ⟨world, calculation⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveRangeReductionInterpretation
        Theory World Channel Energy Regime Parameterization)
    (theory : Theory) (world : World)
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory
        model (effectiveRangeTheoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (effectiveRangeWorldAt world model) ())

def TheoryModelGroundedEffectiveRangeReductionAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveRangeReductionInterpretation
        Theory World Channel Energy Regime Parameterization)
    (theory : Theory) (world : World)
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization) : Prop :=
  context.EstablishedEffectiveRangeReductionAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

theorem two_parameter_route_establishes_effective_range_law
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (applicable :
      context.TwoParameterEffectiveRangeRouteApplicableAt model) :
    context.EstablishedTwoParameterEffectiveRangeLawAt model := by
  rcases applicable with
    ⟨selected, setup, referenceCalculation, reductionCalculation⟩
  rcases referenceCalculation setup with
    ⟨referenceControlled, scatteringLength⟩
  rcases reductionCalculation setup referenceControlled scatteringLength with
    ⟨effectiveRange, law⟩
  exact
    ⟨selected, setup, referenceControlled, scatteringLength, effectiveRange,
      law⟩

theorem applicable_route_establishes_effective_range_reduction
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (applicable :
      context.EffectiveRangeReductionRouteApplicableAt model) :
    context.EstablishedEffectiveRangeReductionAt model := by
  rcases applicable with
    ⟨selected, setup, referenceCalculation, reductionCalculation,
      higherOrderCalculation⟩
  rcases referenceCalculation setup with
    ⟨referenceControlled, scatteringLength⟩
  rcases reductionCalculation setup referenceControlled scatteringLength with
    ⟨effectiveRange, law⟩
  rcases higherOrderCalculation setup law with
    ⟨higherOrder, correctionSmall, shapeUnresolved⟩
  exact
    ⟨selected, setup, referenceControlled, scatteringLength, effectiveRange, law,
      higherOrder, correctionSmall, shapeUnresolved⟩

/--
The complete raw source-ordered route directly exhibits the controlled
effective-range reduction at one selected model.
-/
theorem applicable_route_exhibits_nonvacuous_effective_range_reduction
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (applicable :
      context.EffectiveRangeReductionRouteApplicableAt model) :
    model.NonvacuousEffectiveRangeReductionAt := by
  rcases applicable with
    ⟨_selected, setup, referenceCalculation, reductionCalculation,
      higherOrderCalculation⟩
  rcases referenceCalculation setup with
    ⟨referenceControlled, scatteringLength⟩
  rcases reductionCalculation setup referenceControlled scatteringLength with
    ⟨effectiveRange, law⟩
  rcases higherOrderCalculation setup law with
    ⟨higherOrder, correctionSmall, shapeUnresolved⟩
  exact
    ⟨setup, referenceControlled, scatteringLength, effectiveRange, law,
      higherOrder, correctionSmall, shapeUnresolved⟩

/--
The complete raw route structurally explains the controlled phase behavior
without consuming an established endpoint or derivational reduction.
-/
theorem applicable_route_realizes_structural_effective_range_reduction_explanation
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (applicable :
      context.EffectiveRangeReductionRouteApplicableAt model) :
    context.DirectStructuralEffectiveRangeReductionExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedShortRangeScatteringDescription
      model.selectedControlledEffectiveRangePhaseBehavior ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨candidateEq, _constraint, _scope, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_nonvacuous_effective_range_reduction
            candidateRoute⟩

/--
A realized typed paper derivation and complete raw route structurally explain
the controlled phase behavior without consuming an established endpoint,
ordinary explanation, or derivational reduction.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_effective_range_reduction_explanation
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.EffectiveRangeReductionRouteApplicableAt model) :
    context.DirectSourceStructuralEffectiveRangeReductionExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedEffectiveRangeReductionExplanationSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedControlledEffectiveRangePhaseBehavior ()
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨candidateEq, _constraint, _scope, _sourceRealized,
        candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_nonvacuous_effective_range_reduction
            candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_effective_range_reduction_explanation_exposes_derivation
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralEffectiveRangeReductionExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary structural explanation. -/
theorem
    source_structural_effective_range_reduction_explanation_entails_ordinary_explanation
    (model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralEffectiveRangeReductionExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralEffectiveRangeReductionExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_effective_range_reduction_explanation
        satisfies.2.2.2.2

/-- Structural explanation entails the direct controlled reduction result. -/
theorem
    structural_effective_range_reduction_explanation_entails_nonvacuous_result
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (explanation :
      context.DirectStructuralEffectiveRangeReductionExplanationAt model) :
    model.NonvacuousEffectiveRangeReductionAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedControlledEffectiveRangePhaseBehavior ()
        explanation
  exact obtains.2.2.2

/--
The complete shared route realizes derivational reduction directly. Exact
paper selection is retained by route applicability, while the reduction proof
uses the source-ordered calculations rather than the established endpoint.
-/
theorem applicable_route_realizes_effective_range_derivational_reduction
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (applicable :
      context.EffectiveRangeReductionRouteApplicableAt model) :
    model.DirectEffectiveRangeDerivationalReductionAt := by
  rcases applicable with
    ⟨_selected, setup, referenceCalculation, reductionCalculation,
      higherOrderCalculation⟩
  rcases referenceCalculation setup with
    ⟨referenceControlled, scatteringLength⟩
  exact
    model.realized_effective_range_route_establishes_derivational_reduction
      setup referenceControlled scatteringLength reductionCalculation
        higherOrderCalculation

theorem established_reduction_exposes_selected_semantics
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (established :
      context.EstablishedEffectiveRangeReductionAt model) :
    context.SelectedEffectiveRangeReductionSemanticsAt model :=
  established.1

theorem established_reduction_exposes_two_parameter_law
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (established :
      context.EstablishedEffectiveRangeReductionAt model) :
    context.EstablishedTwoParameterEffectiveRangeLawAt model :=
  ⟨established.1, established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1,
    established.2.2.2.2.2.1⟩

theorem established_reduction_exposes_complete_route
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (established :
      context.EstablishedEffectiveRangeReductionAt model) :
    context.EffectiveRangeReductionRouteApplicableAt model :=
  by
    rcases established with
      ⟨selected, setup, referenceControlled, scatteringLength,
        effectiveRange, law, higherOrder, correctionSmall, shapeUnresolved⟩
    exact
      ⟨selected, setup,
        fun _setup => ⟨referenceControlled, scatteringLength⟩,
        fun _setup _referenceControlled _scatteringLength =>
          ⟨effectiveRange, law⟩,
        fun _setup _law =>
          ⟨higherOrder, correctionSmall, shapeUnresolved⟩⟩

theorem established_reduction_exhibits_nonvacuous_effective_range_reduction
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (established :
      context.EstablishedEffectiveRangeReductionAt model) :
    model.NonvacuousEffectiveRangeReductionAt := by
  rcases established with
    ⟨_selected, setup, referenceControlled, scatteringLength,
      effectiveRange, law, higherOrder, correctionSmall, shapeUnresolved⟩
  exact
    ⟨setup, referenceControlled, scatteringLength, effectiveRange, law,
      higherOrder, correctionSmall, shapeUnresolved⟩

/-- The established context-selected route realizes truncation control. -/
theorem established_effective_range_reduction_realizes_controlled_truncation
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (established :
      context.EstablishedEffectiveRangeReductionAt model) :
    model.toEffectiveRangeTruncationAssessmentContext.ControlledAt
      model.twoParameterLaw model.regime :=
  model.nonvacuous_effective_range_reduction_realizes_controlled_truncation
    (context
      |>.established_reduction_exhibits_nonvacuous_effective_range_reduction
        established)

theorem established_reduction_realizes_every_shared_claim
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (established :
      context.EstablishedEffectiveRangeReductionAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  intro claim
  have route := context.established_reduction_exposes_complete_route established
  rcases established with
    ⟨selected, setup, referenceControlled, scatteringLength, effectiveRange, law,
      higherOrder, correctionSmall, shapeUnresolved⟩
  rcases route with
    ⟨_selected, _setup, referenceCalculation, reductionCalculation,
      higherOrderCalculation⟩
  cases claim with
  | selectedEffectiveRangeReductionSemantics => exact selected
  | selectedLowEnergySetup => exact setup
  | zeroEnergyReferenceCalculation => exact referenceCalculation
  | zeroEnergyReferenceControlled => exact referenceControlled
  | scatteringLengthDefined => exact scatteringLength
  | effectiveRangeDefined => exact effectiveRange
  | twoParameterReductionCalculation => exact reductionCalculation
  | twoParameterLawObtained => exact law
  | establishedTwoParameterLaw =>
      exact
        ⟨selected, setup, referenceControlled, scatteringLength,
          effectiveRange, law⟩
  | higherOrderAssessment => exact higherOrderCalculation
  | correctionSmall => exact correctionSmall
  | detailedShapeUnresolved => exact shapeUnresolved
  | establishedReduction =>
      exact
        ⟨selected, setup, referenceControlled, scatteringLength, effectiveRange, law,
          higherOrder, correctionSmall, shapeUnresolved⟩

/--
Ground one exactly selected low-energy effective-range setup through explicit
theory and world bridges. The conditional transfers assume no zero-energy
reference calculation, controlled reference, two-parameter reduction,
higher-order assessment, technical route, or established result.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveRangeReductionInterpretation
        Theory World Channel Energy Regime Parameterization)
    {theory : Theory} {world : World}
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (selectedSetup :
      context.SelectedLowEnergyEffectiveRangeSetupAt model)
    (theoryUse :
      interpretation.theoryUsesEffectiveRangeModel theory model)
    (worldRepresentation :
      interpretation.effectiveRangeModelRepresentsWorld model world)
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
        model (effectiveRangeTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (effectiveRangeWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact
        ⟨worldRepresentation,
          physicalTransfer claim modelConclusion⟩

theorem grounding_exposes_selected_low_energy_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EffectiveRangeReductionInterpretation
        Theory World Channel Energy Regime Parameterization}
    {theory : Theory} {world : World}
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedLowEnergyEffectiveRangeSetupAt model :=
  grounding.1.1.2.1

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveRangeReductionInterpretation
        Theory World Channel Energy Regime Parameterization)
    {theory : Theory} {world : World}
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (established :
      context.EstablishedEffectiveRangeReductionAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedEffectiveRangeReductionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_reduction_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EffectiveRangeReductionInterpretation
        Theory World Channel Energy Regime Parameterization}
    {theory : Theory} {world : World}
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (grounded :
      context.TheoryModelGroundedEffectiveRangeReductionAt
        interpretation theory world model) :
    context.EffectiveRangeReductionRouteApplicableAt model :=
  context.established_reduction_exposes_complete_route grounded.1

theorem grounded_reduction_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EffectiveRangeReductionInterpretation
        Theory World Channel Energy Regime Parameterization}
    {theory : Theory} {world : World}
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (grounded :
      context.TheoryModelGroundedEffectiveRangeReductionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_reduction_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveRangeReductionInterpretation
        Theory World Channel Energy Regime Parameterization)
    {theory : Theory} {world : World}
    {model :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization}
    (grounded :
      context.TheoryModelGroundedEffectiveRangeReductionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (effectiveRangeTheoryAt theory model)
          claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (effectiveRangeWorldAt world model)
          claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    context.established_reduction_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def setupWithoutControlledReference :
    LowEnergyEffectiveRangeContext Unit Unit Unit Unit where
  selectedChannel := ()
  selectedZeroEnergy := ()
  selectedEnergy := ()
  selectedRegime := ()
  selectedTwoParameterLaw := ()
  validity := { validAt := fun _ _ => True }
  neutralSWaveChannelAt := fun _ _ => True
  shortRangeInteractionAt := fun _ _ => True
  lowEnergyRelativeToInteractionRangeAt := fun _ _ _ => True
  zeroEnergyReferenceControlledAt := fun _ _ _ _ => False
  scatteringLengthDefinedAt := fun _ _ => False
  effectiveRangeDefinedAt := fun _ _ => False
  twoParameterPhaseLawObtainedAt := fun _ _ _ _ => False
  higherOrderCorrectionCalculatedAt := fun _ _ _ => False
  higherOrderCorrectionSmallAt := fun _ _ _ => False
  detailedInteractionShapeResolvedAt := fun _ _ _ => False

theorem low_energy_setup_does_not_control_zero_energy_reference :
    let model := setupWithoutControlledReference.selectedModel
    model.LowEnergySetup ∧
      ¬model.zeroEnergyReferenceControlledAt () () () () := by
  simp [EffectiveRangeReductionCalculationModel.LowEnergySetup,
    selectedModel, modelAt, setupWithoutControlledReference]

def controlledReferenceWithoutTwoParameterLaw :
    LowEnergyEffectiveRangeContext Unit Unit Unit Unit where
  selectedChannel := ()
  selectedZeroEnergy := ()
  selectedEnergy := ()
  selectedRegime := ()
  selectedTwoParameterLaw := ()
  validity := { validAt := fun _ _ => True }
  neutralSWaveChannelAt := fun _ _ => True
  shortRangeInteractionAt := fun _ _ => True
  lowEnergyRelativeToInteractionRangeAt := fun _ _ _ => True
  zeroEnergyReferenceControlledAt := fun _ _ _ _ => True
  scatteringLengthDefinedAt := fun _ _ => True
  effectiveRangeDefinedAt := fun _ _ => True
  twoParameterPhaseLawObtainedAt := fun _ _ _ _ => False
  higherOrderCorrectionCalculatedAt := fun _ _ _ => False
  higherOrderCorrectionSmallAt := fun _ _ _ => False
  detailedInteractionShapeResolvedAt := fun _ _ _ => False

theorem controlled_reference_does_not_supply_two_parameter_law :
    controlledReferenceWithoutTwoParameterLaw.zeroEnergyReferenceControlledAt
        () () () () ∧
      controlledReferenceWithoutTwoParameterLaw.scatteringLengthDefinedAt
        () () ∧
      controlledReferenceWithoutTwoParameterLaw.effectiveRangeDefinedAt
        () () ∧
      ¬controlledReferenceWithoutTwoParameterLaw.twoParameterPhaseLawObtainedAt
        () () () () := by
  simp [controlledReferenceWithoutTwoParameterLaw]

def twoParameterLawWithoutSmallCorrection :
    LowEnergyEffectiveRangeContext Unit Unit Unit Unit where
  selectedChannel := ()
  selectedZeroEnergy := ()
  selectedEnergy := ()
  selectedRegime := ()
  selectedTwoParameterLaw := ()
  validity := { validAt := fun _ _ => True }
  neutralSWaveChannelAt := fun _ _ => True
  shortRangeInteractionAt := fun _ _ => True
  lowEnergyRelativeToInteractionRangeAt := fun _ _ _ => True
  zeroEnergyReferenceControlledAt := fun _ _ _ _ => True
  scatteringLengthDefinedAt := fun _ _ => True
  effectiveRangeDefinedAt := fun _ _ => True
  twoParameterPhaseLawObtainedAt := fun _ _ _ _ => True
  higherOrderCorrectionCalculatedAt := fun _ _ _ => True
  higherOrderCorrectionSmallAt := fun _ _ _ => False
  detailedInteractionShapeResolvedAt := fun _ _ _ => False

theorem two_parameter_law_does_not_establish_small_corrections :
    twoParameterLawWithoutSmallCorrection.twoParameterPhaseLawObtainedAt
        () () () () ∧
      ¬twoParameterLawWithoutSmallCorrection.higherOrderCorrectionSmallAt
        () () () := by
  simp [twoParameterLawWithoutSmallCorrection]

/--
The order-`k^2` endpoint can be established before the later higher-order
assessment. This is the source order in both 1949 clients.
-/
theorem two_parameter_law_can_precede_higher_order_assessment :
    let model := twoParameterLawWithoutSmallCorrection.selectedModel
    (twoParameterLawWithoutSmallCorrection
        |>.EstablishedTwoParameterEffectiveRangeLawAt model) ∧
      ¬(twoParameterLawWithoutSmallCorrection
        |>.EstablishedEffectiveRangeReductionAt model) := by
  simp [EstablishedTwoParameterEffectiveRangeLawAt,
    EstablishedEffectiveRangeReductionAt,
    SelectedEffectiveRangeReductionSemanticsAt,
    EffectiveRangeReductionCalculationModel.NonvacuousTwoParameterEffectiveRangeLawAt,
    EffectiveRangeReductionCalculationModel.NonvacuousEffectiveRangeReductionAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    selectedModel, modelAt, twoParameterLawWithoutSmallCorrection]

/--
An established order-`k^2` law plus a calculated correction is not yet a
controlled truncation when the correction is not small.
-/
theorem two_parameter_law_without_small_correction_is_not_controlled :
    let model := twoParameterLawWithoutSmallCorrection.selectedModel
    (twoParameterLawWithoutSmallCorrection
        |>.EstablishedTwoParameterEffectiveRangeLawAt model) ∧
      model.toEffectiveRangeTruncationAssessmentContext.calculationCompleteAt
        model.twoParameterLaw model.regime ∧
      ¬model.toEffectiveRangeTruncationAssessmentContext.ControlledAt
        model.twoParameterLaw model.regime := by
  simp [EstablishedTwoParameterEffectiveRangeLawAt,
    SelectedEffectiveRangeReductionSemanticsAt,
    EffectiveRangeReductionCalculationModel.NonvacuousTwoParameterEffectiveRangeLawAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    EffectiveRangeReductionCalculationModel.toEffectiveRangeTruncationAssessmentContext,
    TruncationAssessmentContext.ControlledAt,
    selectedModel, modelAt, twoParameterLawWithoutSmallCorrection]

/--
The order-`k^2` law and its source support can be present while a non-small
higher-order correction blocks the controlled derivational reduction.
-/
theorem
    two_parameter_law_without_small_correction_does_not_realize_controlled_derivational_reduction :
    let model := twoParameterLawWithoutSmallCorrection.selectedModel
    model.toDerivationalReductionContext.realizes
        model.selectedShortRangeScatteringDescription
          model.selectedTwoParameterEffectiveRangeDescription ∧
      model.toDerivationalReductionContext.microSupports
          model.selectedShortRangeScatteringDescription
            model.selectedControlledEffectiveRangePhaseBehavior ∧
        ¬model.toDerivationalReductionContext.macroExhibits
          model.selectedTwoParameterEffectiveRangeDescription
            model.selectedControlledEffectiveRangePhaseBehavior ∧
          ¬model.DirectEffectiveRangeDerivationalReductionAt := by
  simp [
    EffectiveRangeReductionCalculationModel.toDerivationalReductionContext,
    EffectiveRangeReductionCalculationModel.DirectEffectiveRangeDerivationalReductionAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    EffectiveRangeReductionCalculationModel.selectedShortRangeScatteringDescription,
    EffectiveRangeReductionCalculationModel.selectedTwoParameterEffectiveRangeDescription,
    EffectiveRangeReductionCalculationModel.selectedControlledEffectiveRangePhaseBehavior,
    selectedModel, modelAt, twoParameterLawWithoutSmallCorrection]

/-- Terminal controlled-law outputs declared outside a valid low-energy setup. -/
def controlledEffectiveRangeOutputsWithoutSetup :
    LowEnergyEffectiveRangeContext Unit Unit Unit Unit where
  selectedChannel := ()
  selectedZeroEnergy := ()
  selectedEnergy := ()
  selectedRegime := ()
  selectedTwoParameterLaw := ()
  validity := { validAt := fun _ _ => False }
  neutralSWaveChannelAt := fun _ _ => True
  shortRangeInteractionAt := fun _ _ => True
  lowEnergyRelativeToInteractionRangeAt := fun _ _ _ => True
  zeroEnergyReferenceControlledAt := fun _ _ _ _ => True
  scatteringLengthDefinedAt := fun _ _ => True
  effectiveRangeDefinedAt := fun _ _ => True
  twoParameterPhaseLawObtainedAt := fun _ _ _ _ => True
  higherOrderCorrectionCalculatedAt := fun _ _ _ => True
  higherOrderCorrectionSmallAt := fun _ _ _ => True
  detailedInteractionShapeResolvedAt := fun _ _ _ => False

def controlledEffectiveRangeOutputsWithoutSetupModel :=
  controlledEffectiveRangeOutputsWithoutSetup.selectedModel

/--
Controlled-law outputs do not explain their own derivation: with validity
false the macro behavior obtains, but neither the route nor the direct
derivational reduction is present.
-/
theorem
    controlled_effective_range_outputs_without_setup_do_not_realize_derivational_reduction :
    (controlledEffectiveRangeOutputsWithoutSetupModel
      |>.toDerivationalReductionContext).macroExhibits
        (controlledEffectiveRangeOutputsWithoutSetupModel
          |>.selectedTwoParameterEffectiveRangeDescription)
        (controlledEffectiveRangeOutputsWithoutSetupModel
          |>.selectedControlledEffectiveRangePhaseBehavior) ∧
      ¬(controlledEffectiveRangeOutputsWithoutSetup
        |>.EffectiveRangeReductionRouteApplicableAt
          controlledEffectiveRangeOutputsWithoutSetupModel) ∧
        ¬(controlledEffectiveRangeOutputsWithoutSetupModel
          |>.DirectEffectiveRangeDerivationalReductionAt) := by
  simp [
    EffectiveRangeReductionCalculationModel.toDerivationalReductionContext,
    EffectiveRangeReductionCalculationModel.DirectEffectiveRangeDerivationalReductionAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    EffectiveRangeReductionCalculationModel.TechnicalRouteApplicable,
    EffectiveRangeReductionCalculationModel.selectedShortRangeScatteringDescription,
    EffectiveRangeReductionCalculationModel.selectedTwoParameterEffectiveRangeDescription,
    EffectiveRangeReductionCalculationModel.selectedControlledEffectiveRangePhaseBehavior,
    EffectiveRangeReductionRouteApplicableAt,
    selectedModel, modelAt,
    controlledEffectiveRangeOutputsWithoutSetupModel,
    controlledEffectiveRangeOutputsWithoutSetup]

def accurateReductionWithoutShapeResolution :
    LowEnergyEffectiveRangeContext Unit Unit Unit Unit where
  selectedChannel := ()
  selectedZeroEnergy := ()
  selectedEnergy := ()
  selectedRegime := ()
  selectedTwoParameterLaw := ()
  validity := { validAt := fun _ _ => True }
  neutralSWaveChannelAt := fun _ _ => True
  shortRangeInteractionAt := fun _ _ => True
  lowEnergyRelativeToInteractionRangeAt := fun _ _ _ => True
  zeroEnergyReferenceControlledAt := fun _ _ _ _ => True
  scatteringLengthDefinedAt := fun _ _ => True
  effectiveRangeDefinedAt := fun _ _ => True
  twoParameterPhaseLawObtainedAt := fun _ _ _ _ => True
  higherOrderCorrectionCalculatedAt := fun _ _ _ => True
  higherOrderCorrectionSmallAt := fun _ _ _ => True
  detailedInteractionShapeResolvedAt := fun _ _ _ => False

theorem accurate_low_energy_law_does_not_resolve_interaction_shape :
    accurateReductionWithoutShapeResolution.twoParameterPhaseLawObtainedAt
        () () () () ∧
      accurateReductionWithoutShapeResolution.higherOrderCorrectionSmallAt
        () () () ∧
      ¬accurateReductionWithoutShapeResolution.detailedInteractionShapeResolvedAt
        () () () := by
  simp [accurateReductionWithoutShapeResolution]

def rejectedEffectiveRangeGrounding :
    EffectiveRangeReductionInterpretation
      Unit Unit Unit Unit Unit Unit where
  theoryUsesEffectiveRangeModel := fun _ _ => False
  effectiveRangeModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_reduction_does_not_supply_theory_model_grounding :
    let model := accurateReductionWithoutShapeResolution.selectedModel
    accurateReductionWithoutShapeResolution.EstablishedEffectiveRangeReductionAt
        model ∧
      ¬accurateReductionWithoutShapeResolution.TheoryModelGroundingAt
        rejectedEffectiveRangeGrounding () () model := by
  constructor
  · apply
      accurateReductionWithoutShapeResolution
        |>.applicable_route_establishes_effective_range_reduction
    simp [
      EffectiveRangeReductionRouteApplicableAt,
      SelectedEffectiveRangeReductionSemanticsAt,
      EffectiveRangeReductionCalculationModel.TechnicalRouteApplicable,
      EffectiveRangeReductionCalculationModel.LowEnergySetup,
      EffectiveRangeReductionCalculationModel.ZeroEnergyReferenceCalculation,
      EffectiveRangeReductionCalculationModel.TwoParameterReductionCalculation,
      EffectiveRangeReductionCalculationModel.HigherOrderAssessmentCalculation,
      selectedModel,
      modelAt,
      accurateReductionWithoutShapeResolution]
  · intro grounding
    exact grounding.1.1.2.2

def noEffectiveRangeRoute :
    LowEnergyEffectiveRangeContext Unit Unit Unit Unit where
  selectedChannel := ()
  selectedZeroEnergy := ()
  selectedEnergy := ()
  selectedRegime := ()
  selectedTwoParameterLaw := ()
  validity := { validAt := fun _ _ => False }
  neutralSWaveChannelAt := fun _ _ => False
  shortRangeInteractionAt := fun _ _ => False
  lowEnergyRelativeToInteractionRangeAt := fun _ _ _ => False
  zeroEnergyReferenceControlledAt := fun _ _ _ _ => False
  scatteringLengthDefinedAt := fun _ _ => False
  effectiveRangeDefinedAt := fun _ _ => False
  twoParameterPhaseLawObtainedAt := fun _ _ _ _ => False
  higherOrderCorrectionCalculatedAt := fun _ _ _ => False
  higherOrderCorrectionSmallAt := fun _ _ _ => False
  detailedInteractionShapeResolvedAt := fun _ _ _ => False

def allEffectiveRangeClaimsDeclaredTrue :
    EffectiveRangeReductionInterpretation
      Unit Unit Unit Unit Unit Unit where
  theoryUsesEffectiveRangeModel := fun _ _ => True
  effectiveRangeModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def noEffectiveRangeRouteModel :
    EffectiveRangeReductionCalculationModel Unit Unit Unit Unit :=
  noEffectiveRangeRoute.selectedModel

/-- Exact model selection cannot ground a physically false low-energy setup. -/
theorem false_low_energy_setup_cannot_ground_selected_model :
    ¬noEffectiveRangeRoute.TheoryModelGroundingAt
      allEffectiveRangeClaimsDeclaredTrue () ()
        noEffectiveRangeRouteModel := by
  intro grounding
  exact grounding.1.1.2.1.2.1

def setupWithoutControlledReferenceModel :
    EffectiveRangeReductionCalculationModel Unit Unit Unit Unit :=
  setupWithoutControlledReference.selectedModel

def declaredEffectiveRangeGroundingWithoutTechnicalRoute :
    setupWithoutControlledReference.TheoryModelGroundingAt
      allEffectiveRangeClaimsDeclaredTrue () ()
        setupWithoutControlledReferenceModel := by
  apply
    setupWithoutControlledReference.theory_model_inputs_establish_grounding
      allEffectiveRangeClaimsDeclaredTrue
  · exact
      ⟨rfl, by
        simp [EffectiveRangeReductionCalculationModel.LowEnergySetup,
          setupWithoutControlledReferenceModel,
          setupWithoutControlledReference, selectedModel, modelAt]⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_technical_route :
    setupWithoutControlledReference.TheoryModelGroundingAt
        allEffectiveRangeClaimsDeclaredTrue () ()
          setupWithoutControlledReferenceModel ∧
      ¬setupWithoutControlledReference.EffectiveRangeReductionRouteApplicableAt
        setupWithoutControlledReferenceModel := by
  exact
    ⟨declaredEffectiveRangeGroundingWithoutTechnicalRoute, by
      intro route
      exact (route.2.2.1 route.2.1).1⟩

theorem theory_and_world_effective_range_claims_do_not_reconstruct_route :
    let semantics :=
      setupWithoutControlledReference.toTheoryModelContext
        allEffectiveRangeClaimsDeclaredTrue
    (∀ claim,
      semantics.theoryEntails
        (effectiveRangeTheoryAt () setupWithoutControlledReferenceModel)
          claim ()) ∧
      (∀ claim,
        semantics.trueIn
          (effectiveRangeWorldAt () setupWithoutControlledReferenceModel)
            claim ()) ∧
        ¬setupWithoutControlledReference.EffectiveRangeReductionRouteApplicableAt
          setupWithoutControlledReferenceModel := by
  dsimp
  constructor
  · intro claim
    trivial
  · constructor
    · intro claim
      trivial
    · intro route
      exact (route.2.2.1 route.2.1).1

/- A finite inhabited model in which the complete reduction route is active. -/
def routeActiveContext :
    LowEnergyEffectiveRangeContext Bool Bool Bool Bool where
  selectedChannel := false
  selectedZeroEnergy := false
  selectedEnergy := true
  selectedRegime := false
  selectedTwoParameterLaw := true
  validity.validAt := fun input regime =>
    input.1 = false ∧ input.2 = true ∧ regime = false
  neutralSWaveChannelAt := fun channel regime =>
    channel = false ∧ regime = false
  shortRangeInteractionAt := fun channel regime =>
    channel = false ∧ regime = false
  lowEnergyRelativeToInteractionRangeAt := fun channel energy regime =>
    channel = false ∧ energy = true ∧ regime = false
  zeroEnergyReferenceControlledAt :=
    fun channel zeroEnergy selectedEnergy regime =>
      channel = false ∧ zeroEnergy = false ∧ selectedEnergy = true ∧
        regime = false
  scatteringLengthDefinedAt := fun channel regime =>
    channel = false ∧ regime = false
  effectiveRangeDefinedAt := fun channel regime =>
    channel = false ∧ regime = false
  twoParameterPhaseLawObtainedAt := fun law channel energy regime =>
    law = true ∧ channel = false ∧ energy = true ∧ regime = false
  higherOrderCorrectionCalculatedAt := fun channel energy regime =>
    channel = false ∧ energy = true ∧ regime = false
  higherOrderCorrectionSmallAt := fun channel energy regime =>
    channel = false ∧ energy = true ∧ regime = false
  detailedInteractionShapeResolvedAt := fun _ _ _ => False

def routeActiveModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  routeActiveContext.selectedModel

theorem route_active_model_realizes_nonvacuous_effective_range_reduction :
    routeActiveModel.NonvacuousEffectiveRangeReductionAt := by
  simp [
    EffectiveRangeReductionCalculationModel.NonvacuousEffectiveRangeReductionAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    routeActiveModel, routeActiveContext, selectedModel, modelAt]

inductive ScatteringChannel where
  | neutronProton
  | control
  | excluded

inductive ScatteringEnergy where
  | zero
  | finiteLow
  | controlZero
  | controlFinite

inductive ScatteringRegime where
  | lowMomentum
  | control

inductive ScatteringParameterization where
  | effectiveRangeLaw
  | controlLaw

def physicalEffectiveRangeContext :
    LowEnergyEffectiveRangeContext
      ScatteringChannel ScatteringEnergy ScatteringRegime
        ScatteringParameterization where
  selectedChannel := .neutronProton
  selectedZeroEnergy := .zero
  selectedEnergy := .finiteLow
  selectedRegime := .lowMomentum
  selectedTwoParameterLaw := .effectiveRangeLaw
  validity.validAt
    | (.neutronProton, .finiteLow), .lowMomentum => True
    | (.control, .controlFinite), .control => True
    | _, _ => False
  neutralSWaveChannelAt
    | .neutronProton, .lowMomentum => True
    | .control, .control => True
    | _, _ => False
  shortRangeInteractionAt
    | .neutronProton, .lowMomentum => True
    | .control, .control => True
    | _, _ => False
  lowEnergyRelativeToInteractionRangeAt
    | .neutronProton, .finiteLow, .lowMomentum => True
    | .control, .controlFinite, .control => True
    | _, _, _ => False
  zeroEnergyReferenceControlledAt
    | .neutronProton, .zero, .finiteLow, .lowMomentum => True
    | .control, .controlZero, .controlFinite, .control => True
    | _, _, _, _ => False
  scatteringLengthDefinedAt
    | .neutronProton, .lowMomentum => True
    | .control, .control => True
    | _, _ => False
  effectiveRangeDefinedAt
    | .neutronProton, .lowMomentum => True
    | .control, .control => True
    | _, _ => False
  twoParameterPhaseLawObtainedAt
    | .effectiveRangeLaw, .neutronProton, .finiteLow, .lowMomentum => True
    | .controlLaw, .control, .controlFinite, .control => True
    | _, _, _, _ => False
  higherOrderCorrectionCalculatedAt
    | .neutronProton, .finiteLow, .lowMomentum => True
    | .control, .controlFinite, .control => True
    | _, _, _ => False
  higherOrderCorrectionSmallAt
    | .neutronProton, .finiteLow, .lowMomentum => True
    | .control, .controlFinite, .control => True
    | _, _, _ => False
  detailedInteractionShapeResolvedAt := fun _ _ _ => False

def physicalEffectiveRangeModel :=
  physicalEffectiveRangeContext.selectedModel

def physicalRangeWithoutReferenceContext :=
  { physicalEffectiveRangeContext with
      zeroEnergyReferenceControlledAt :=
        fun
          | .control, .controlZero, .controlFinite, .control => True
          | _, _, _, _ => False }

def physicalRangeWithoutReferenceModel :=
  physicalRangeWithoutReferenceContext.selectedModel

def physicalRangeWithoutSmallCorrectionContext :=
  { physicalEffectiveRangeContext with
      higherOrderCorrectionSmallAt :=
        fun
          | .control, .controlFinite, .control => True
          | _, _, _ => False }

def physicalRangeWithoutSmallCorrectionModel :=
  physicalRangeWithoutSmallCorrectionContext.selectedModel

def controlledScatteringChannelContext :
    LowEnergyEffectiveRangeContext
      ScatteringChannel ScatteringEnergy ScatteringRegime
        ScatteringParameterization :=
  { physicalEffectiveRangeContext with
      selectedChannel := .control
      selectedZeroEnergy := .controlZero
      selectedEnergy := .controlFinite
      selectedRegime := .control
      selectedTwoParameterLaw := .controlLaw }

def controlledScatteringChannelModel :=
  controlledScatteringChannelContext.selectedModel

theorem effective_range_distinguishes_zero_energy_reference_channels_laws_and_controls :
    physicalEffectiveRangeModel.zeroEnergy ≠
        physicalEffectiveRangeModel.selectedEnergy ∧
      physicalEffectiveRangeModel.channel ≠
          controlledScatteringChannelModel.channel ∧
        physicalRangeWithoutReferenceModel.LowEnergySetup ∧
          ¬physicalRangeWithoutReferenceModel.zeroEnergyReferenceControlledAt
              .neutronProton .zero .finiteLow .lowMomentum ∧
            physicalRangeWithoutSmallCorrectionContext.EstablishedTwoParameterEffectiveRangeLawAt
                  physicalRangeWithoutSmallCorrectionModel ∧
              ¬physicalRangeWithoutSmallCorrectionContext.EstablishedEffectiveRangeReductionAt
                    physicalRangeWithoutSmallCorrectionModel ∧
                ¬physicalEffectiveRangeModel.detailedInteractionShapeResolvedAt
                    .neutronProton .finiteLow .lowMomentum ∧
                  physicalEffectiveRangeContext.EstablishedEffectiveRangeReductionAt
                      physicalEffectiveRangeModel ∧
                    controlledScatteringChannelContext.EstablishedEffectiveRangeReductionAt
                          controlledScatteringChannelModel := by
  simp [physicalEffectiveRangeModel, physicalEffectiveRangeContext,
    physicalRangeWithoutReferenceModel, physicalRangeWithoutReferenceContext,
    physicalRangeWithoutSmallCorrectionModel,
    physicalRangeWithoutSmallCorrectionContext,
    controlledScatteringChannelModel, controlledScatteringChannelContext,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    EffectiveRangeReductionCalculationModel.NonvacuousTwoParameterEffectiveRangeLawAt,
    EffectiveRangeReductionCalculationModel.NonvacuousEffectiveRangeReductionAt,
    LowEnergyEffectiveRangeContext.EstablishedTwoParameterEffectiveRangeLawAt,
    LowEnergyEffectiveRangeContext.EstablishedEffectiveRangeReductionAt,
    LowEnergyEffectiveRangeContext.SelectedEffectiveRangeReductionSemanticsAt,
    selectedModel, modelAt]

def routeActiveTechnicalRoute :
    routeActiveModel.TechnicalRouteApplicable := by
  simp [
    EffectiveRangeReductionCalculationModel.TechnicalRouteApplicable,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    EffectiveRangeReductionCalculationModel.ZeroEnergyReferenceCalculation,
    EffectiveRangeReductionCalculationModel.TwoParameterReductionCalculation,
    EffectiveRangeReductionCalculationModel.HigherOrderAssessmentCalculation,
    routeActiveModel, routeActiveContext, selectedModel, modelAt]

/--
The complete route and completed reduction do not manufacture a paper-source
derivation. This separates derivational provenance from observationally
identical effective-range output.
-/
theorem
    completed_reduction_and_route_without_source_derivation_have_no_source_derivational_reduction :
    routeActiveModel.NonvacuousEffectiveRangeReductionAt ∧
      routeActiveModel.DirectEffectiveRangeDerivationalReductionAt ∧
        routeActiveModel.TechnicalRouteApplicable ∧
          ¬routeActiveModel.DirectSourceEffectiveRangeDerivationalReductionAt
            () (fun _ : Unit => False) := by
  have routeOnly :
      routeActiveModel.DirectEffectiveRangeDerivationalReductionAt := by
    have reference := routeActiveTechnicalRoute.2.1 routeActiveTechnicalRoute.1
    exact
      routeActiveModel.realized_effective_range_route_establishes_derivational_reduction
        routeActiveTechnicalRoute.1 reference.1 reference.2
          routeActiveTechnicalRoute.2.2.1 routeActiveTechnicalRoute.2.2.2
  refine
    ⟨route_active_model_realizes_nonvacuous_effective_range_reduction,
      routeOnly, routeActiveTechnicalRoute, ?_⟩
  intro sourced
  exact sourced.2.2.1.2.2.1

/--
Completed low-energy outputs and ordinary structural explanation still do not
determine which paper-local derivation supplied the controlled behavior.
-/
theorem
    completed_reduction_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    routeActiveContext.EstablishedEffectiveRangeReductionAt
        routeActiveModel ∧
      routeActiveContext.DirectStructuralEffectiveRangeReductionExplanationAt
        routeActiveModel ∧
        ¬(routeActiveContext
          |>.DirectSourceStructuralEffectiveRangeReductionExplanationAt
            routeActiveModel () (fun _ : Unit => False)) := by
  have applicable :
      routeActiveContext.EffectiveRangeReductionRouteApplicableAt
        routeActiveModel :=
    ⟨rfl, routeActiveTechnicalRoute⟩
  have established :=
    routeActiveContext.applicable_route_establishes_effective_range_reduction
      applicable
  have ordinary :=
    routeActiveContext
      |>.applicable_route_realizes_structural_effective_range_reduction_explanation
        applicable
  refine ⟨established, ordinary, ?_⟩
  intro sourced
  exact
    routeActiveContext
      |>.source_structural_effective_range_reduction_explanation_exposes_derivation
        routeActiveModel sourced

inductive DirectEffectiveRangeReductionIndex where
  | channel
  | zeroEnergy
  | selectedEnergy
  | regime
  | twoParameterLaw

def modelWithChangedDirectEffectiveRangeReductionIndex :
    DirectEffectiveRangeReductionIndex →
      EffectiveRangeReductionCalculationModel Bool Bool Bool Bool
  | .channel => { routeActiveModel with channel := true }
  | .zeroEnergy => { routeActiveModel with zeroEnergy := true }
  | .selectedEnergy => { routeActiveModel with selectedEnergy := false }
  | .regime => { routeActiveModel with regime := true }
  | .twoParameterLaw => { routeActiveModel with twoParameterLaw := false }

inductive DirectEffectiveRangeReductionRelation where
  | validity
  | neutralSWaveChannel
  | shortRangeInteraction
  | lowEnergyRelativeToInteractionRange
  | zeroEnergyReferenceControl
  | scatteringLengthDefinition
  | effectiveRangeDefinition
  | twoParameterPhaseLaw
  | higherOrderCorrectionCalculation
  | higherOrderCorrectionSmallness
  | detailedInteractionShapeResolution

/-- The eight relation families retained by the order-`k^2` endpoint. -/
inductive DirectTwoParameterEffectiveRangeRelation where
  | validity
  | neutralSWaveChannel
  | shortRangeInteraction
  | lowEnergyRelativeToInteractionRange
  | zeroEnergyReferenceControl
  | scatteringLengthDefinition
  | effectiveRangeDefinition
  | twoParameterPhaseLaw

def modelWithChangedDirectEffectiveRangeReductionRelation :
    DirectEffectiveRangeReductionRelation →
      EffectiveRangeReductionCalculationModel Bool Bool Bool Bool
  | .validity => { routeActiveModel with validAt := fun _ _ => False }
  | .neutralSWaveChannel =>
      { routeActiveModel with neutralSWaveChannelAt := fun _ _ => False }
  | .shortRangeInteraction =>
      { routeActiveModel with shortRangeInteractionAt := fun _ _ => False }
  | .lowEnergyRelativeToInteractionRange =>
      {
        routeActiveModel with
        lowEnergyRelativeToInteractionRangeAt := fun _ _ _ => False
      }
  | .zeroEnergyReferenceControl =>
      {
        routeActiveModel with
        zeroEnergyReferenceControlledAt := fun _ _ _ _ => False
      }
  | .scatteringLengthDefinition =>
      { routeActiveModel with scatteringLengthDefinedAt := fun _ _ => False }
  | .effectiveRangeDefinition =>
      { routeActiveModel with effectiveRangeDefinedAt := fun _ _ => False }
  | .twoParameterPhaseLaw =>
      {
        routeActiveModel with
        twoParameterPhaseLawObtainedAt := fun _ _ _ _ => False
      }
  | .higherOrderCorrectionCalculation =>
      {
        routeActiveModel with
        higherOrderCorrectionCalculatedAt := fun _ _ _ => False
      }
  | .higherOrderCorrectionSmallness =>
      {
        routeActiveModel with
        higherOrderCorrectionSmallAt := fun _ _ _ => False
      }
  | .detailedInteractionShapeResolution =>
      {
        routeActiveModel with
        detailedInteractionShapeResolvedAt := fun _ _ _ => True
      }

def modelWithChangedDirectTwoParameterEffectiveRangeRelation :
    DirectTwoParameterEffectiveRangeRelation →
      EffectiveRangeReductionCalculationModel Bool Bool Bool Bool
  | .validity => { routeActiveModel with validAt := fun _ _ => False }
  | .neutralSWaveChannel =>
      { routeActiveModel with neutralSWaveChannelAt := fun _ _ => False }
  | .shortRangeInteraction =>
      { routeActiveModel with shortRangeInteractionAt := fun _ _ => False }
  | .lowEnergyRelativeToInteractionRange =>
      {
        routeActiveModel with
        lowEnergyRelativeToInteractionRangeAt := fun _ _ _ => False
      }
  | .zeroEnergyReferenceControl =>
      {
        routeActiveModel with
        zeroEnergyReferenceControlledAt := fun _ _ _ _ => False
      }
  | .scatteringLengthDefinition =>
      { routeActiveModel with scatteringLengthDefinedAt := fun _ _ => False }
  | .effectiveRangeDefinition =>
      { routeActiveModel with effectiveRangeDefinedAt := fun _ _ => False }
  | .twoParameterPhaseLaw =>
      {
        routeActiveModel with
        twoParameterPhaseLawObtainedAt := fun _ _ _ _ => False
      }

theorem all_five_effective_range_reduction_indices_are_directly_active :
    ∀ index : DirectEffectiveRangeReductionIndex,
      ¬EffectiveRangeReductionCalculationModel.NonvacuousEffectiveRangeReductionAt
        (modelWithChangedDirectEffectiveRangeReductionIndex index) := by
  intro index
  cases index <;>
  simp [
    EffectiveRangeReductionCalculationModel.NonvacuousEffectiveRangeReductionAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    modelWithChangedDirectEffectiveRangeReductionIndex,
    routeActiveModel, routeActiveContext, selectedModel, modelAt]

theorem all_eleven_effective_range_reduction_relations_are_directly_active :
    ∀ relation : DirectEffectiveRangeReductionRelation,
      ¬EffectiveRangeReductionCalculationModel.NonvacuousEffectiveRangeReductionAt
        (modelWithChangedDirectEffectiveRangeReductionRelation relation) := by
  intro relation
  cases relation <;>
  simp [
    EffectiveRangeReductionCalculationModel.NonvacuousEffectiveRangeReductionAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    modelWithChangedDirectEffectiveRangeReductionRelation,
    routeActiveModel, routeActiveContext, selectedModel, modelAt]

theorem all_sixteen_effective_range_reduction_components_are_directly_active :
    (∀ index : DirectEffectiveRangeReductionIndex,
      ¬EffectiveRangeReductionCalculationModel.NonvacuousEffectiveRangeReductionAt
        (modelWithChangedDirectEffectiveRangeReductionIndex index)) ∧
      ∀ relation : DirectEffectiveRangeReductionRelation,
        ¬EffectiveRangeReductionCalculationModel.NonvacuousEffectiveRangeReductionAt
          (modelWithChangedDirectEffectiveRangeReductionRelation relation) :=
  ⟨all_five_effective_range_reduction_indices_are_directly_active,
    all_eleven_effective_range_reduction_relations_are_directly_active⟩

theorem
    all_five_effective_range_reduction_indices_are_directly_active_in_two_parameter_law :
    ∀ index : DirectEffectiveRangeReductionIndex,
      ¬EffectiveRangeReductionCalculationModel.NonvacuousTwoParameterEffectiveRangeLawAt
        (modelWithChangedDirectEffectiveRangeReductionIndex index) := by
  intro index
  cases index <;>
  simp [
    EffectiveRangeReductionCalculationModel.NonvacuousTwoParameterEffectiveRangeLawAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    modelWithChangedDirectEffectiveRangeReductionIndex,
    routeActiveModel, routeActiveContext, selectedModel, modelAt]

theorem all_eight_two_parameter_effective_range_relations_are_directly_active :
    ∀ relation : DirectTwoParameterEffectiveRangeRelation,
      ¬EffectiveRangeReductionCalculationModel.NonvacuousTwoParameterEffectiveRangeLawAt
        (modelWithChangedDirectTwoParameterEffectiveRangeRelation relation) := by
  intro relation
  cases relation <;>
  simp [
    EffectiveRangeReductionCalculationModel.NonvacuousTwoParameterEffectiveRangeLawAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    modelWithChangedDirectTwoParameterEffectiveRangeRelation,
    routeActiveModel, routeActiveContext, selectedModel, modelAt]

theorem all_thirteen_two_parameter_effective_range_components_are_directly_active :
    (∀ index : DirectEffectiveRangeReductionIndex,
      ¬EffectiveRangeReductionCalculationModel.NonvacuousTwoParameterEffectiveRangeLawAt
        (modelWithChangedDirectEffectiveRangeReductionIndex index)) ∧
      ∀ relation : DirectTwoParameterEffectiveRangeRelation,
        ¬EffectiveRangeReductionCalculationModel.NonvacuousTwoParameterEffectiveRangeLawAt
          (modelWithChangedDirectTwoParameterEffectiveRangeRelation relation) :=
  ⟨all_five_effective_range_reduction_indices_are_directly_active_in_two_parameter_law,
    all_eight_two_parameter_effective_range_relations_are_directly_active⟩

def selectedSemanticsContext :
    LowEnergyEffectiveRangeContext Bool Bool Bool Bool where
  selectedChannel := false
  selectedZeroEnergy := false
  selectedEnergy := false
  selectedRegime := false
  selectedTwoParameterLaw := false
  validity.validAt := fun _ _ => False
  neutralSWaveChannelAt := fun _ _ => False
  shortRangeInteractionAt := fun _ _ => False
  lowEnergyRelativeToInteractionRangeAt := fun _ _ _ => False
  zeroEnergyReferenceControlledAt := fun _ _ _ _ => False
  scatteringLengthDefinedAt := fun _ _ => False
  effectiveRangeDefinedAt := fun _ _ => False
  twoParameterPhaseLawObtainedAt := fun _ _ _ _ => False
  higherOrderCorrectionCalculatedAt := fun _ _ _ => False
  higherOrderCorrectionSmallAt := fun _ _ _ => False
  detailedInteractionShapeResolvedAt := fun _ _ _ => False

def selectedSemanticsModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedChannelModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with channel := true }

def changedZeroEnergyModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with zeroEnergy := true }

def changedSelectedEnergyModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with selectedEnergy := true }

def changedRegimeModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedTwoParameterLawModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with twoParameterLaw := true }

def changedValidityModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with validAt := fun _ _ => True }

def changedNeutralSWaveModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with neutralSWaveChannelAt := fun _ _ => True }

def changedShortRangeModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with shortRangeInteractionAt := fun _ _ => True }

def changedLowEnergyModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      lowEnergyRelativeToInteractionRangeAt := fun _ _ _ => True }

def changedReferenceControlModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      zeroEnergyReferenceControlledAt := fun _ _ _ _ => True }

def changedScatteringLengthModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      scatteringLengthDefinedAt := fun _ _ => True }

def changedEffectiveRangeModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      effectiveRangeDefinedAt := fun _ _ => True }

def changedPhaseLawModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      twoParameterPhaseLawObtainedAt := fun _ _ _ _ => True }

def changedHigherOrderCalculationModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      higherOrderCorrectionCalculatedAt := fun _ _ _ => True }

def changedCorrectionSmallModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      higherOrderCorrectionSmallAt := fun _ _ _ => True }

def changedShapeResolutionModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      detailedInteractionShapeResolvedAt := fun _ _ _ => True }

theorem all_five_selected_effective_range_indices_are_observable :
    selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedChannelModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedZeroEnergyModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedSelectedEnergyModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedRegimeModel) ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedTwoParameterLawModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.channel) selected
    simp [changedChannelModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.zeroEnergy) selected
    simp [changedZeroEnergyModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.selectedEnergy) selected
    simp [changedSelectedEnergyModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.twoParameterLaw) selected
    simp [changedTwoParameterLawModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed

theorem selected_effective_range_relations_are_not_semantically_inert :
    ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedValidityModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedNeutralSWaveModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedShortRangeModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedLowEnergyModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedReferenceControlModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedScatteringLengthModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedEffectiveRangeModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedPhaseLawModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedHigherOrderCalculationModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedCorrectionSmallModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedShapeResolutionModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrFun
        (congrFun (congrArg (fun model => model.validAt) selected)
          (false, false))
        false
    simp [changedValidityModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrArg (fun model => model.neutralSWaveChannelAt) selected)
          false)
        false
    simp [changedNeutralSWaveModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrArg (fun model => model.shortRangeInteractionAt) selected)
          false)
        false
    simp [changedShortRangeModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg
              (fun model => model.lowEnergyRelativeToInteractionRangeAt)
              selected)
            false)
          false)
        false
    simp [changedLowEnergyModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrArg
                (fun model => model.zeroEnergyReferenceControlledAt)
                selected)
              false)
            false)
          false)
        false
    simp [changedReferenceControlModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrArg (fun model => model.scatteringLengthDefinedAt) selected)
          false)
        false
    simp [changedScatteringLengthModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrArg (fun model => model.effectiveRangeDefinedAt) selected)
          false)
        false
    simp [changedEffectiveRangeModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrArg
                (fun model => model.twoParameterPhaseLawObtainedAt)
                selected)
              false)
            false)
          false)
        false
    simp [changedPhaseLawModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg
              (fun model => model.higherOrderCorrectionCalculatedAt)
              selected)
            false)
          false)
        false
    simp [changedHigherOrderCalculationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg
              (fun model => model.higherOrderCorrectionSmallAt)
              selected)
            false)
          false)
        false
    simp [changedCorrectionSmallModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg
              (fun model => model.detailedInteractionShapeResolvedAt)
              selected)
            false)
          false)
        false
    simp [changedShapeResolutionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse

theorem selected_effective_range_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedChannelModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedZeroEnergyModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedSelectedEnergyModel) ∧
      (¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedRegimeModel) ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedTwoParameterLawModel) ∧
    (¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedValidityModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedNeutralSWaveModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedShortRangeModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedLowEnergyModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedReferenceControlModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedScatteringLengthModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedEffectiveRangeModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedPhaseLawModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedHigherOrderCalculationModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedCorrectionSmallModel ∧
      ¬selectedSemanticsContext.SelectedEffectiveRangeReductionSemanticsAt
        changedShapeResolutionModel) :=
  ⟨all_five_selected_effective_range_indices_are_observable,
    selected_effective_range_relations_are_not_semantically_inert⟩

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalEffectiveRangeSource where
  | bethe1949ExactRadialComparison
  | blattJackson1949StationarySchwingerFunctional
deriving DecidableEq, Repr

inductive PhysicalEffectiveRangeDerivation where
  | exactWronskianIdentityAndZeroEnergyInteriorReplacement
  | stationaryFunctionalAndQuadraticZeroEnergyTrialError
deriving DecidableEq, Repr

inductive PhysicalNuclearScatteringChannel where
  | neutronProtonTriplet
  | neutronProtonSinglet
  | protonProtonSinglet
deriving DecidableEq, Repr

inductive PhysicalNuclearWaveRole where
  | exactFiniteEnergyScatteringWave
  | exactZeroEnergyReferenceWave
  | zeroEnergyVariationalTrialWave
  | analyticallyContinuedDeuteronWave
deriving DecidableEq, Repr

inductive PhysicalNuclearPotentialShape where
  | squareWell
  | gaussian
  | exponential
  | yukawa
deriving DecidableEq, Repr

inductive PhysicalNuclearObservableRole where
  | neutralPhaseFunction
  | coulombModifiedPhaseFunction
  | normalizedElasticCrossSection
  | deuteronBoundStatePole
deriving DecidableEq, Repr

inductive PhysicalNuclearInferenceRole where
  | exactRadialComparisonAndControlledInteriorReplacement
  | stationaryTrialAndQuadraticPhaseError
  | sharedTwoParameterLowEnergyLaw
  | empiricalTripletRangeExtraction
  | conditionalChargeIndependenceComparison
deriving DecidableEq, Repr

inductive PhysicalEffectiveRangeScopeClaim where
  | exactNeutralRadialComparisonIdentity
  | approximateZeroEnergyInteriorReplacement
  | stationaryFunctionalQuadraticTrialError
  | sharedNeutralTwoParameterPhaseLaw
  | nonzeroShapeSensitiveFourthOrderTerm
  | approximateDeuteronBoundStateRelation
  | qualifiedTripletRangeMeasurement
  | fourConventionalPotentialShapes
  | conditionalCoulombSubtractedChargeComparison
  | exactPhaseLawAtEveryEnergy
  | stationaryFunctionalUpperBound
  | stationaryFunctionalLowerBound
  | uniquePotentialShapeFromTwoParameters
  | singletRangeDeterminedFromTripletData
  | tensorForceEffectsComputed
  | exactChargeIndependence
  | allPotentialShapesExhaustivelyAnalyzed
  | boundStateFormulaExactWithoutRemainderControl
  | interpolationOutsideReportedDomain
  | protonCoulombCorrectionIncludedByBlattJackson
  | discrepantDeuteronBindingMeasurementsResolved
deriving DecidableEq, Repr

structure PhysicalSourceEffectiveRangeReadout where
  source : PhysicalEffectiveRangeSource
  derivation : PhysicalEffectiveRangeDerivation
  model :
    EffectiveRangeReductionCalculationModel
      ScatteringChannel ScatteringEnergy ScatteringRegime
        ScatteringParameterization
  selectedChannel : PhysicalNuclearScatteringChannel
  comparisonChannel : PhysicalNuclearScatteringChannel
  selectedWave : PhysicalNuclearWaveRole
  comparisonWave : PhysicalNuclearWaveRole
  boundStateWave : PhysicalNuclearWaveRole
  selectedPotentialShape : PhysicalNuclearPotentialShape
  comparisonPotentialShape : PhysicalNuclearPotentialShape
  thirdPotentialShape : PhysicalNuclearPotentialShape
  fourthPotentialShape : PhysicalNuclearPotentialShape
  selectedObservable : PhysicalNuclearObservableRole
  comparisonObservable : PhysicalNuclearObservableRole
  selectedInference : PhysicalNuclearInferenceRole
  spatialDimensionValue : Nat
  maximumAnalyzedEnergyMeVValue : Real
  zeroWaveNumberSquaredValue : Real
  selectedWaveNumberValue : Real
  selectedWaveNumberSquaredValue : Real
  selectedWaveNumberFourthPowerValue : Real
  reciprocalTripletScatteringLengthValue : Real
  tripletScatteringLengthValue : Real
  tripletEffectiveRangeValue : Real
  reportedTripletRangeValue : Real
  reportedTripletRangeUncertaintyValue : Real
  zeroEnergyPhaseFunctionValue : Real
  twoParameterPhaseFunctionValue : Real
  selectedExactPhaseFunctionValue : Real
  shapeCoefficientValue : Real
  omittedFourthOrderPhaseRemainderValue : Real
  comparisonWaveOverlapIntegralValue : Real
  zeroEnergyRangeOverlapIntegralValue : Real
  interiorReplacementErrorValue : Real
  interiorReplacementToleranceValue : Real
  normalizedCrossSectionValue : Real
  normalizedUnitarityUpperBoundValue : Real
  nearMaximumTruncatedCrossSectionValue : Real
  nearMaximumExactCrossSectionValue : Real
  firstVariationValue : Real
  exactVariationalPhaseValue : Real
  firstTrialPhaseValue : Real
  secondTrialPhaseValue : Real
  firstTrialWaveErrorValue : Real
  secondTrialWaveErrorValue : Real
  quadraticErrorCoefficientValue : Real
  originalTrialNormalizationValue : Real
  rescaledTrialNormalizationValue : Real
  originalNormalizedFunctionalPhaseValue : Real
  rescaledNormalizedFunctionalPhaseValue : Real
  squareWellScatteringLengthValue : Real
  yukawaScatteringLengthValue : Real
  squareWellEffectiveRangeValue : Real
  yukawaEffectiveRangeValue : Real
  squareWellIntrinsicRangeValue : Real
  yukawaIntrinsicRangeValue : Real
  squareWellShapeCoefficientValue : Real
  yukawaShapeCoefficientValue : Real
  experimentalShapeUncertaintyValue : Real
  acceptedShapeCoefficientMagnitudeValue : Real
  conventionalWellShapeCount : Nat
  deuteronBindingMomentumValue : Real
  boundStateRangeValue : Real
  boundStateRemainderValue : Real
  continuedMomentumImaginaryValue : Real
  continuedPhaseCotangentImaginaryValue : Real
  scatteringMatrixAtPoleMagnitudeValue : Real
  indirectDeuteronBindingEnergyKeVValue : Real
  indirectBindingEnergyUncertaintyKeVValue : Real
  directDeuteronBindingEnergyKeVValue : Real
  directBindingEnergyUncertaintyKeVValue : Real
  protonProtonEffectiveRangeValue : Real
  protonProtonRangeUncertaintyValue : Real
  borrowedNeutronProtonSingletRangeValue : Real
  neutronProtonSingletReciprocalLengthValue : Real
  neutralizedProtonProtonReciprocalLengthValue : Real
  chargedNeutralComparisonUncertaintyValue : Real
  chargedNeutralDifferenceValue : Real
  neutralizedProtonPhaseFunctionValue : Real
  coulombModifiedProtonPhaseFunctionValue : Real
  protonCoulombCorrectionValue : Real
  singletRangeUncertaintyValue : Real
  acceptedSingletRangeUncertaintyValue : Real
  interpolationRelativeErrorValue : Real
  exactRadialWronskianIdentityRetained : Bool
  finiteRangeExteriorCancellationRetained : Bool
  zeroEnergyInteriorReplacementApproximate : Bool
  stationaryFunctionalRetained : Bool
  stationaryPhaseErrorQuadratic : Bool
  stationaryFunctionalUpperBoundEstablished : Bool
  stationaryFunctionalLowerBoundEstablished : Bool
  trialNormalizationIndependenceRetained : Bool
  firstTwoPhaseCoefficientsRetained : Bool
  shapeSensitiveFourthOrderRemainderRetained : Bool
  zeroEnergyTrialMakesAllHigherOrdersVanish : Bool
  nextCrossSectionTermNeededNearMaximum : Bool
  truncatedCrossSectionUniformlyAccurateAtMaximum : Bool
  fourConventionalShapesRetained : Bool
  potentialShapeDeterminedByTwoParameters : Bool
  potentialFamilyExhaustive : Bool
  singletRangeDeterminedFromTripletData : Bool
  deuteronBoundStateApproximationControlled : Bool
  deuteronBindingMeasurementDiscrepancyResolved : Bool
  coulombModifiedChargedChannelAnalyzed : Bool
  chargedAndNeutralPhaseFunctionsConflated : Bool
  approximateSingletForceEqualityAssumedForBorrowedRange : Bool
  approximateChargeIndependenceRetained : Bool
  exactChargeIndependenceEstablished : Bool
  chargeDifferenceEstablishedForEveryPossibleShape : Bool
  tensorForceIncluded : Bool
  tensorForceCorrectionsCalculated : Bool
  interpolationValidOutsideReportedDomain : Bool

noncomputable section

def physicalBethe1949RadialEffectiveRangeReadout :
    PhysicalSourceEffectiveRangeReadout where
  source := .bethe1949ExactRadialComparison
  derivation := .exactWronskianIdentityAndZeroEnergyInteriorReplacement
  model := physicalEffectiveRangeModel
  selectedChannel := .neutronProtonTriplet
  comparisonChannel := .protonProtonSinglet
  selectedWave := .exactFiniteEnergyScatteringWave
  comparisonWave := .exactZeroEnergyReferenceWave
  boundStateWave := .analyticallyContinuedDeuteronWave
  selectedPotentialShape := .squareWell
  comparisonPotentialShape := .yukawa
  thirdPotentialShape := .gaussian
  fourthPotentialShape := .exponential
  selectedObservable := .neutralPhaseFunction
  comparisonObservable := .coulombModifiedPhaseFunction
  selectedInference := .exactRadialComparisonAndControlledInteriorReplacement
  spatialDimensionValue := 3
  maximumAnalyzedEnergyMeVValue := 20
  zeroWaveNumberSquaredValue := 0
  selectedWaveNumberValue := 1 / 2
  selectedWaveNumberSquaredValue := 1 / 4
  selectedWaveNumberFourthPowerValue := 1 / 16
  reciprocalTripletScatteringLengthValue := 161 / 800
  tripletScatteringLengthValue := 800 / 161
  tripletEffectiveRangeValue := 39 / 25
  reportedTripletRangeValue := 39 / 25
  reportedTripletRangeUncertaintyValue := 13 / 100
  zeroEnergyPhaseFunctionValue := -(161 / 800)
  twoParameterPhaseFunctionValue := -(1 / 160)
  selectedExactPhaseFunctionValue := -(3 / 320)
  shapeCoefficientValue := 1 / 20
  omittedFourthOrderPhaseRemainderValue := -(1 / 320)
  comparisonWaveOverlapIntegralValue := 307 / 400
  zeroEnergyRangeOverlapIntegralValue := 39 / 50
  interiorReplacementErrorValue := -(1 / 80)
  interiorReplacementToleranceValue := 1 / 50
  normalizedCrossSectionValue := 102400 / 25609
  normalizedUnitarityUpperBoundValue := 4
  nearMaximumTruncatedCrossSectionValue := 4
  nearMaximumExactCrossSectionValue := 10000 / 2501
  firstVariationValue := 1
  exactVariationalPhaseValue := 0
  firstTrialPhaseValue := 0
  secondTrialPhaseValue := 0
  firstTrialWaveErrorValue := 0
  secondTrialWaveErrorValue := 0
  quadraticErrorCoefficientValue := 0
  originalTrialNormalizationValue := 0
  rescaledTrialNormalizationValue := 0
  originalNormalizedFunctionalPhaseValue := 0
  rescaledNormalizedFunctionalPhaseValue := 0
  squareWellScatteringLengthValue := 800 / 161
  yukawaScatteringLengthValue := 800 / 161
  squareWellEffectiveRangeValue := 39 / 25
  yukawaEffectiveRangeValue := 39 / 25
  squareWellIntrinsicRangeValue := 37 / 20
  yukawaIntrinsicRangeValue := 5 / 2
  squareWellShapeCoefficientValue := 1 / 20
  yukawaShapeCoefficientValue := -(1 / 20)
  experimentalShapeUncertaintyValue := 1 / 5
  acceptedShapeCoefficientMagnitudeValue := 1 / 10
  conventionalWellShapeCount := 4
  deuteronBindingMomentumValue := 1 / 4
  boundStateRangeValue := 39 / 25
  boundStateRemainderValue := 0
  continuedMomentumImaginaryValue := -(1 / 4)
  continuedPhaseCotangentImaginaryValue := -1
  scatteringMatrixAtPoleMagnitudeValue := 0
  indirectDeuteronBindingEnergyKeVValue := 2208
  indirectBindingEnergyUncertaintyKeVValue := 7
  directDeuteronBindingEnergyKeVValue := 2237
  directBindingEnergyUncertaintyKeVValue := 5
  protonProtonEffectiveRangeValue := 271 / 100
  protonProtonRangeUncertaintyValue := 13 / 100
  borrowedNeutronProtonSingletRangeValue := 27 / 10
  neutronProtonSingletReciprocalLengthValue := -(21 / 50)
  neutralizedProtonProtonReciprocalLengthValue := -(2 / 5)
  chargedNeutralComparisonUncertaintyValue := 1 / 100
  chargedNeutralDifferenceValue := 1 / 50
  neutralizedProtonPhaseFunctionValue := 591 / 800
  coulombModifiedProtonPhaseFunctionValue := 3 / 4
  protonCoulombCorrectionValue := 9 / 800
  singletRangeUncertaintyValue := 1
  acceptedSingletRangeUncertaintyValue := 1 / 10
  interpolationRelativeErrorValue := 0
  exactRadialWronskianIdentityRetained := true
  finiteRangeExteriorCancellationRetained := true
  zeroEnergyInteriorReplacementApproximate := true
  stationaryFunctionalRetained := false
  stationaryPhaseErrorQuadratic := false
  stationaryFunctionalUpperBoundEstablished := false
  stationaryFunctionalLowerBoundEstablished := false
  trialNormalizationIndependenceRetained := false
  firstTwoPhaseCoefficientsRetained := true
  shapeSensitiveFourthOrderRemainderRetained := true
  zeroEnergyTrialMakesAllHigherOrdersVanish := false
  nextCrossSectionTermNeededNearMaximum := true
  truncatedCrossSectionUniformlyAccurateAtMaximum := false
  fourConventionalShapesRetained := true
  potentialShapeDeterminedByTwoParameters := false
  potentialFamilyExhaustive := false
  singletRangeDeterminedFromTripletData := false
  deuteronBoundStateApproximationControlled := true
  deuteronBindingMeasurementDiscrepancyResolved := false
  coulombModifiedChargedChannelAnalyzed := true
  chargedAndNeutralPhaseFunctionsConflated := false
  approximateSingletForceEqualityAssumedForBorrowedRange := true
  approximateChargeIndependenceRetained := true
  exactChargeIndependenceEstablished := false
  chargeDifferenceEstablishedForEveryPossibleShape := false
  tensorForceIncluded := false
  tensorForceCorrectionsCalculated := false
  interpolationValidOutsideReportedDomain := false

def physicalBlattJackson1949StationaryEffectiveRangeReadout :
    PhysicalSourceEffectiveRangeReadout :=
  { physicalBethe1949RadialEffectiveRangeReadout with
      source := .blattJackson1949StationarySchwingerFunctional
      derivation := .stationaryFunctionalAndQuadraticZeroEnergyTrialError
      comparisonChannel := .neutronProtonSinglet
      selectedWave := .zeroEnergyVariationalTrialWave
      comparisonWave := .exactFiniteEnergyScatteringWave
      comparisonObservable := .deuteronBoundStatePole
      selectedInference := .stationaryTrialAndQuadraticPhaseError
      maximumAnalyzedEnergyMeVValue := 10
      firstVariationValue := 0
      exactVariationalPhaseValue := -(3 / 320)
      firstTrialPhaseValue := -(3 / 320) + 1 / 256
      secondTrialPhaseValue := -(3 / 320) - 1 / 256
      firstTrialWaveErrorValue := 1 / 16
      secondTrialWaveErrorValue := 1 / 16
      quadraticErrorCoefficientValue := 1
      originalTrialNormalizationValue := 1
      rescaledTrialNormalizationValue := 3
      originalNormalizedFunctionalPhaseValue := -(3 / 320)
      rescaledNormalizedFunctionalPhaseValue := -(3 / 320)
      interpolationRelativeErrorValue := 1 / 5000
      exactRadialWronskianIdentityRetained := false
      finiteRangeExteriorCancellationRetained := false
      stationaryFunctionalRetained := true
      stationaryPhaseErrorQuadratic := true
      trialNormalizationIndependenceRetained := true
      coulombModifiedChargedChannelAnalyzed := false
      approximateSingletForceEqualityAssumedForBorrowedRange := false }

def PhysicalNeutralTwoParameterPhaseLawAt
    (readout : PhysicalSourceEffectiveRangeReadout) : Prop :=
  readout.model.NonvacuousEffectiveRangeReductionAt ∧
    readout.selectedChannel = .neutronProtonTriplet ∧
      readout.selectedObservable = .neutralPhaseFunction ∧
        readout.spatialDimensionValue = 3 ∧
          0 < readout.selectedWaveNumberValue ∧
            readout.selectedWaveNumberSquaredValue =
                readout.selectedWaveNumberValue ^ 2 ∧
              readout.selectedWaveNumberFourthPowerValue =
                  readout.selectedWaveNumberSquaredValue ^ 2 ∧
                readout.zeroWaveNumberSquaredValue = 0 ∧
                  0 < readout.tripletScatteringLengthValue ∧
                    readout.reciprocalTripletScatteringLengthValue *
                        readout.tripletScatteringLengthValue = 1 ∧
                      0 < readout.tripletEffectiveRangeValue ∧
                        readout.zeroEnergyPhaseFunctionValue =
                            -readout.reciprocalTripletScatteringLengthValue ∧
                          readout.twoParameterPhaseFunctionValue =
                              -readout.reciprocalTripletScatteringLengthValue +
                                (1 / 2 : Real) *
                                  readout.tripletEffectiveRangeValue *
                                    readout.selectedWaveNumberSquaredValue ∧
                            readout.omittedFourthOrderPhaseRemainderValue =
                                -readout.shapeCoefficientValue *
                                  readout.selectedWaveNumberFourthPowerValue ∧
                              readout.selectedExactPhaseFunctionValue =
                                  readout.twoParameterPhaseFunctionValue +
                                    readout.omittedFourthOrderPhaseRemainderValue ∧
                                readout.firstTwoPhaseCoefficientsRetained = true ∧
                                  readout.shapeSensitiveFourthOrderRemainderRetained =
                                      true ∧
                                    readout.zeroEnergyTrialMakesAllHigherOrdersVanish =
                                      false

def PhysicalBetheExactRadialComparisonAt
    (readout : PhysicalSourceEffectiveRangeReadout) : Prop :=
  PhysicalNeutralTwoParameterPhaseLawAt readout ∧
    readout.source = .bethe1949ExactRadialComparison ∧
      readout.derivation =
          .exactWronskianIdentityAndZeroEnergyInteriorReplacement ∧
        readout.selectedWave = .exactFiniteEnergyScatteringWave ∧
          readout.comparisonWave = .exactZeroEnergyReferenceWave ∧
            readout.selectedInference =
                .exactRadialComparisonAndControlledInteriorReplacement ∧
              readout.selectedExactPhaseFunctionValue -
                  readout.zeroEnergyPhaseFunctionValue =
                (readout.selectedWaveNumberSquaredValue -
                  readout.zeroWaveNumberSquaredValue) *
                    readout.comparisonWaveOverlapIntegralValue ∧
                readout.tripletEffectiveRangeValue =
                    2 * readout.zeroEnergyRangeOverlapIntegralValue ∧
                  readout.comparisonWaveOverlapIntegralValue =
                      readout.zeroEnergyRangeOverlapIntegralValue +
                        readout.interiorReplacementErrorValue ∧
                    |readout.interiorReplacementErrorValue| <
                        readout.interiorReplacementToleranceValue ∧
                      readout.exactRadialWronskianIdentityRetained = true ∧
                        readout.finiteRangeExteriorCancellationRetained = true ∧
                          readout.zeroEnergyInteriorReplacementApproximate = true ∧
                            readout.stationaryFunctionalRetained = false

def PhysicalBetheUnitarityAndDeuteronExtractionAt
    (readout : PhysicalSourceEffectiveRangeReadout) : Prop :=
  PhysicalBetheExactRadialComparisonAt readout ∧
    readout.normalizedCrossSectionValue =
        1 / (readout.selectedWaveNumberSquaredValue +
          readout.selectedExactPhaseFunctionValue ^ 2) ∧
      readout.normalizedUnitarityUpperBoundValue =
          1 / readout.selectedWaveNumberSquaredValue ∧
        readout.normalizedCrossSectionValue <
            readout.normalizedUnitarityUpperBoundValue ∧
          readout.nearMaximumExactCrossSectionValue <
              readout.nearMaximumTruncatedCrossSectionValue ∧
            readout.nextCrossSectionTermNeededNearMaximum = true ∧
              readout.truncatedCrossSectionUniformlyAccurateAtMaximum = false ∧
                0 < readout.deuteronBindingMomentumValue ∧
                  readout.reciprocalTripletScatteringLengthValue =
                    readout.deuteronBindingMomentumValue -
                      (1 / 2 : Real) *
                        readout.deuteronBindingMomentumValue ^ 2 *
                          readout.boundStateRangeValue +
                            readout.boundStateRemainderValue ∧
                    readout.boundStateRangeValue =
                        readout.tripletEffectiveRangeValue ∧
                      readout.reportedTripletRangeValue = (39 / 25 : Real) ∧
                        readout.reportedTripletRangeUncertaintyValue =
                            (13 / 100 : Real) ∧
                          readout.deuteronBoundStateApproximationControlled = true ∧
                            readout.indirectBindingEnergyUncertaintyKeVValue +
                                readout.directBindingEnergyUncertaintyKeVValue <
                              readout.directDeuteronBindingEnergyKeVValue -
                                readout.indirectDeuteronBindingEnergyKeVValue ∧
                              readout.deuteronBindingMeasurementDiscrepancyResolved =
                                false

def PhysicalBetheCoulombAndConditionalChargeScopeAt
    (readout : PhysicalSourceEffectiveRangeReadout) : Prop :=
  PhysicalBetheUnitarityAndDeuteronExtractionAt readout ∧
    readout.comparisonChannel = .protonProtonSinglet ∧
      readout.comparisonObservable = .coulombModifiedPhaseFunction ∧
        readout.protonProtonEffectiveRangeValue = (271 / 100 : Real) ∧
          readout.protonProtonRangeUncertaintyValue = (13 / 100 : Real) ∧
            readout.coulombModifiedProtonPhaseFunctionValue =
                readout.neutralizedProtonPhaseFunctionValue +
                  readout.protonCoulombCorrectionValue ∧
              readout.protonCoulombCorrectionValue ≠ 0 ∧
                readout.chargedNeutralDifferenceValue =
                    |readout.neutronProtonSingletReciprocalLengthValue -
                      readout.neutralizedProtonProtonReciprocalLengthValue| ∧
                  readout.chargedNeutralComparisonUncertaintyValue <
                      readout.chargedNeutralDifferenceValue ∧
                    readout.borrowedNeutronProtonSingletRangeValue =
                        (27 / 10 : Real) ∧
                      readout.coulombModifiedChargedChannelAnalyzed = true ∧
                        readout.chargedAndNeutralPhaseFunctionsConflated = false ∧
                          readout.approximateSingletForceEqualityAssumedForBorrowedRange =
                              true ∧
                            readout.approximateChargeIndependenceRetained = true ∧
                              readout.exactChargeIndependenceEstablished = false ∧
                                readout.chargeDifferenceEstablishedForEveryPossibleShape =
                                  false

def PhysicalBlattJacksonStationaryQuadraticErrorAt
    (readout : PhysicalSourceEffectiveRangeReadout) : Prop :=
  PhysicalNeutralTwoParameterPhaseLawAt readout ∧
    readout.source = .blattJackson1949StationarySchwingerFunctional ∧
      readout.derivation =
          .stationaryFunctionalAndQuadraticZeroEnergyTrialError ∧
        readout.selectedWave = .zeroEnergyVariationalTrialWave ∧
          readout.comparisonWave = .exactFiniteEnergyScatteringWave ∧
            readout.selectedInference = .stationaryTrialAndQuadraticPhaseError ∧
              readout.maximumAnalyzedEnergyMeVValue = 10 ∧
                readout.firstVariationValue = 0 ∧
                  0 < readout.quadraticErrorCoefficientValue ∧
                    |readout.firstTrialPhaseValue -
                        readout.exactVariationalPhaseValue| ≤
                      readout.quadraticErrorCoefficientValue *
                        readout.firstTrialWaveErrorValue ^ 2 ∧
                      |readout.secondTrialPhaseValue -
                          readout.exactVariationalPhaseValue| ≤
                        readout.quadraticErrorCoefficientValue *
                          readout.secondTrialWaveErrorValue ^ 2 ∧
                        readout.firstTrialPhaseValue >
                            readout.exactVariationalPhaseValue ∧
                          readout.secondTrialPhaseValue <
                              readout.exactVariationalPhaseValue ∧
                            readout.originalTrialNormalizationValue ≠
                                readout.rescaledTrialNormalizationValue ∧
                              readout.originalNormalizedFunctionalPhaseValue =
                                  readout.rescaledNormalizedFunctionalPhaseValue ∧
                                readout.stationaryFunctionalRetained = true ∧
                                  readout.stationaryPhaseErrorQuadratic = true ∧
                                    readout.stationaryFunctionalUpperBoundEstablished =
                                        false ∧
                                      readout.stationaryFunctionalLowerBoundEstablished =
                                          false ∧
                                        readout.trialNormalizationIndependenceRetained =
                                          true

def PhysicalBlattJacksonShapeFamilyAndBoundStateAt
    (readout : PhysicalSourceEffectiveRangeReadout) : Prop :=
  PhysicalBlattJacksonStationaryQuadraticErrorAt readout ∧
    readout.selectedPotentialShape = .squareWell ∧
      readout.comparisonPotentialShape = .yukawa ∧
        readout.thirdPotentialShape = .gaussian ∧
          readout.fourthPotentialShape = .exponential ∧
            readout.conventionalWellShapeCount = 4 ∧
              readout.squareWellScatteringLengthValue =
                  readout.yukawaScatteringLengthValue ∧
                readout.squareWellEffectiveRangeValue =
                    readout.yukawaEffectiveRangeValue ∧
                  readout.squareWellIntrinsicRangeValue ≠
                      readout.yukawaIntrinsicRangeValue ∧
                    readout.squareWellShapeCoefficientValue ≠
                        readout.yukawaShapeCoefficientValue ∧
                      |readout.squareWellShapeCoefficientValue| ≤
                          readout.acceptedShapeCoefficientMagnitudeValue ∧
                        |readout.yukawaShapeCoefficientValue| ≤
                            readout.acceptedShapeCoefficientMagnitudeValue ∧
                          |readout.squareWellShapeCoefficientValue -
                              readout.yukawaShapeCoefficientValue| <
                            readout.experimentalShapeUncertaintyValue ∧
                            readout.continuedMomentumImaginaryValue =
                                -readout.deuteronBindingMomentumValue ∧
                              readout.continuedPhaseCotangentImaginaryValue = -1 ∧
                                readout.scatteringMatrixAtPoleMagnitudeValue = 0 ∧
                                  readout.deuteronBindingMomentumValue =
                                    readout.reciprocalTripletScatteringLengthValue +
                                      (1 / 2 : Real) *
                                        readout.tripletEffectiveRangeValue *
                                          readout.deuteronBindingMomentumValue ^ 2 +
                                            readout.boundStateRemainderValue ∧
                                    readout.reportedTripletRangeValue =
                                        (39 / 25 : Real) ∧
                                      readout.reportedTripletRangeUncertaintyValue =
                                          (13 / 100 : Real) ∧
                                        readout.singletRangeUncertaintyValue >
                                            readout.acceptedSingletRangeUncertaintyValue ∧
                                          readout.interpolationRelativeErrorValue =
                                              (1 / 5000 : Real) ∧
                                            readout.fourConventionalShapesRetained =
                                                true ∧
                                              readout.potentialShapeDeterminedByTwoParameters =
                                                  false ∧
                                                readout.potentialFamilyExhaustive =
                                                    false ∧
                                                  readout.singletRangeDeterminedFromTripletData =
                                                      false ∧
                                                    readout.tensorForceIncluded = false ∧
                                                      readout.tensorForceCorrectionsCalculated =
                                                          false ∧
                                                        readout.coulombModifiedChargedChannelAnalyzed =
                                                            false ∧
                                                          readout.interpolationValidOutsideReportedDomain =
                                                            false

def physicalNeutralPhaseFourthOrderErasedControl :=
  { physicalBethe1949RadialEffectiveRangeReadout with
      omittedFourthOrderPhaseRemainderValue := 0 }

def physicalNeutralScatteringLengthSignReversedControl :=
  { physicalBethe1949RadialEffectiveRangeReadout with
      zeroEnergyPhaseFunctionValue := 161 / 800 }

def physicalBetheWronskianOverlapErasedControl :=
  { physicalBethe1949RadialEffectiveRangeReadout with
      comparisonWaveOverlapIntegralValue := 0 }

def physicalBetheExactInteriorReplacementClaimedControl :=
  { physicalBethe1949RadialEffectiveRangeReadout with
      interiorReplacementErrorValue := 0 }

def physicalBetheCrossSectionNearMaximumTruncatedControl :=
  { physicalBethe1949RadialEffectiveRangeReadout with
      nextCrossSectionTermNeededNearMaximum := false }

def physicalBetheBoundStateRangeReplacementErasedControl :=
  { physicalBethe1949RadialEffectiveRangeReadout with
      boundStateRangeValue := 1 }

def physicalBetheDiscrepantBindingMeasurementsResolvedControl :=
  { physicalBethe1949RadialEffectiveRangeReadout with
      deuteronBindingMeasurementDiscrepancyResolved := true }

def physicalBetheCoulombCorrectionErasedControl :=
  { physicalBethe1949RadialEffectiveRangeReadout with
      protonCoulombCorrectionValue := 0 }

def physicalBetheExactChargeIndependenceClaimedControl :=
  { physicalBethe1949RadialEffectiveRangeReadout with
      exactChargeIndependenceEstablished := true }

def physicalBetheBorrowedSingletRangeAssumptionErasedControl :=
  { physicalBethe1949RadialEffectiveRangeReadout with
      approximateSingletForceEqualityAssumedForBorrowedRange := false }

def physicalBlattJacksonStationarityErasedControl :=
  { physicalBlattJackson1949StationaryEffectiveRangeReadout with
      firstVariationValue := 1 }

def physicalBlattJacksonQuadraticTrialErrorErasedControl :=
  { physicalBlattJackson1949StationaryEffectiveRangeReadout with
      firstTrialWaveErrorValue := 1 / 32 }

def physicalBlattJacksonUpperBoundClaimedControl :=
  { physicalBlattJackson1949StationaryEffectiveRangeReadout with
      stationaryFunctionalUpperBoundEstablished := true }

def physicalBlattJacksonLowerBoundClaimedControl :=
  { physicalBlattJackson1949StationaryEffectiveRangeReadout with
      stationaryFunctionalLowerBoundEstablished := true }

def physicalBlattJacksonNormalizationDependenceControl :=
  { physicalBlattJackson1949StationaryEffectiveRangeReadout with
      rescaledNormalizedFunctionalPhaseValue := 1 }

def physicalBlattJacksonPotentialShapeIdentifiedControl :=
  { physicalBlattJackson1949StationaryEffectiveRangeReadout with
      potentialShapeDeterminedByTwoParameters := true }

def physicalBlattJacksonIntrinsicAndEffectiveRangeConflatedControl :=
  { physicalBlattJackson1949StationaryEffectiveRangeReadout with
      squareWellIntrinsicRangeValue := 5 / 2 }

def physicalBlattJacksonSingletRangeDeterminedControl :=
  { physicalBlattJackson1949StationaryEffectiveRangeReadout with
      singletRangeDeterminedFromTripletData := true }

def physicalBlattJacksonTensorForceComputedControl :=
  { physicalBlattJackson1949StationaryEffectiveRangeReadout with
      tensorForceCorrectionsCalculated := true }

def physicalBlattJacksonProtonCoulombChannelClaimedControl :=
  { physicalBlattJackson1949StationaryEffectiveRangeReadout with
      coulombModifiedChargedChannelAnalyzed := true }

def physicalBlattJacksonInterpolationOutsideDomainControl :=
  { physicalBlattJackson1949StationaryEffectiveRangeReadout with
      interpolationValidOutsideReportedDomain := true }

def physicalEffectiveRangePossibility :
    PossibilityStatusContext
      PhysicalEffectiveRangeScopeClaim PhysicalEffectiveRangeSource where
  consideredPossibleAt claim source :=
    match claim, source with
    | .uniquePotentialShapeFromTwoParameters,
        .bethe1949ExactRadialComparison => True
    | .exactChargeIndependence,
        .bethe1949ExactRadialComparison => True
    | .discrepantDeuteronBindingMeasurementsResolved,
        .bethe1949ExactRadialComparison => True
    | .stationaryFunctionalUpperBound,
        .blattJackson1949StationarySchwingerFunctional => True
    | .stationaryFunctionalLowerBound,
        .blattJackson1949StationarySchwingerFunctional => True
    | .singletRangeDeterminedFromTripletData,
        .blattJackson1949StationarySchwingerFunctional => True
    | .tensorForceEffectsComputed,
        .blattJackson1949StationarySchwingerFunctional => True
    | .allPotentialShapesExhaustivelyAnalyzed,
        .blattJackson1949StationarySchwingerFunctional => True
    | _, _ => False

def physicalEffectiveRangeEstablishment :
    EstablishmentStatusContext
      PhysicalEffectiveRangeScopeClaim PhysicalEffectiveRangeSource where
  establishedAt claim source :=
    match claim, source with
    | .exactNeutralRadialComparisonIdentity,
        .bethe1949ExactRadialComparison => True
    | .approximateZeroEnergyInteriorReplacement,
        .bethe1949ExactRadialComparison => True
    | .sharedNeutralTwoParameterPhaseLaw,
        .bethe1949ExactRadialComparison => True
    | .approximateDeuteronBoundStateRelation,
        .bethe1949ExactRadialComparison => True
    | .qualifiedTripletRangeMeasurement,
        .bethe1949ExactRadialComparison => True
    | .conditionalCoulombSubtractedChargeComparison,
        .bethe1949ExactRadialComparison => True
    | .stationaryFunctionalQuadraticTrialError,
        .blattJackson1949StationarySchwingerFunctional => True
    | .sharedNeutralTwoParameterPhaseLaw,
        .blattJackson1949StationarySchwingerFunctional => True
    | .nonzeroShapeSensitiveFourthOrderTerm,
        .blattJackson1949StationarySchwingerFunctional => True
    | .approximateDeuteronBoundStateRelation,
        .blattJackson1949StationarySchwingerFunctional => True
    | .qualifiedTripletRangeMeasurement,
        .blattJackson1949StationarySchwingerFunctional => True
    | .fourConventionalPotentialShapes,
        .blattJackson1949StationarySchwingerFunctional => True
    | _, _ => False

theorem physical_bethe_exact_radial_comparison_is_nonvacuous :
    PhysicalBetheExactRadialComparisonAt
        physicalBethe1949RadialEffectiveRangeReadout ∧
      physicalBethe1949RadialEffectiveRangeReadout.tripletEffectiveRangeValue =
        (39 / 25 : Real) := by
  norm_num [PhysicalBetheExactRadialComparisonAt,
    PhysicalNeutralTwoParameterPhaseLawAt,
    physicalBethe1949RadialEffectiveRangeReadout,
    physicalEffectiveRangeModel, physicalEffectiveRangeContext,
    EffectiveRangeReductionCalculationModel.NonvacuousEffectiveRangeReductionAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    selectedModel, modelAt]
  aesop

theorem physical_bethe_unitarity_and_deuteron_extraction_are_nonvacuous :
    PhysicalBetheUnitarityAndDeuteronExtractionAt
        physicalBethe1949RadialEffectiveRangeReadout ∧
      physicalBethe1949RadialEffectiveRangeReadout.reportedTripletRangeUncertaintyValue =
        (13 / 100 : Real) := by
  norm_num [PhysicalBetheUnitarityAndDeuteronExtractionAt,
    PhysicalBetheExactRadialComparisonAt,
    PhysicalNeutralTwoParameterPhaseLawAt,
    physicalBethe1949RadialEffectiveRangeReadout,
    physicalEffectiveRangeModel, physicalEffectiveRangeContext,
    EffectiveRangeReductionCalculationModel.NonvacuousEffectiveRangeReductionAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    selectedModel, modelAt]
  refine ⟨rfl, ?_⟩
  change (12 : Real) < 29
  norm_num

theorem physical_bethe_conditional_coulomb_charge_comparison_is_nonvacuous :
    PhysicalBetheCoulombAndConditionalChargeScopeAt
        physicalBethe1949RadialEffectiveRangeReadout ∧
      physicalBethe1949RadialEffectiveRangeReadout.chargedNeutralDifferenceValue =
        (1 / 50 : Real) := by
  norm_num [PhysicalBetheCoulombAndConditionalChargeScopeAt,
    PhysicalBetheUnitarityAndDeuteronExtractionAt,
    PhysicalBetheExactRadialComparisonAt,
    PhysicalNeutralTwoParameterPhaseLawAt,
    physicalBethe1949RadialEffectiveRangeReadout,
    physicalEffectiveRangeModel, physicalEffectiveRangeContext,
    EffectiveRangeReductionCalculationModel.NonvacuousEffectiveRangeReductionAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    selectedModel, modelAt]
  refine ⟨rfl, ?_⟩
  change (12 : Real) < 29
  norm_num

theorem physical_blatt_jackson_stationary_quadratic_error_is_nonvacuous :
    PhysicalBlattJacksonStationaryQuadraticErrorAt
        physicalBlattJackson1949StationaryEffectiveRangeReadout ∧
      physicalBlattJackson1949StationaryEffectiveRangeReadout.firstVariationValue =
        0 := by
  norm_num [PhysicalBlattJacksonStationaryQuadraticErrorAt,
    PhysicalNeutralTwoParameterPhaseLawAt,
    physicalBlattJackson1949StationaryEffectiveRangeReadout,
    physicalBethe1949RadialEffectiveRangeReadout,
    physicalEffectiveRangeModel, physicalEffectiveRangeContext,
    EffectiveRangeReductionCalculationModel.NonvacuousEffectiveRangeReductionAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    selectedModel, modelAt]
  aesop

theorem physical_blatt_jackson_shape_family_and_deuteron_pole_are_nonvacuous :
    PhysicalBlattJacksonShapeFamilyAndBoundStateAt
        physicalBlattJackson1949StationaryEffectiveRangeReadout ∧
      physicalBlattJackson1949StationaryEffectiveRangeReadout.conventionalWellShapeCount =
        4 := by
  norm_num [PhysicalBlattJacksonShapeFamilyAndBoundStateAt,
    PhysicalBlattJacksonStationaryQuadraticErrorAt,
    PhysicalNeutralTwoParameterPhaseLawAt,
    physicalBlattJackson1949StationaryEffectiveRangeReadout,
    physicalBethe1949RadialEffectiveRangeReadout,
    physicalEffectiveRangeModel, physicalEffectiveRangeContext,
    EffectiveRangeReductionCalculationModel.NonvacuousEffectiveRangeReductionAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    selectedModel, modelAt]
  aesop

theorem effective_range_phase_law_retains_nonzero_shape_sensitive_fourth_order_term :
    physicalBethe1949RadialEffectiveRangeReadout.omittedFourthOrderPhaseRemainderValue ≠
        0 ∧
      ¬PhysicalNeutralTwoParameterPhaseLawAt
        physicalNeutralPhaseFourthOrderErasedControl := by
  norm_num [PhysicalNeutralTwoParameterPhaseLawAt,
    physicalNeutralPhaseFourthOrderErasedControl,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem effective_range_zero_energy_phase_fixes_scattering_length_sign :
    ¬PhysicalNeutralTwoParameterPhaseLawAt
      physicalNeutralScatteringLengthSignReversedControl := by
  norm_num [PhysicalNeutralTwoParameterPhaseLawAt,
    physicalNeutralScatteringLengthSignReversedControl,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem bethe_exact_radial_identity_requires_selected_overlap_integral :
    ¬PhysicalBetheExactRadialComparisonAt
      physicalBetheWronskianOverlapErasedControl := by
  norm_num [PhysicalBetheExactRadialComparisonAt,
    physicalBetheWronskianOverlapErasedControl,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem bethe_exact_comparison_does_not_make_interior_replacement_exact :
    physicalBethe1949RadialEffectiveRangeReadout.interiorReplacementErrorValue ≠
        0 ∧
      ¬PhysicalBetheExactRadialComparisonAt
        physicalBetheExactInteriorReplacementClaimedControl := by
  norm_num [PhysicalBetheExactRadialComparisonAt,
    physicalBetheExactInteriorReplacementClaimedControl,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem bethe_unitarity_maximum_requires_next_cross_section_term :
    physicalBethe1949RadialEffectiveRangeReadout.nextCrossSectionTermNeededNearMaximum =
        true ∧
      ¬PhysicalBetheUnitarityAndDeuteronExtractionAt
        physicalBetheCrossSectionNearMaximumTruncatedControl := by
  norm_num [PhysicalBetheUnitarityAndDeuteronExtractionAt,
    physicalBetheCrossSectionNearMaximumTruncatedControl,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem bethe_bound_state_relation_requires_controlled_range_replacement :
    ¬PhysicalBetheUnitarityAndDeuteronExtractionAt
      physicalBetheBoundStateRangeReplacementErasedControl := by
  norm_num [PhysicalBetheUnitarityAndDeuteronExtractionAt,
    physicalBetheBoundStateRangeReplacementErasedControl,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem bethe_discrepant_deuteron_binding_measurements_remain_unresolved :
    physicalBethe1949RadialEffectiveRangeReadout.indirectDeuteronBindingEnergyKeVValue =
        2208 ∧
      physicalBethe1949RadialEffectiveRangeReadout.directDeuteronBindingEnergyKeVValue =
          2237 ∧
        ¬PhysicalBetheUnitarityAndDeuteronExtractionAt
          physicalBetheDiscrepantBindingMeasurementsResolvedControl := by
  norm_num [PhysicalBetheUnitarityAndDeuteronExtractionAt,
    physicalBetheDiscrepantBindingMeasurementsResolvedControl,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem bethe_proton_channel_requires_nonzero_coulomb_phase_correction :
    physicalBethe1949RadialEffectiveRangeReadout.protonCoulombCorrectionValue ≠
        0 ∧
      ¬PhysicalBetheCoulombAndConditionalChargeScopeAt
        physicalBetheCoulombCorrectionErasedControl := by
  norm_num [PhysicalBetheCoulombAndConditionalChargeScopeAt,
    physicalBetheCoulombCorrectionErasedControl,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem bethe_charge_comparison_is_approximate_not_exact_charge_independence :
    physicalBethe1949RadialEffectiveRangeReadout.approximateChargeIndependenceRetained =
        true ∧
      physicalBethe1949RadialEffectiveRangeReadout.exactChargeIndependenceEstablished =
          false ∧
        ¬PhysicalBetheCoulombAndConditionalChargeScopeAt
          physicalBetheExactChargeIndependenceClaimedControl := by
  norm_num [PhysicalBetheCoulombAndConditionalChargeScopeAt,
    physicalBetheExactChargeIndependenceClaimedControl,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem bethe_singlet_range_borrowing_requires_force_equality_assumption :
    ¬PhysicalBetheCoulombAndConditionalChargeScopeAt
      physicalBetheBorrowedSingletRangeAssumptionErasedControl := by
  norm_num [PhysicalBetheCoulombAndConditionalChargeScopeAt,
    physicalBetheBorrowedSingletRangeAssumptionErasedControl,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem blatt_jackson_stationarity_requires_zero_first_variation :
    ¬PhysicalBlattJacksonStationaryQuadraticErrorAt
      physicalBlattJacksonStationarityErasedControl := by
  norm_num [PhysicalBlattJacksonStationaryQuadraticErrorAt,
    physicalBlattJacksonStationarityErasedControl,
    physicalBlattJackson1949StationaryEffectiveRangeReadout,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem blatt_jackson_trial_phase_error_is_quadratic_not_linear :
    ¬PhysicalBlattJacksonStationaryQuadraticErrorAt
      physicalBlattJacksonQuadraticTrialErrorErasedControl := by
  norm_num [PhysicalBlattJacksonStationaryQuadraticErrorAt,
    physicalBlattJacksonQuadraticTrialErrorErasedControl,
    physicalBlattJackson1949StationaryEffectiveRangeReadout,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem blatt_jackson_stationary_scattering_functional_supplies_no_bound_direction :
    ¬PhysicalBlattJacksonStationaryQuadraticErrorAt
        physicalBlattJacksonUpperBoundClaimedControl ∧
      ¬PhysicalBlattJacksonStationaryQuadraticErrorAt
        physicalBlattJacksonLowerBoundClaimedControl := by
  norm_num [PhysicalBlattJacksonStationaryQuadraticErrorAt,
    physicalBlattJacksonUpperBoundClaimedControl,
    physicalBlattJacksonLowerBoundClaimedControl,
    physicalBlattJackson1949StationaryEffectiveRangeReadout,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem blatt_jackson_stationary_functional_is_trial_normalization_independent :
    physicalBlattJackson1949StationaryEffectiveRangeReadout.originalTrialNormalizationValue ≠
        physicalBlattJackson1949StationaryEffectiveRangeReadout.rescaledTrialNormalizationValue ∧
      ¬PhysicalBlattJacksonStationaryQuadraticErrorAt
        physicalBlattJacksonNormalizationDependenceControl := by
  norm_num [PhysicalBlattJacksonStationaryQuadraticErrorAt,
    physicalBlattJacksonNormalizationDependenceControl,
    physicalBlattJackson1949StationaryEffectiveRangeReadout,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem blatt_jackson_two_parameter_fit_does_not_select_potential_shape :
    physicalBlattJackson1949StationaryEffectiveRangeReadout.squareWellEffectiveRangeValue =
        physicalBlattJackson1949StationaryEffectiveRangeReadout.yukawaEffectiveRangeValue ∧
      physicalBlattJackson1949StationaryEffectiveRangeReadout.squareWellIntrinsicRangeValue ≠
          physicalBlattJackson1949StationaryEffectiveRangeReadout.yukawaIntrinsicRangeValue ∧
        ¬PhysicalBlattJacksonShapeFamilyAndBoundStateAt
          physicalBlattJacksonPotentialShapeIdentifiedControl := by
  norm_num [PhysicalBlattJacksonShapeFamilyAndBoundStateAt,
    physicalBlattJacksonPotentialShapeIdentifiedControl,
    physicalBlattJackson1949StationaryEffectiveRangeReadout,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem blatt_jackson_intrinsic_range_is_not_the_effective_range :
    ¬PhysicalBlattJacksonShapeFamilyAndBoundStateAt
      physicalBlattJacksonIntrinsicAndEffectiveRangeConflatedControl := by
  norm_num [PhysicalBlattJacksonShapeFamilyAndBoundStateAt,
    physicalBlattJacksonIntrinsicAndEffectiveRangeConflatedControl,
    physicalBlattJackson1949StationaryEffectiveRangeReadout,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem blatt_jackson_triplet_extraction_does_not_determine_singlet_range :
    physicalBlattJackson1949StationaryEffectiveRangeReadout.singletRangeUncertaintyValue >
        physicalBlattJackson1949StationaryEffectiveRangeReadout.acceptedSingletRangeUncertaintyValue ∧
      ¬PhysicalBlattJacksonShapeFamilyAndBoundStateAt
        physicalBlattJacksonSingletRangeDeterminedControl := by
  norm_num [PhysicalBlattJacksonShapeFamilyAndBoundStateAt,
    physicalBlattJacksonSingletRangeDeterminedControl,
    physicalBlattJackson1949StationaryEffectiveRangeReadout,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem blatt_jackson_central_force_calculation_does_not_include_tensor_corrections :
    physicalBlattJackson1949StationaryEffectiveRangeReadout.tensorForceIncluded =
        false ∧
      physicalBlattJackson1949StationaryEffectiveRangeReadout.tensorForceCorrectionsCalculated =
          false ∧
        ¬PhysicalBlattJacksonShapeFamilyAndBoundStateAt
          physicalBlattJacksonTensorForceComputedControl := by
  norm_num [PhysicalBlattJacksonShapeFamilyAndBoundStateAt,
    physicalBlattJacksonTensorForceComputedControl,
    physicalBlattJackson1949StationaryEffectiveRangeReadout,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem blatt_jackson_neutral_paper_does_not_analyze_proton_coulomb_channel :
    ¬PhysicalBlattJacksonShapeFamilyAndBoundStateAt
      physicalBlattJacksonProtonCoulombChannelClaimedControl := by
  norm_num [PhysicalBlattJacksonShapeFamilyAndBoundStateAt,
    physicalBlattJacksonProtonCoulombChannelClaimedControl,
    physicalBlattJackson1949StationaryEffectiveRangeReadout,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem blatt_jackson_interpolation_accuracy_is_scoped_to_reported_domain :
    physicalBlattJackson1949StationaryEffectiveRangeReadout.interpolationRelativeErrorValue =
        (1 / 5000 : Real) ∧
      ¬PhysicalBlattJacksonShapeFamilyAndBoundStateAt
        physicalBlattJacksonInterpolationOutsideDomainControl := by
  norm_num [PhysicalBlattJacksonShapeFamilyAndBoundStateAt,
    physicalBlattJacksonInterpolationOutsideDomainControl,
    physicalBlattJackson1949StationaryEffectiveRangeReadout,
    physicalBethe1949RadialEffectiveRangeReadout]

theorem bethe_and_blatt_jackson_share_phase_law_but_not_derivation :
    PhysicalNeutralTwoParameterPhaseLawAt
        physicalBethe1949RadialEffectiveRangeReadout ∧
      PhysicalNeutralTwoParameterPhaseLawAt
          physicalBlattJackson1949StationaryEffectiveRangeReadout ∧
        physicalBethe1949RadialEffectiveRangeReadout.source ≠
            physicalBlattJackson1949StationaryEffectiveRangeReadout.source ∧
          physicalBethe1949RadialEffectiveRangeReadout.derivation ≠
              physicalBlattJackson1949StationaryEffectiveRangeReadout.derivation ∧
            physicalBethe1949RadialEffectiveRangeReadout.selectedWave ≠
              physicalBlattJackson1949StationaryEffectiveRangeReadout.selectedWave := by
  refine ⟨physical_bethe_exact_radial_comparison_is_nonvacuous.1.1,
    physical_blatt_jackson_stationary_quadratic_error_is_nonvacuous.1.1,
    ?_, ?_, ?_⟩
  all_goals
    simp [physicalBlattJackson1949StationaryEffectiveRangeReadout,
      physicalBethe1949RadialEffectiveRangeReadout]

theorem effective_range_source_overclaims_remain_epistemically_open :
    physicalEffectiveRangePossibility.TentativeAt
        physicalEffectiveRangeEstablishment .uniquePotentialShapeFromTwoParameters
          .bethe1949ExactRadialComparison ∧
      physicalEffectiveRangePossibility.TentativeAt
          physicalEffectiveRangeEstablishment .exactChargeIndependence
            .bethe1949ExactRadialComparison ∧
        physicalEffectiveRangePossibility.TentativeAt
            physicalEffectiveRangeEstablishment
            .discrepantDeuteronBindingMeasurementsResolved
              .bethe1949ExactRadialComparison ∧
          physicalEffectiveRangePossibility.TentativeAt
              physicalEffectiveRangeEstablishment .stationaryFunctionalUpperBound
                .blattJackson1949StationarySchwingerFunctional ∧
            physicalEffectiveRangePossibility.TentativeAt
                physicalEffectiveRangeEstablishment .stationaryFunctionalLowerBound
                  .blattJackson1949StationarySchwingerFunctional ∧
              physicalEffectiveRangePossibility.TentativeAt
                  physicalEffectiveRangeEstablishment
                  .singletRangeDeterminedFromTripletData
                    .blattJackson1949StationarySchwingerFunctional ∧
                physicalEffectiveRangePossibility.TentativeAt
                    physicalEffectiveRangeEstablishment .tensorForceEffectsComputed
                      .blattJackson1949StationarySchwingerFunctional := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalEffectiveRangePossibility, physicalEffectiveRangeEstablishment]

theorem effective_range_sources_distinguish_radial_identity_stationary_error_coulomb_shapes_and_scope :
    PhysicalBetheCoulombAndConditionalChargeScopeAt
        physicalBethe1949RadialEffectiveRangeReadout ∧
      PhysicalBlattJacksonShapeFamilyAndBoundStateAt
          physicalBlattJackson1949StationaryEffectiveRangeReadout ∧
        physicalBethe1949RadialEffectiveRangeReadout.omittedFourthOrderPhaseRemainderValue ≠
            0 ∧
          physicalBlattJackson1949StationaryEffectiveRangeReadout.firstTrialPhaseValue >
              physicalBlattJackson1949StationaryEffectiveRangeReadout.exactVariationalPhaseValue ∧
            physicalBlattJackson1949StationaryEffectiveRangeReadout.secondTrialPhaseValue <
                physicalBlattJackson1949StationaryEffectiveRangeReadout.exactVariationalPhaseValue ∧
              ¬physicalEffectiveRangeEstablishment.establishedAt
                  .tensorForceEffectsComputed
                    .blattJackson1949StationarySchwingerFunctional := by
  refine ⟨physical_bethe_conditional_coulomb_charge_comparison_is_nonvacuous.1,
    physical_blatt_jackson_shape_family_and_deuteron_pole_are_nonvacuous.1,
    ?_, ?_, ?_, ?_⟩
  · norm_num [physicalBethe1949RadialEffectiveRangeReadout]
  · norm_num [physicalBlattJackson1949StationaryEffectiveRangeReadout,
      physicalBethe1949RadialEffectiveRangeReadout]
  · norm_num [physicalBlattJackson1949StationaryEffectiveRangeReadout,
      physicalBethe1949RadialEffectiveRangeReadout]
  · simp [physicalEffectiveRangeEstablishment]

end

end Countermodels

end LowEnergyEffectiveRangeContext

end PhysicsLogic.Framework
