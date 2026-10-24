import PhysicsLogic.Framework.RenormalizedPrediction
import PhysicsLogic.Framework.LargeScatteringLengthResummation
import PhysicsLogic.Framework.PostCalibrationPrediction
import PhysicsLogic.Paradigm.EffectiveTheory
import PhysicsLogic.Paradigm.RenormalizationGroup
import PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting
import PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching
import PhysicsLogic.Papers.KaplanSavageWise1998.ContactChains
import PhysicsLogic.Papers.KaplanSavageWise1998.PionDiagrams
import PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJetCalculus
import PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJetFlow
import PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientArgument
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Kaplan, Savage, and Wise's 1998 NN Expansion

The formalization separates the pionless PDS construction, the large-
scattering-length power counting, the explicit-pion subleading calculation,
renormalization-scale cancellation, empirical fits, and the coupled-channel
extension. Mathematical loop calculations and fits enter as named,
proposition-valued hypotheses with their exact paper-level outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Paradigm

universe
  uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit

inductive CoupledAmplitudeComponent where
  | sToS
  | sToD
  | dToS
  | dToD
deriving DecidableEq, Repr

inductive CoupledObservable where
  | sWave
  | mixingAngle
  | dWave
deriving DecidableEq, Repr

/-- First allowed phase degree in the expansion around the resummed S-wave
background. Degree n corresponds to amplitude order p^(n-1), not a Taylor
expansion in momentum at fixed pion mass. Mixing and D-wave phases vanish at
degree zero; their leading prediction requires degree one. Coefficients may
still vanish. This is relative accuracy, not the amplitude's order label. -/
def CoupledObservable.leadingPhaseDegree : CoupledObservable -> Nat
  | .sWave => 0
  | .mixingAngle | .dWave => 1

/-- Typed name for KSW's pionless PDS resummation derivation. -/
inductive KSWLargeLengthResummationDerivation where
  | pdsLoopBubbleChainAndUnitarityRecovery
deriving DecidableEq, Repr

/-- Typed name for KSW's coupled-channel post-calibration prediction route. -/
inductive KSWPostCalibrationPredictionDerivation where
  | coupledSPhaseFitAndParameterFreeMixingPrediction
deriving DecidableEq, Repr

/-- Typed name for KSW's pion-inclusive running-plus-matching route. -/
inductive KSWRenormalizedPredictionDerivation where
  | pionInclusiveRunningCouplingsAndScaleIndependentFullAmplitude
deriving DecidableEq, Repr

/-- Typed name for the paper's actual pionless-to-pion-inclusive handoff. -/
inductive KSWResummedPredictionHandoffDerivation where
  | pionlessPdsBubbleAmplitudeFeedsPionInclusiveMixedExpansion
deriving DecidableEq, Repr

/-- The physical scattering problem selected by the shared RG route. -/
structure PionInclusiveScatteringSystem
    (Channel : Type uChannel) (Momentum : Type uMomentum) where
  channel : Channel
  momentum : Momentum

/--
The two-nucleon channel and PDS subtraction scale selected by the pionless
resummation route.  The count distinguishes the paper's NN problem from an
anonymous channel-scale pair while the scale remains explicit calculation
data rather than being hidden in a closure.
-/
structure PionlessPDSTwoNucleonSystem
    (Channel : Type uChannel) (Scale : Type uScale) where
  nucleonCount : Nat
  channel : Channel
  subtractionScale : Scale

/-- Real subtraction-scale families for the pionless equations (9)-(11).
The inverse scattering length is primitive, as in the contact-chain argument:
zero denotes the unitary limit, not zero scattering length. No derivative,
beta equation, or selected solution is stored as a proof field. -/
structure PionlessRGFlow where
  mass : Real
  inverseScatteringLength : Real
  effectiveRange : Real
  c0 : Real -> Real
  c2 : Real -> Real

namespace PionlessRGFlow

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology

def PhysicalAt (flow : PionlessRGFlow) : Prop :=
  0 < flow.mass

def NonpoleAt (flow : PionlessRGFlow) (mu : Real) : Prop :=
  -mu + flow.inverseScatteringLength ≠ 0

def c0Solution (flow : PionlessRGFlow) (mu : Real) : Real :=
  (4 * Real.pi / flow.mass) * (-mu + flow.inverseScatteringLength)⁻¹

def c2Solution (flow : PionlessRGFlow) (mu : Real) : Real :=
  (2 * Real.pi / flow.mass) * (-mu + flow.inverseScatteringLength)⁻¹ ^ 2 *
    flow.effectiveRange

def EquationElevenAt (flow : PionlessRGFlow) : Prop :=
  flow.PhysicalAt ∧ ∀ mu, flow.NonpoleAt mu ->
    flow.c0 mu = flow.c0Solution mu ∧ flow.c2 mu = flow.c2Solution mu

/-- Equation (11) implies nonconstant C0 on positive non-pole scales.
C2 varies there exactly when the effective range is nonzero. Values at the
excluded pole cannot witness running, and no coverage of an abstract sampled
scale type is assumed. -/
theorem equation_eleven_classifies_nonconstant_couplings
    (flow : PionlessRGFlow) (solution : flow.EquationElevenAt) :
    (∃ left right : Real, 0 < left ∧ 0 < right ∧
      flow.NonpoleAt left ∧ flow.NonpoleAt right ∧ flow.c0 left ≠ flow.c0 right) ∧
    ((∃ left right : Real, 0 < left ∧ 0 < right ∧
      flow.NonpoleAt left ∧ flow.NonpoleAt right ∧ flow.c2 left ≠ flow.c2 right) ↔
      flow.effectiveRange ≠ 0) := by
  let left := |flow.inverseScatteringLength| + 1
  let right := |flow.inverseScatteringLength| + 2
  have leftPositive : 0 < left := by dsimp [left]; positivity
  have rightPositive : 0 < right := by dsimp [right]; positivity
  have leftNegative : -left + flow.inverseScatteringLength < 0 := by
    dsimp [left]
    linarith [le_abs_self flow.inverseScatteringLength]
  have rightNegative : -right + flow.inverseScatteringLength < 0 := by
    dsimp [right]
    linarith [le_abs_self flow.inverseScatteringLength]
  have leftNonpole : flow.NonpoleAt left := ne_of_lt leftNegative
  have rightNonpole : flow.NonpoleAt right := ne_of_lt rightNegative
  have distinct : -left + flow.inverseScatteringLength ≠ -right + flow.inverseScatteringLength := by
    dsimp [left, right]
    linarith
  have c0Normalization : 4 * Real.pi / flow.mass ≠ 0 :=
    ne_of_gt (div_pos (by positivity) solution.1)
  have c2Normalization : 2 * Real.pi / flow.mass ≠ 0 :=
    ne_of_gt (div_pos (by positivity) solution.1)
  constructor
  · refine ⟨left, right, leftPositive, rightPositive, leftNonpole, rightNonpole, ?_⟩
    intro equal
    rw [(solution.2 left leftNonpole).1, (solution.2 right rightNonpole).1] at equal
    exact distinct (inv_injective (mul_left_cancel₀ c0Normalization equal))
  · constructor
    · rintro ⟨mu, nu, _, _, muNonpole, nuNonpole, different⟩ zeroRange
      apply different
      rw [(solution.2 mu muNonpole).2, (solution.2 nu nuNonpole).2]
      simp [c2Solution, zeroRange]
    · intro nonzeroRange
      refine ⟨left, right, leftPositive, rightPositive, leftNonpole, rightNonpole, ?_⟩
      intro equal
      rw [(solution.2 left leftNonpole).2, (solution.2 right rightNonpole).2] at equal
      have squares := mul_left_cancel₀ c2Normalization (mul_right_cancel₀ nonzeroRange equal)
      rw [inv_pow, inv_pow] at squares
      have denominatorSquares := inv_injective squares
      have separation : -left + flow.inverseScatteringLength =
          (-right + flow.inverseScatteringLength) + 1 := by dsimp [left, right]; ring
      nlinarith

/-- Equation (11) is exactly the first two finite matching equations, with
g_n = M C_(2n)/(4 pi) and k_1 = r0/2. The higher matching hierarchy therefore
extends these same coefficients rather than an unrelated scaling model. -/
theorem equation_eleven_iff_first_two_matching_equations (flow : PionlessRGFlow) :
    flow.EquationElevenAt ↔
      flow.PhysicalAt ∧ ∀ mu, flow.NonpoleAt mu ->
        (-mu + flow.inverseScatteringLength) * (flow.mass / (4 * Real.pi) * flow.c0 mu) = 1 ∧
        (-mu + flow.inverseScatteringLength) * (flow.mass / (4 * Real.pi) * flow.c2 mu) =
          (flow.effectiveRange / 2) * (flow.mass / (4 * Real.pi) * flow.c0 mu) := by
  constructor
  · rintro ⟨physical, values⟩
    refine ⟨physical, ?_⟩
    intro mu nonpole
    have massNonzero := ne_of_gt physical
    have denominatorNonzero : -mu + flow.inverseScatteringLength ≠ 0 := nonpole
    rw [(values mu nonpole).1, (values mu nonpole).2]
    constructor <;> dsimp [c0Solution, c2Solution] <;>
      field_simp [massNonzero, denominatorNonzero, Real.pi_ne_zero] <;> ring
  · rintro ⟨physical, matching⟩
    refine ⟨physical, ?_⟩
    intro mu nonpole
    have values := (ContactMatching.first_two_matching_equations_iff_values
      (-mu + flow.inverseScatteringLength) (flow.effectiveRange / 2)
      (flow.mass / (4 * Real.pi) * flow.c0 mu)
      (flow.mass / (4 * Real.pi) * flow.c2 mu) nonpole).mp (matching mu nonpole)
    have massNonzero := ne_of_gt physical
    have normalizationNonzero : flow.mass / (4 * Real.pi) ≠ 0 :=
      div_ne_zero massNonzero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    constructor
    · apply mul_left_cancel₀ normalizationNonzero
      rw [values.1]
      dsimp [c0Solution]
      field_simp
    · apply mul_left_cancel₀ normalizationNonzero
      rw [values.2]
      dsimp [c2Solution]
      field_simp
      ring

/-- Source labels 8, 9 and 11: a single observable family, independent of mu,
fixes both running contacts through its actual low-momentum coefficients.
Contact coefficients are limits of the same function in the inverse-amplitude
identity, not assigned orders or a separately supplied solution. -/
theorem observable_family_derives_equation_eleven
    (flow : PionlessRGFlow) (phase : Real -> Real) (contact : Real -> Real -> Real)
    (physical : flow.PhysicalAt)
    (observable : PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients
      phase (-flow.inverseScatteringLength) (flow.effectiveRange / 2))
    (couplings : ∀ mu, flow.NonpoleAt mu ->
      PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients (contact mu)
        (flow.mass / (4 * Real.pi) * flow.c0 mu)
        (flow.mass / (4 * Real.pi) * flow.c2 mu))
    (inverseAmplitude : ∀ mu, flow.NonpoleAt mu ->
      ∀ᶠ p in PhysicsLogic.Framework.EffectiveRangeExpansion.approach,
        (phase p + mu) * contact mu p = -1) :
    flow.EquationElevenAt := by
  apply flow.equation_eleven_iff_first_two_matching_equations.mpr
  refine ⟨physical, ?_⟩
  intro mu nonpole
  simpa only [sub_eq_add_neg, add_comm] using
    ContactMatching.observable_coefficients_determine_contact_matching
      phase (contact mu) mu flow.inverseScatteringLength (flow.effectiveRange / 2)
      (flow.mass / (4 * Real.pi) * flow.c0 mu)
      (flow.mass / (4 * Real.pi) * flow.c2 mu)
      observable (couplings mu nonpole) (inverseAmplitude mu nonpole)

/-- The actual ordinary derivatives underlying the scale-weighted equations.
For nonzero inverse scattering length the non-pole solution also fixes the
derivative at mu = 0, where multiplying a putative equation by mu would lose
that information. At zero inverse length, mu = 0 is excluded instead. -/
def ExactBetaDerivativesAt (flow : PionlessRGFlow) (mu : Real) : Prop :=
  HasDerivAt flow.c0 (flow.mass / (4 * Real.pi) * flow.c0 mu ^ 2) mu ∧
    HasDerivAt flow.c2 (flow.mass / (2 * Real.pi) * flow.c0 mu * flow.c2 mu) mu

def beta0 (flow : PionlessRGFlow) (mu : Real) : Real :=
  flow.mass / (4 * Real.pi) * flow.c0 mu ^ 2 * mu

def beta2 (flow : PionlessRGFlow) (mu : Real) : Real :=
  flow.mass / (2 * Real.pi) * flow.c0 mu * flow.c2 mu * mu

theorem equation_eleven_derives_actual_beta_derivatives
    (flow : PionlessRGFlow) (solution : flow.EquationElevenAt)
    (mu : Real) (nonpole : flow.NonpoleAt mu) :
    flow.ExactBetaDerivativesAt mu := by
  have denominator := ((hasDerivAt_id mu).neg).add_const flow.inverseScatteringLength
  have inverse := denominator.inv nonpole
  have c0Derivative := inverse.const_mul (4 * Real.pi / flow.mass)
  have c2Derivative := ((inverse.pow 2).const_mul (2 * Real.pi / flow.mass)).mul_const
    flow.effectiveRange
  have nearby : ∀ᶠ scale in 𝓝 mu, flow.NonpoleAt scale :=
    denominator.continuousAt.eventually (eventually_ne_nhds nonpole)
  have c0Nearby : flow.c0 =ᶠ[𝓝 mu] flow.c0Solution :=
    nearby.mono fun scale h => (solution.2 scale h).1
  have c2Nearby : flow.c2 =ᶠ[𝓝 mu] flow.c2Solution :=
    nearby.mono fun scale h => (solution.2 scale h).2
  have massNonzero := ne_of_gt solution.1
  constructor
  · have actual := c0Derivative.congr_of_eventuallyEq c0Nearby
    convert actual using 1
    rw [(solution.2 mu nonpole).1]
    dsimp [c0Solution]
    field_simp
  · have actual := c2Derivative.congr_of_eventuallyEq c2Nearby
    convert actual using 1
    rw [(solution.2 mu nonpole).1, (solution.2 mu nonpole).2]
    dsimp [c0Solution, c2Solution]
    field_simp
    ring

/-- The running values derived by the observable route determine the actual
two terms supplied by the interaction route. All scales use the same mass,
couplings and range; no assigned counting order is needed for this bound. -/
theorem running_values_control_resummed_terms
    (flow : PionlessRGFlow) (values : flow.EquationElevenAt)
    (p cutoff bound : Real) (positive : 0 < p) (cutoffPositive : 0 < cutoff)
    (naturalRange : |cutoff * (flow.effectiveRange / 2)| <= bound) :
    ∀ mu (leading correction : Complex), flow.NonpoleAt mu ->
      let g0 := flow.mass / (4 * Real.pi) * flow.c0 mu
      let g2 := flow.mass / (4 * Real.pi) * flow.c2 mu
      (leading + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) *
          leading = -(g0 : Complex) ∧
        correction + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) *
          correction = -((g2 * p ^ 2 : Real) : Complex) *
            (1 + ((mu : Complex) + Complex.I * (p : Complex)) * leading)) ->
      leading = (-(flow.inverseScatteringLength : Complex) - Complex.I * (p : Complex))⁻¹ ∧
        correction = -((flow.effectiveRange / 2 * p ^ 2 : Real) : Complex) * leading ^ 2 ∧
        ‖correction‖ <= (bound * p / cutoff) * ‖leading‖ := by
  have coefficients := flow.equation_eleven_iff_first_two_matching_equations.mp values
  intro mu leading correction nonpole g0 g2 localEquations
  have firstTwo : (flow.inverseScatteringLength - mu) * g0 = 1 ∧
      (flow.inverseScatteringLength - mu) * g2 = (flow.effectiveRange / 2) * g0 := by
    simpa only [g0, g2, sub_eq_add_neg, add_comm] using coefficients.2 mu nonpole
  have source := (ContactChains.local_interaction_equations_iff_source_amplitudes
    g0 (g2 * p ^ 2) mu p leading correction).mp localEquations
  have terms := PhysicsLogic.Framework.ElasticSWave.matched_contacts_recover_the_two_effective_range_terms
    g0 g2 flow.inverseScatteringLength (flow.effectiveRange / 2) mu p firstTwo.1 firstTwo.2
  refine ⟨?_, ?_, ?_⟩
  · simpa [PhysicsLogic.Framework.ElasticSWave.reducedAmplitude,
      PhysicsLogic.Framework.ElasticSWave.denominator] using source.2.1.trans terms.1
  · rw [source.2.1, source.2.2, terms.1, terms.2]
    rfl
  · rw [source.2.1, source.2.2]
    exact PhysicsLogic.Framework.ElasticSWave.matched_contacts_bound_the_relative_range_insertion
      g0 g2 flow.inverseScatteringLength (flow.effectiveRange / 2) mu p cutoff bound
      positive cutoffPositive firstTwo.1 firstTwo.2 naturalRange

/-- Complete quantitative resummation argument after observable matching has
fixed the running contacts (source labels 11 and 14). The mass, inverse length,
range and two running functions are the only model data. The two local
interaction equations refer to these same contacts and actual amplitudes.

The scale window derives the nonpole domain and two-sided leading-contact
bounds. The range-size input bounds the first derivative correction. Exact
finite-loop errors show why raw loop truncation and derivative truncation are
different questions. The subtraction scale is not specialized to momentum.
These conclusions do not control omitted physical terms, validate assigned
orders, or establish nuclear applicability. No source-map interpretation or
other sector of the paper is an input. -/
theorem matched_running_values_control_resummation_and_first_correction
    (flow : PionlessRGFlow) (values : flow.EquationElevenAt)
    (mu p cutoff bound rho : Real) (leading correction : Complex)
    (positive : 0 < p) (positiveScale : 0 < mu)
    (cutoffPositive : 0 < cutoff) (ratioBelowOne : rho < 1)
    (window : |flow.inverseScatteringLength| <= rho * mu)
    (naturalRange : |cutoff * (flow.effectiveRange / 2)| <= bound)
    (localEquations :
      let g0 := flow.mass / (4 * Real.pi) * flow.c0 mu
      let g2 := flow.mass / (4 * Real.pi) * flow.c2 mu
      leading + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) *
        leading = -(g0 : Complex) ∧
      correction + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) *
        correction = -((g2 * p ^ 2 : Real) : Complex) *
          (1 + ((mu : Complex) + Complex.I * (p : Complex)) * leading)) :
    let g0 := flow.mass / (4 * Real.pi) * flow.c0 mu
    flow.NonpoleAt mu ∧
      (1 / (1 + rho) <= |mu * g0| ∧ |mu * g0| <= 1 / (1 - rho)) ∧
      leading = (-(flow.inverseScatteringLength : Complex) - Complex.I * (p : Complex))⁻¹ ∧
      correction = -((flow.effectiveRange / 2 * p ^ 2 : Real) : Complex) * leading ^ 2 ∧
      ‖correction‖ <= (bound * p / cutoff) * ‖leading‖ ∧
      (bound * p < cutoff -> ‖correction‖ < ‖leading‖) ∧
      (forall n : Nat,
        let loopSum := (Finset.range (n + 1)).sum (fun j =>
          -(g0 : Complex) * (-(g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex))) ^ j)
        ‖loopSum - leading‖ =
          (|g0| * ‖(mu : Complex) + Complex.I * (p : Complex)‖) ^ (n + 1) * ‖leading‖ ∧
        (1 <= |g0| * ‖(mu : Complex) + Complex.I * (p : Complex)‖ ->
          ‖leading‖ <= ‖loopSum - leading‖)) := by
  let g0 := flow.mass / (4 * Real.pi) * flow.c0 mu
  have nonpole : flow.NonpoleAt mu := by
    change -mu + flow.inverseScatteringLength ≠ 0
    have upper := (abs_le.mp window).2
    apply ne_of_lt
    nlinarith
  have matching := (flow.equation_eleven_iff_first_two_matching_equations.mp values).2 mu nonpole
  have first : (flow.inverseScatteringLength - mu) * g0 = 1 := by
    simpa only [sub_eq_add_neg, add_comm] using matching.1
  have bounds := ContactChains.leading_matching_bounds_normalized_contact
    g0 mu flow.inverseScatteringLength rho positiveScale window ratioBelowOne first
  have terms := flow.running_values_control_resummed_terms values p cutoff bound
    positive cutoffPositive naturalRange mu leading correction nonpole localEquations
  have source := (ContactChains.local_interaction_equations_iff_source_amplitudes
    g0 (flow.mass / (4 * Real.pi) * flow.c2 mu * p ^ 2) mu p leading correction).mp localEquations
  have nonzero : leading ≠ 0 := by
    rw [terms.1]
    apply inv_ne_zero
    simpa [PhysicsLogic.Framework.ElasticSWave.denominator] using
      PhysicsLogic.Framework.ElasticSWave.denominator_ne_zero_of_positive_momentum
        (-flow.inverseScatteringLength) p positive
  refine ⟨nonpole, bounds, terms.1, terms.2.1, terms.2.2, ?_, ?_⟩
  · intro small
    exact terms.2.2.trans_lt (by
      simpa using mul_lt_mul_of_pos_right ((div_lt_one cutoffPositive).2 small) (norm_pos_iff.mpr nonzero))
  · intro n
    have error := ContactChains.finite_leading_sum_has_exact_error_at_scale
      g0 mu p leading positive source.2.1 n
    refine ⟨error, ?_⟩
    intro ratio
    rw [error]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ ratio : 1 <= (|g0| * ‖(mu : Complex) + Complex.I * (p : Complex)‖) ^ (n + 1))
      (norm_nonneg leading)

/-- Original author TeX labels 8, 9, 11 and 14: one scale-independent
observable germ fixes the same running contacts used in the interaction
calculation. Its normalized contact germ is explicitly -1/(K+mu), not a
second freely chosen function with a separate inverse-amplitude premise.
The conclusion combines running, actual beta derivatives, the
resummed amplitudes, first-order unitarity and raw-loop error. Its entire
statement uses the five flow fields and explicit mathematical expressions;
no assigned order, validity flag or independently supplied running solution
occurs. The prediction momentum is not the threshold variable.

The two local equations remain imported PDS calculations. Naturalness is a
separate input. The scale-window bounds do not assert a fixed-a infrared
limit, and neither the optical defect nor the small first insertion bounds
the omitted physical terms. This is the complete first-order value argument,
not the higher-contact counting, explicit-pion or empirical-fit routes. -/
theorem observable_matching_controls_the_complete_first_order_argument
    (flow : PionlessRGFlow) (phase : Real -> Real)
    (p cutoff bound : Real)
    (physical : 0 < flow.mass)
    (observable : Tendsto (fun q => (phase q - (-flow.inverseScatteringLength)) / q ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (flow.effectiveRange / 2)))
    (couplings : forall mu, -mu + flow.inverseScatteringLength ≠ 0 ->
      Tendsto (fun q => (-1 / (phase q + mu) - flow.mass / (4 * Real.pi) * flow.c0 mu) / q ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (flow.mass / (4 * Real.pi) * flow.c2 mu)))
    (positive : 0 < p) (cutoffPositive : 0 < cutoff)
    (naturalRange : |cutoff * (flow.effectiveRange / 2)| <= bound) :
    (forall mu, -mu + flow.inverseScatteringLength ≠ 0 ->
      flow.c0 mu = (4 * Real.pi / flow.mass) * (-mu + flow.inverseScatteringLength)⁻¹ ∧
      flow.c2 mu = (2 * Real.pi / flow.mass) * (-mu + flow.inverseScatteringLength)⁻¹ ^ 2 *
        flow.effectiveRange ∧
      HasDerivAt flow.c0 (flow.mass / (4 * Real.pi) * flow.c0 mu ^ 2) mu ∧
      HasDerivAt flow.c2 (flow.mass / (2 * Real.pi) * flow.c0 mu * flow.c2 mu) mu) ∧
    (forall mu (leading correction : Complex), -mu + flow.inverseScatteringLength ≠ 0 ->
      let g0 := flow.mass / (4 * Real.pi) * flow.c0 mu
      let g2 := flow.mass / (4 * Real.pi) * flow.c2 mu
      (leading + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) *
          leading = -(g0 : Complex) ∧
        correction + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) *
          correction = -((g2 * p ^ 2 : Real) : Complex) *
            (1 + ((mu : Complex) + Complex.I * (p : Complex)) * leading)) ->
      leading = (-(flow.inverseScatteringLength : Complex) - Complex.I * (p : Complex))⁻¹ ∧
      correction = -((flow.effectiveRange / 2 * p ^ 2 : Real) : Complex) * leading ^ 2 ∧
      ‖correction‖ <= (bound * p / cutoff) * ‖leading‖ ∧
      (bound * p < cutoff -> ‖correction‖ < ‖leading‖) ∧
      Complex.normSq (1 + 2 * Complex.I * (p : Complex) * leading) = 1 ∧
      correction.im = 2 * p * (star leading * correction).re ∧
      (forall t : Real,
        (leading + (t : Complex) * correction).im -
            p * Complex.normSq (leading + (t : Complex) * correction) =
          -p * t ^ 2 * Complex.normSq correction) ∧
      (forall n : Nat,
        let loopSum := (Finset.range (n + 1)).sum (fun j =>
          -(g0 : Complex) * (-(g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex))) ^ j)
        ‖loopSum - leading‖ =
          (|g0| * ‖(mu : Complex) + Complex.I * (p : Complex)‖) ^ (n + 1) * ‖leading‖ ∧
        (1 <= |g0| * ‖(mu : Complex) + Complex.I * (p : Complex)‖ ->
          ‖leading‖ <= ‖loopSum - leading‖)) ∧
      (forall rho : Real, 0 < mu -> rho < 1 ->
        |flow.inverseScatteringLength| <= rho * mu ->
        1 / (1 + rho) <= |mu * g0| ∧ |mu * g0| <= 1 / (1 - rho))) := by
  let contact : Real -> Real -> Real := fun mu q => -1 / (phase q + mu)
  have inverseAmplitude : forall mu, -mu + flow.inverseScatteringLength ≠ 0 ->
      ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0), (phase q + mu) * contact mu q = -1 := by
    intro mu nonpole
    have coefficients : PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients
        phase (-flow.inverseScatteringLength) (flow.effectiveRange / 2) := observable
    have limitNonzero : -flow.inverseScatteringLength + mu ≠ 0 := by
      intro zero
      apply nonpole
      linarith
    have nonzero := (coefficients.constant_limit.add_const mu).eventually_ne limitNonzero
    filter_upwards [nonzero] with q hn
    dsimp [contact]
    field_simp
  have values := flow.observable_family_derives_equation_eleven phase contact
    physical observable couplings inverseAmplitude
  refine ⟨?_, ?_⟩
  · intro mu nonpole
    have derivatives := flow.equation_eleven_derives_actual_beta_derivatives values mu nonpole
    exact ⟨(values.2 mu nonpole).1, (values.2 mu nonpole).2,
      derivatives.1, derivatives.2⟩
  · intro mu leading correction nonpole g0 g2 localEquations
    have terms := flow.running_values_control_resummed_terms values p cutoff bound
      positive cutoffPositive naturalRange mu leading correction nonpole localEquations
    have source := (ContactChains.local_interaction_equations_iff_source_amplitudes
      g0 (g2 * p ^ 2) mu p leading correction).mp localEquations
    have unitary : PhysicsLogic.Framework.ElasticSWave.ElasticUnitaryAt p leading := by
      rw [source.2.1]
      exact PhysicsLogic.Framework.ElasticSWave.real_contact_amplitude_is_elastic_unitary
        g0 mu p (PhysicsLogic.Framework.ElasticSWave.contact_denominator_ne_zero_of_positive_momentum
          g0 mu p positive)
    have optical := (PhysicsLogic.Framework.ElasticSWave.elastic_unitarity_iff_optical_theorem
      p leading positive).mp unitary
    have linearized : PhysicsLogic.Framework.ElasticSWave.LinearizedOpticalTheoremAt
        p leading correction := by
      rw [source.2.1, source.2.2]
      exact PhysicsLogic.Framework.ElasticSWave.real_contact_insertion_satisfies_linearized_unitarity
        g0 (g2 * p ^ 2) mu p positive
        (PhysicsLogic.Framework.ElasticSWave.contact_denominator_ne_zero_of_positive_momentum
          g0 mu p positive)
    have nonzero : leading ≠ 0 := by
      rw [terms.1]
      apply inv_ne_zero
      simpa [PhysicsLogic.Framework.ElasticSWave.denominator] using
        PhysicsLogic.Framework.ElasticSWave.denominator_ne_zero_of_positive_momentum
          (-flow.inverseScatteringLength) p positive
    refine ⟨terms.1, terms.2.1, terms.2.2, ?_, unitary, linearized, ?_, ?_, ?_⟩
    · intro small
      exact terms.2.2.trans_lt (by
        simpa using mul_lt_mul_of_pos_right ((div_lt_one cutoffPositive).2 small)
          (norm_pos_iff.mpr nonzero))
    · intro t
      exact PhysicsLogic.Framework.ElasticSWave.first_order_truncation_has_quadratic_optical_defect
        p t leading correction optical linearized
    · intro n
      have error := ContactChains.finite_leading_sum_has_exact_error_at_scale
        g0 mu p leading positive source.2.1 n
      refine ⟨error, ?_⟩
      intro ratio
      rw [error]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (one_le_pow₀ ratio : 1 <= (|g0| * ‖(mu : Complex) + Complex.I * (p : Complex)‖) ^ (n + 1))
        (norm_nonneg leading)
    · intro rho positiveScale ratioBelowOne window
      exact (flow.matched_running_values_control_resummation_and_first_correction
        values mu p cutoff bound rho leading correction positive positiveScale cutoffPositive
        ratioBelowOne window naturalRange localEquations).2.1

private theorem controlled_window_has_nonpole_and_large_loop_ratio
    (alpha mu p cutoff bound rho c epsilon g0 : Real)
    (boundNonnegative : 0 <= bound) (ratioPositive : 0 < rho)
    (comparability : 1 <= c) (loopWindow : rho ^ 2 + 2 * c * rho <= 1)
    (precisionPositive : 0 < epsilon)
    (lower : |alpha| / rho < p) (upper : p < epsilon * cutoff / (bound + 1))
    (lowerScale : p <= c * mu) (upperScale : mu <= c * p)
    (matching : (alpha - mu) * g0 = 1) :
    0 < p ∧ bound * p / cutoff < epsilon ∧ alpha - mu ≠ 0 ∧
      1 <= |g0| * ‖(mu : Complex) + Complex.I * (p : Complex)‖ := by
  have positive : 0 < p := lt_of_le_of_lt (by positivity) lower
  have cPositive : 0 < c := lt_of_lt_of_le (by norm_num) comparability
  have muPositive : 0 < mu := by nlinarith
  have alphaBound : |alpha| < rho * p := by
    simpa only [mul_comm] using (div_lt_iff₀ ratioPositive).mp lower
  have rhoSmall : c * rho < 1 := by nlinarith [sq_nonneg rho]
  have nonpole : alpha - mu ≠ 0 := by
    apply ne_of_lt
    have scaled := mul_le_mul_of_nonneg_left lowerScale ratioPositive.le
    have margin := mul_lt_mul_of_pos_right rhoSmall muPositive
    nlinarith [le_abs_self alpha]
  have cutoffPositive : 0 < cutoff := by
    have scaled := (lt_div_iff₀ (by positivity : 0 < bound + 1)).mp upper
    nlinarith
  have precision : bound * p / cutoff < epsilon := by
    apply (div_lt_iff₀ cutoffPositive).mpr
    have scaled := (lt_div_iff₀ (by positivity : 0 < bound + 1)).mp upper
    nlinarith
  have squareBound : alpha ^ 2 <= (rho * p) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg alpha) alphaBound.le 2
  have crossBound : -alpha * mu <= rho * p * (c * p) := calc
    -alpha * mu <= |alpha| * mu :=
      mul_le_mul_of_nonneg_right (neg_le_abs alpha) muPositive.le
    _ <= (rho * p) * mu := mul_le_mul_of_nonneg_right alphaBound.le muPositive.le
    _ <= _ := mul_le_mul_of_nonneg_left upperScale (by positivity)
  have loopBound := mul_le_mul_of_nonneg_right loopWindow (sq_nonneg p)
  have normSquared : ‖(mu : Complex) + Complex.I * (p : Complex)‖ ^ 2 = mu ^ 2 + p ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, pow_two]
  have denominatorBound : |alpha - mu| <= ‖(mu : Complex) + Complex.I * (p : Complex)‖ := by
    nlinarith [sq_abs (alpha - mu), abs_nonneg (alpha - mu),
      norm_nonneg ((mu : Complex) + Complex.I * (p : Complex))]
  have matched := congrArg abs matching
  rw [abs_mul, abs_one] at matched
  refine ⟨positive, precision, nonpole, ?_⟩
  calc
    1 = |g0| * |alpha - mu| := by nlinarith
    _ <= _ := mul_le_mul_of_nonneg_left denominatorBound (abs_nonneg g0)

/-- A nonempty, jointly controlled first-order PDS window, not just separate
conditional loop and range estimates. The dimensionless c, rho and epsilon
are fixed before p and mu. The scale separation makes the open interval
|alpha|/rho < p < epsilon*Lambda/(B+1) inhabited. Throughout it, every
comparable scale gives a raw leading-loop error at least as large as the
leading term, while the dressed first correction is smaller than epsilon
times that term. The two local equations have a unique numerical solution;
their identification with the physical PDS calculation remains external.

These are sufficient estimates derived here from author TeX labels 8, 9, 11
and 14, not source error bars. The result retains running, beta derivatives,
leading and linearized unitarity, the exact optical defect and every finite
loop error. It assumes no assigned contact orders, controls no unsupplied
higher contact or physical remainder, and does not establish nuclear
applicability. Infinite scattering length alpha=0 is allowed. For fixed
nonzero alpha the interval does not reach p=0. -/
theorem observable_matching_realizes_a_controlled_resummation_window
    (flow : PionlessRGFlow) (phase : Real -> Real)
    (cutoff bound rho c epsilon : Real)
    (physical : 0 < flow.mass)
    (observable : Tendsto (fun q => (phase q - (-flow.inverseScatteringLength)) / q ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (flow.effectiveRange / 2)))
    (couplings : forall mu, -mu + flow.inverseScatteringLength ≠ 0 ->
      Tendsto (fun q => (-1 / (phase q + mu) - flow.mass / (4 * Real.pi) * flow.c0 mu) / q ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (flow.mass / (4 * Real.pi) * flow.c2 mu)))
    (cutoffPositive : 0 < cutoff)
    (naturalRange : |cutoff * (flow.effectiveRange / 2)| <= bound)
    (ratioPositive : 0 < rho) (comparability : 1 <= c)
    (loopWindow : rho ^ 2 + 2 * c * rho <= 1)
    (precisionPositive : 0 < epsilon) (precisionBelowOne : epsilon < 1)
    (scaleSeparation : |flow.inverseScatteringLength| * (bound + 1) < rho * epsilon * cutoff) :
    (forall mu, -mu + flow.inverseScatteringLength ≠ 0 ->
      flow.c0 mu = (4 * Real.pi / flow.mass) * (-mu + flow.inverseScatteringLength)⁻¹ ∧
      flow.c2 mu = (2 * Real.pi / flow.mass) * (-mu + flow.inverseScatteringLength)⁻¹ ^ 2 *
        flow.effectiveRange ∧
      HasDerivAt flow.c0 (flow.mass / (4 * Real.pi) * flow.c0 mu ^ 2) mu ∧
      HasDerivAt flow.c2 (flow.mass / (2 * Real.pi) * flow.c0 mu * flow.c2 mu) mu) ∧
    (exists p mu : Real, |flow.inverseScatteringLength| / rho < p ∧
      p < epsilon * cutoff / (bound + 1) ∧ p <= c * mu ∧ mu <= c * p) ∧
    (forall p mu : Real, |flow.inverseScatteringLength| / rho < p ->
      p < epsilon * cutoff / (bound + 1) -> p <= c * mu -> mu <= c * p ->
      -mu + flow.inverseScatteringLength ≠ 0 ∧
      let g0 := flow.mass / (4 * Real.pi) * flow.c0 mu
      let g2 := flow.mass / (4 * Real.pi) * flow.c2 mu
      (∃! pair : Complex × Complex,
        pair.1 + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) * pair.1 =
            -(g0 : Complex) ∧
        pair.2 + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) * pair.2 =
          -((g2 * p ^ 2 : Real) : Complex) *
            (1 + ((mu : Complex) + Complex.I * (p : Complex)) * pair.1)) ∧
      (forall leading correction : Complex,
        (leading + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) * leading =
            -(g0 : Complex) ∧
          correction + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) * correction =
            -((g2 * p ^ 2 : Real) : Complex) *
              (1 + ((mu : Complex) + Complex.I * (p : Complex)) * leading)) ->
        leading = (-(flow.inverseScatteringLength : Complex) - Complex.I * (p : Complex))⁻¹ ∧
        correction = -((flow.effectiveRange / 2 * p ^ 2 : Real) : Complex) * leading ^ 2 ∧
        ‖correction‖ <= (bound * p / cutoff) * ‖leading‖ ∧
        ‖correction‖ < epsilon * ‖leading‖ ∧
        ‖correction‖ < ‖leading‖ ∧
        Complex.normSq (1 + 2 * Complex.I * (p : Complex) * leading) = 1 ∧
        correction.im = 2 * p * (star leading * correction).re ∧
        (forall t : Real,
          (leading + (t : Complex) * correction).im -
              p * Complex.normSq (leading + (t : Complex) * correction) =
            -p * t ^ 2 * Complex.normSq correction) ∧
        (forall n : Nat,
          let loopSum := (Finset.range (n + 1)).sum (fun j =>
            -(g0 : Complex) * (-(g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex))) ^ j)
          ‖loopSum - leading‖ =
            (|g0| * ‖(mu : Complex) + Complex.I * (p : Complex)‖) ^ (n + 1) * ‖leading‖ ∧
          ‖leading‖ <= ‖loopSum - leading‖))) := by
  have boundNonnegative : 0 <= bound := (abs_nonneg _).trans naturalRange
  have interval : |flow.inverseScatteringLength| / rho < epsilon * cutoff / (bound + 1) := by
    apply (div_lt_div_iff₀ ratioPositive (by positivity : 0 < bound + 1)).mpr
    nlinarith [scaleSeparation]
  have base := flow.observable_matching_controls_the_complete_first_order_argument
    phase cutoff cutoff bound physical observable couplings cutoffPositive cutoffPositive naturalRange
  refine ⟨base.1, ?_, ?_⟩
  · obtain ⟨p, lower, upper⟩ := exists_between interval
    have positive : 0 < p := lt_of_le_of_lt (by positivity) lower
    exact ⟨p, p, lower, upper, by nlinarith, by nlinarith⟩
  · intro p mu lower upper lowerScale upperScale
    have positive : 0 < p := lt_of_le_of_lt (by positivity) lower
    have cPositive : 0 < c := lt_of_lt_of_le (by norm_num) comparability
    have muPositive : 0 < mu := by nlinarith
    have alphaBound := (div_lt_iff₀ ratioPositive).mp lower
    have rhoSmall : c * rho < 1 := by nlinarith [sq_nonneg rho]
    have nonpole : -mu + flow.inverseScatteringLength ≠ 0 := by
      apply ne_of_lt
      have scaled := mul_le_mul_of_nonneg_left lowerScale ratioPositive.le
      have margin := mul_lt_mul_of_pos_right rhoSmall muPositive
      nlinarith [le_abs_self flow.inverseScatteringLength]
    have complete := flow.observable_matching_controls_the_complete_first_order_argument
      phase p cutoff bound physical observable couplings positive cutoffPositive naturalRange
    let g0 := flow.mass / (4 * Real.pi) * flow.c0 mu
    let g2 := flow.mass / (4 * Real.pi) * flow.c2 mu
    have matching : (flow.inverseScatteringLength - mu) * g0 = 1 := by
      dsimp [g0]
      rw [(complete.1 mu nonpole).1]
      field_simp [ne_of_gt physical, Real.pi_ne_zero, nonpole]
      ring
    have window := controlled_window_has_nonpole_and_large_loop_ratio
      flow.inverseScatteringLength mu p cutoff bound rho c epsilon g0
      boundNonnegative ratioPositive comparability loopWindow precisionPositive
      lower upper lowerScale upperScale matching
    let first : Complex := -(g0 : Complex) /
      (1 + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex)))
    let second : Complex := -((g2 * p ^ 2 : Real) : Complex) /
      (1 + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex))) ^ 2
    have equations := ContactChains.local_interaction_equations_iff_source_amplitudes
      g0 (g2 * p ^ 2) mu p first second
    have source : first + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) * first =
          -(g0 : Complex) ∧
        second + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) * second =
          -((g2 * p ^ 2 : Real) : Complex) *
            (1 + ((mu : Complex) + Complex.I * (p : Complex)) * first) := by
      apply equations.mpr
      exact ⟨PhysicsLogic.Framework.ElasticSWave.contact_denominator_ne_zero_of_positive_momentum
        g0 mu p positive, rfl, rfl⟩
    refine ⟨nonpole, ⟨⟨first, second⟩, source, ?_⟩, ?_⟩
    · intro pair localEquations
      have unique := (ContactChains.local_interaction_equations_iff_source_amplitudes
        g0 (g2 * p ^ 2) mu p pair.1 pair.2).mp localEquations
      exact Prod.ext unique.2.1 unique.2.2
    · intro leading correction localEquations
      have result := complete.2 mu leading correction nonpole localEquations
      have nonzero : leading ≠ 0 := by
        rw [result.1]
        apply inv_ne_zero
        simpa [PhysicsLogic.Framework.ElasticSWave.denominator] using
          PhysicsLogic.Framework.ElasticSWave.denominator_ne_zero_of_positive_momentum
            (-flow.inverseScatteringLength) p positive
      have precise := result.2.2.1.trans_lt
        (mul_lt_mul_of_pos_right window.2.1 (norm_pos_iff.mpr nonzero))
      refine ⟨result.1, result.2.1, result.2.2.1, precise, ?_, result.2.2.2.2.1,
        result.2.2.2.2.2.1, result.2.2.2.2.2.2.1, ?_⟩
      · exact precise.trans (by simpa using
          mul_lt_mul_of_pos_right precisionBelowOne (norm_pos_iff.mpr nonzero))
      · intro n
        have error := result.2.2.2.2.2.2.2.1 n
        exact ⟨error.1, error.2 window.2.2.2⟩

/-- The observable-to-prediction argument without the full paper adapter.
The five flow fields, one phase family and one contact family determine the
running values and derivatives. At any nonpole scale, the two explicit local
scattering equations then determine the reduced amplitudes. The same output
formulas at every scale imply their scale independence. No full-amplitude
invariance, independently supplied coefficient matches or assigned orders are
inputs. The prediction momentum is distinct from the threshold-limit variable.
Naturalness bounds this first correction, not the omitted physical remainder.
Source: author TeX labels 8, 9, 11 and 14 (printed two-term equation (13)). -/
theorem observable_family_controls_running_and_resummed_terms
    (flow : PionlessRGFlow) (phase : Real -> Real) (contact : Real -> Real -> Real)
    (p cutoff bound : Real)
    (physical : flow.PhysicalAt)
    (observable : PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients
      phase (-flow.inverseScatteringLength) (flow.effectiveRange / 2))
    (couplings : ∀ mu, flow.NonpoleAt mu ->
      PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients (contact mu)
        (flow.mass / (4 * Real.pi) * flow.c0 mu)
        (flow.mass / (4 * Real.pi) * flow.c2 mu))
    (inverseAmplitude : ∀ mu, flow.NonpoleAt mu ->
      ∀ᶠ q in PhysicsLogic.Framework.EffectiveRangeExpansion.approach,
        (phase q + mu) * contact mu q = -1)
    (positive : 0 < p) (cutoffPositive : 0 < cutoff)
    (naturalRange : |cutoff * (flow.effectiveRange / 2)| <= bound) :
    flow.EquationElevenAt ∧
      (∀ mu, flow.NonpoleAt mu -> flow.ExactBetaDerivativesAt mu) ∧
      ∀ mu (leading correction : Complex), flow.NonpoleAt mu ->
        let g0 := flow.mass / (4 * Real.pi) * flow.c0 mu
        let g2 := flow.mass / (4 * Real.pi) * flow.c2 mu
        (leading + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) *
            leading = -(g0 : Complex) ∧
          correction + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) *
            correction = -((g2 * p ^ 2 : Real) : Complex) *
              (1 + ((mu : Complex) + Complex.I * (p : Complex)) * leading)) ->
        leading = (-((flow.inverseScatteringLength : Real) : Complex) - Complex.I * (p : Complex))⁻¹ ∧
          correction = -((flow.effectiveRange / 2 * p ^ 2 : Real) : Complex) * leading ^ 2 ∧
          ‖correction‖ <= (bound * p / cutoff) * ‖leading‖ := by
  have canonical : forall mu, flow.NonpoleAt mu ->
      PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients
        (fun q => -1 / (phase q + mu))
        (flow.mass / (4 * Real.pi) * flow.c0 mu)
        (flow.mass / (4 * Real.pi) * flow.c2 mu) := by
    intro mu nonpole
    exact ((ContactMatching.inverse_amplitude_contact_coefficients_iff_germ phase mu _ _).mpr
      ⟨contact mu, couplings mu nonpole, inverseAmplitude mu nonpole⟩).1
  have complete := flow.observable_matching_controls_the_complete_first_order_argument
    phase p cutoff bound physical observable canonical
    positive cutoffPositive naturalRange
  refine ⟨⟨physical, fun mu nonpole =>
    ⟨(complete.1 mu nonpole).1, (complete.1 mu nonpole).2.1⟩⟩,
    fun mu nonpole => (complete.1 mu nonpole).2.2, ?_⟩
  intro mu leading correction nonpole g0 g2 localEquations
  have result := complete.2 mu leading correction nonpole localEquations
  exact ⟨result.1, result.2.1, result.2.2.1⟩

theorem actual_beta_derivatives_retain_the_printed_scale_weight
    (flow : PionlessRGFlow) (mu : Real)
    (derivatives : flow.ExactBetaDerivativesAt mu) :
    mu * deriv flow.c0 mu = flow.beta0 mu ∧
      mu * deriv flow.c2 mu = flow.beta2 mu := by
  rw [derivatives.1.deriv, derivatives.2.deriv]
  constructor <;> dsimp [beta0, beta2] <;> ring

theorem equation_eleven_retains_zero_scale_boundary_data
    (flow : PionlessRGFlow) (solution : flow.EquationElevenAt)
    (finiteLength : flow.inverseScatteringLength ≠ 0) :
    flow.c0 0 = 4 * Real.pi / flow.mass * flow.inverseScatteringLength⁻¹ ∧
      flow.c2 0 = 2 * Real.pi / flow.mass * flow.inverseScatteringLength⁻¹ ^ 2 *
        flow.effectiveRange := by
  have nonpole : flow.NonpoleAt 0 := by
    simpa [NonpoleAt] using finiteLength
  simpa [c0Solution, c2Solution] using solution.2 0 nonpole

/-- On a scale window with |1/a| <= rho * mu and rho < 1, the subtraction
scale stays away from the contact pole. Equation (11), rather than an
independently assigned exponent, bounds the dimensionless leading contact.
Setting mu = p gives two-sided p^(-1) counting on that window; this is not
the limit p -> 0 at fixed nonzero a. Nonnegative rho follows from the window;
the bound is the same normalized matching bound used for actual chains. -/
theorem scale_window_derives_leading_contact_bounds
    (flow : PionlessRGFlow) (solution : flow.EquationElevenAt)
    (mu rho : Real) (positive : 0 < mu)
    (ratioBelowOne : rho < 1)
    (window : |flow.inverseScatteringLength| <= rho * mu) :
    flow.NonpoleAt mu ∧
      1 / (1 + rho) <= -mu * (flow.mass / (4 * Real.pi)) * flow.c0 mu ∧
      -mu * (flow.mass / (4 * Real.pi)) * flow.c0 mu <= 1 / (1 - rho) := by
  have denominatorNegative : flow.inverseScatteringLength - mu < 0 := by
    nlinarith [(abs_le.mp window).2]
  have nonpole : flow.NonpoleAt mu := by
    unfold NonpoleAt
    linarith
  have leading : (flow.inverseScatteringLength - mu) *
      (flow.mass / (4 * Real.pi) * flow.c0 mu) = 1 := by
    simpa only [sub_eq_add_neg, add_comm] using
      (((flow.equation_eleven_iff_first_two_matching_equations).mp solution).2 mu nonpole).1
  have bounds := ContactChains.leading_matching_bounds_normalized_contact
    (flow.mass / (4 * Real.pi) * flow.c0 mu) mu flow.inverseScatteringLength rho
    positive window ratioBelowOne leading
  have couplingNegative : flow.mass / (4 * Real.pi) * flow.c0 mu < 0 := by
    by_contra notNegative
    have impossible := mul_nonpos_of_nonpos_of_nonneg (le_of_lt denominatorNegative)
      (le_of_not_gt notNegative)
    rw [leading] at impossible
    norm_num at impossible
  have productNegative := mul_neg_of_pos_of_neg positive couplingNegative
  refine ⟨nonpole, ?_⟩
  simpa only [abs_of_neg productNegative, neg_mul, mul_assoc] using bounds

/-- The first derivative contact is fixed by the same running solution and
the effective range. No independent C2 scaling premise is needed. Zero or
negative effective range is retained; no natural-size bound is inferred. -/
theorem equation_eleven_derives_normalized_derivative_contact
    (flow : PionlessRGFlow) (solution : flow.EquationElevenAt)
    (mu : Real) (nonpole : flow.NonpoleAt mu) :
    mu ^ 2 * (flow.mass / (4 * Real.pi)) * flow.c2 mu =
      flow.effectiveRange / 2 *
        (-mu * (flow.mass / (4 * Real.pi)) * flow.c0 mu) ^ 2 := by
  obtain ⟨leading, correction⟩ :=
    ((flow.equation_eleven_iff_first_two_matching_equations).mp solution).2 mu nonpole
  have relation : flow.mass / (4 * Real.pi) * flow.c2 mu =
      flow.effectiveRange / 2 * (flow.mass / (4 * Real.pi) * flow.c0 mu) ^ 2 := by
    calc
      _ = ((-mu + flow.inverseScatteringLength) *
          (flow.mass / (4 * Real.pi) * flow.c0 mu)) *
          (flow.mass / (4 * Real.pi) * flow.c2 mu) := by rw [leading, one_mul]
      _ = ((-mu + flow.inverseScatteringLength) *
          (flow.mass / (4 * Real.pi) * flow.c2 mu)) *
          (flow.mass / (4 * Real.pi) * flow.c0 mu) := by ring
      _ = _ := by rw [correction]; ring
  rw [mul_assoc, relation]
  ring

/-- Quantitative C0 and C2 power counting on the same finite scale window.
The two-sided C2 estimate degenerates correctly when r0 = 0. To interpret
the derivative insertion as suppressed one still needs a natural-range
and low-momentum condition; higher contacts are not covered by (11). -/
theorem scale_window_derives_first_two_contact_bounds
    (flow : PionlessRGFlow) (solution : flow.EquationElevenAt)
    (mu rho : Real) (positive : 0 < mu)
    (ratioBelowOne : rho < 1)
    (window : |flow.inverseScatteringLength| <= rho * mu) :
    flow.NonpoleAt mu ∧
      (1 / (1 + rho) <= -mu * (flow.mass / (4 * Real.pi)) * flow.c0 mu ∧
        -mu * (flow.mass / (4 * Real.pi)) * flow.c0 mu <= 1 / (1 - rho)) ∧
      (|flow.effectiveRange| / 2 * (1 / (1 + rho)) ^ 2 <=
          |mu ^ 2 * (flow.mass / (4 * Real.pi)) * flow.c2 mu| ∧
        |mu ^ 2 * (flow.mass / (4 * Real.pi)) * flow.c2 mu| <=
          |flow.effectiveRange| / 2 * (1 / (1 - rho)) ^ 2) := by
  obtain ⟨nonpole, lower, upper⟩ := flow.scale_window_derives_leading_contact_bounds
    solution mu rho positive ratioBelowOne window
  have ratioNonnegative : 0 <= rho := by nlinarith [abs_nonneg flow.inverseScatteringLength]
  refine ⟨nonpole, ⟨lower, upper⟩, ?_⟩
  rw [flow.equation_eleven_derives_normalized_derivative_contact solution mu nonpole,
    abs_mul, abs_div, abs_of_pos (by norm_num : (0 : Real) < 2),
    abs_of_nonneg (sq_nonneg (-mu * (flow.mass / (4 * Real.pi)) * flow.c0 mu))]
  have leftNonnegative : 0 <= 1 / (1 + rho) := by positivity
  have middleNonnegative := le_trans leftNonnegative lower
  constructor
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ leftNonnegative lower 2) (by positivity)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ middleNonnegative upper 2) (by positivity)

namespace Countermodels

/-- Two smooth candidate flows agree with the printed contacts at mu = 0;
their first derivatives there are different. -/
def constantSample : PionlessRGFlow :=
  ⟨4 * Real.pi, 1, 2, fun _ => 1, fun _ => 1⟩

theorem a_correct_zero_scale_sample_does_not_determine_the_beta_equations :
    constantSample.PhysicalAt ∧ constantSample.NonpoleAt 0 ∧
      (constantSample.c0 0 = constantSample.c0Solution 0 ∧
        constantSample.c2 0 = constantSample.c2Solution 0) ∧
      ¬constantSample.ExactBetaDerivativesAt 0 := by
  refine ⟨by dsimp [PhysicalAt, constantSample]; positivity,
    by norm_num [NonpoleAt, constantSample], ?_, ?_⟩
  · norm_num [constantSample, c0Solution, c2Solution, Real.pi_ne_zero]
    field_simp
    ring
  · intro derivatives
    have same := derivatives.1.unique (hasDerivAt_const (0 : Real) (1 : Real))
    norm_num [constantSample, Real.pi_ne_zero] at same

theorem the_zero_scale_weight_does_not_test_a_candidate_derivative :
    (0 * (37 : Real) = constantSample.beta0 0 ∧
      0 * (41 : Real) = constantSample.beta2 0) ∧
      ¬constantSample.ExactBetaDerivativesAt 0 := by
  exact ⟨by simp [beta0, beta2],
    a_correct_zero_scale_sample_does_not_determine_the_beta_equations.2.2.2⟩

theorem the_contact_pole_is_not_a_zero_scale_boundary_point :
    constantSample.PhysicalAt ∧ constantSample.NonpoleAt 0 ∧
      ¬constantSample.NonpoleAt 1 := by
  exact ⟨a_correct_zero_scale_sample_does_not_determine_the_beta_equations.1,
    by norm_num [NonpoleAt, constantSample], by norm_num [NonpoleAt, constantSample]⟩

/-- Even mu = p > 0 can hit the pole for a positive scattering length.
Comparability alone cannot replace the inverse-length window premise. -/
theorem positive_comparable_scale_can_hit_the_contact_pole
    (flow : PionlessRGFlow) (positiveInverseLength : 0 < flow.inverseScatteringLength) :
    0 < flow.inverseScatteringLength ∧ ¬flow.NonpoleAt flow.inverseScatteringLength := by
  exact ⟨positiveInverseLength, by simp [NonpoleAt]⟩

/-- For every fixed finite nonzero scattering length, sufficiently small
positive momentum leaves the enhanced-counting window. -/
theorem fixed_scattering_length_does_not_allow_the_window_at_all_momenta
    (flow : PionlessRGFlow) (nonzeroInverseLength : flow.inverseScatteringLength ≠ 0)
    (rho : Real) (ratioNonnegative : 0 <= rho) :
    ∃ momentum : Real, 0 < momentum ∧
      ¬ |flow.inverseScatteringLength| <= rho * momentum := by
  have inversePositive : 0 < |flow.inverseScatteringLength| :=
    abs_pos.mpr nonzeroInverseLength
  refine ⟨|flow.inverseScatteringLength| / (rho + 1), by positivity, ?_⟩
  apply not_le.mpr
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (by positivity : 0 < rho + 1)).2
  nlinarith

end Countermodels
end
end PionlessRGFlow


/-- Formal coefficients, indexed by power n - 1. In particular indices 0 and
1 retain p^-1 and p^0. This is not a convergent series or a remainder bound. -/
structure PionAmplitudeScaleExpansion (Scale : Type uScale) where
  retained : Scale -> Nat -> Complex
  omitted : Scale -> Nat -> Complex
  full : Scale -> Nat -> Complex

namespace PionAmplitudeScaleExpansion

variable {Scale : Type uScale}

def momentumPower (n : Nat) : Int := (n : Int) - 1

theorem retained_indices_are_exactly_the_powers_through_zero (n : Nat) :
    n ≤ 1 ↔ momentumPower n ≤ 0 := by simp [momentumPower]

def CompletesAt (expansion : PionAmplitudeScaleExpansion Scale) : Prop :=
  ∀ scale n, expansion.full scale n = expansion.retained scale n + expansion.omitted scale n

def OmittedBeyondSubleadingAt (expansion : PionAmplitudeScaleExpansion Scale) : Prop :=
  ∀ scale n, n ≤ 1 -> expansion.omitted scale n = 0

def FullScaleIndependentAt (expansion : PionAmplitudeScaleExpansion Scale) : Prop :=
  ∀ left right n, expansion.full left n = expansion.full right n

def ThroughSubleadingAt (expansion : PionAmplitudeScaleExpansion Scale) : Prop :=
  ∀ left right n, n ≤ 1 -> expansion.retained left n = expansion.retained right n

def ExactRetainedScaleIndependentAt (expansion : PionAmplitudeScaleExpansion Scale) : Prop :=
  ∀ left right n, expansion.retained left n = expansion.retained right n

theorem completion_and_full_invariance_derive_computed_order_invariance
    (expansion : PionAmplitudeScaleExpansion Scale)
    (completion : expansion.CompletesAt) (omitted : expansion.OmittedBeyondSubleadingAt)
    (invariant : expansion.FullScaleIndependentAt) : expansion.ThroughSubleadingAt := by
  intro left right n retained
  have equal := invariant left right n
  rw [completion left n, completion right n, omitted left n retained, omitted right n retained] at equal
  simpa using equal

theorem omitted_terms_cancel_the_actual_retained_residual
    (expansion : PionAmplitudeScaleExpansion Scale)
    (completion : expansion.CompletesAt) (invariant : expansion.FullScaleIndependentAt) :
    ∀ left right n, expansion.retained left n - expansion.retained right n =
      -(expansion.omitted left n - expansion.omitted right n) := by
  intro left right n
  have equal := invariant left right n
  rw [completion, completion] at equal
  linear_combination equal

namespace Countermodels
noncomputable section

def higherResidual : PionAmplitudeScaleExpansion Real where
  retained := fun scale n => if n = 2 then (scale : Complex) else 1
  omitted := fun scale n => if n = 2 then -(scale : Complex) else 0
  full := fun _ n => if n = 2 then 0 else 1

theorem computed_order_cancellation_does_not_give_exact_retained_invariance :
    (higherResidual.CompletesAt ∧ higherResidual.OmittedBeyondSubleadingAt ∧
      higherResidual.FullScaleIndependentAt ∧ higherResidual.ThroughSubleadingAt) ∧
      ¬higherResidual.ExactRetainedScaleIndependentAt := by
  have completion : higherResidual.CompletesAt := by
    intro scale n
    by_cases h : n = 2 <;> simp [higherResidual, h]
  have omitted : higherResidual.OmittedBeyondSubleadingAt := by
    intro scale n low
    have h : n ≠ 2 := by omega
    simp [higherResidual, h]
  have full : higherResidual.FullScaleIndependentAt := by intro left right n; rfl
  refine ⟨⟨completion, omitted, full,
    higherResidual.completion_and_full_invariance_derive_computed_order_invariance
      completion omitted full⟩, ?_⟩
  intro exactInvariant
  have impossible := exactInvariant 0 1 2
  norm_num [higherResidual] at impossible

def leadingOmission : PionAmplitudeScaleExpansion Real where
  retained := fun scale n => if n = 0 then (scale : Complex) else 1
  omitted := fun scale n => if n = 0 then -(scale : Complex) else 0
  full := fun _ n => if n = 0 then 0 else 1

theorem full_invariance_without_the_omitted_order_condition_is_insufficient :
    (leadingOmission.CompletesAt ∧ leadingOmission.FullScaleIndependentAt) ∧
      ¬leadingOmission.ThroughSubleadingAt := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro scale n
    by_cases h : n = 0 <;> simp [leadingOmission, h]
  · intro left right n
    rfl
  · intro invariant
    have impossible := invariant 0 1 0 (by norm_num)
    norm_num [leadingOmission] at impossible

end
end Countermodels
end PionAmplitudeScaleExpansion

/-- The complete pointwise implication of printed v2 equations (5)-(6).
The bubble sum is an explicit input, not a proved loop calculation. Positive
mass and nonnegative momentum delimit the source's nonrelativistic channel;
the algebra also holds beyond those inequalities. Reality of the contact,
the nonpole condition, and the source normalization are not hidden predicates.
No error estimate, potential realization, or relativistic extension follows. -/
theorem real_contact_bubble_formula_has_unitary_source_normalization
    (mass scale momentum : Real) (contact amplitude : Complex)
    (_positiveMass : 0 < mass) (_nonnegativeMomentum : 0 ≤ momentum)
    (realContact : contact.im = 0)
    (nonpole : 1 + (mass : Complex) * contact *
      ((scale : Complex) + Complex.I * (momentum : Complex)) /
        (4 * Real.pi : Real) ≠ 0)
    (formula : Complex.I * amplitude = (-Complex.I * contact) /
      (1 + (mass : Complex) * contact *
        ((scale : Complex) + Complex.I * (momentum : Complex)) /
          (4 * Real.pi : Real))) :
    Complex.normSq
      (1 + Complex.I * (momentum * mass / (2 * Real.pi) : Real) * amplitude) = 1 := by
  have realValue : contact = (contact.re : Complex) := by
    apply Complex.ext <;> simp [realContact]
  have denominator : 1 + (mass : Complex) * contact *
      ((scale : Complex) + Complex.I * (momentum : Complex)) /
        (4 * Real.pi : Real) =
      PhysicsLogic.Framework.ElasticSWave.contactDenominator
        (mass / (4 * Real.pi) * contact.re) scale momentum := by
    rw [realValue]
    unfold PhysicsLogic.Framework.ElasticSWave.contactDenominator
    simp only [Complex.ofReal_re]
    push_cast
    ring
  have amplitudeValue : amplitude = -contact /
      (1 + (mass : Complex) * contact *
        ((scale : Complex) + Complex.I * (momentum : Complex)) /
          (4 * Real.pi : Real)) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [formula]
    ring
  have reduced : (mass / (4 * Real.pi) : Real) * amplitude =
      PhysicsLogic.Framework.ElasticSWave.contactAmplitude
        (mass / (4 * Real.pi) * contact.re) scale momentum := by
    rw [amplitudeValue, denominator]
    unfold PhysicsLogic.Framework.ElasticSWave.contactAmplitude
    rw [realValue]
    simp only [Complex.ofReal_re]
    push_cast
    ring
  have normalization :
      1 + Complex.I * (momentum * mass / (2 * Real.pi) : Real) * amplitude =
      PhysicsLogic.Framework.ElasticSWave.sMatrix momentum
        ((mass / (4 * Real.pi) : Real) * amplitude) := by
    unfold PhysicsLogic.Framework.ElasticSWave.sMatrix
    push_cast
    ring
  rw [normalization, reduced]
  exact PhysicsLogic.Framework.ElasticSWave.real_contact_amplitude_is_elastic_unitary
    _ _ _ (denominator ▸ nonpole)

/--
Value-level content of the original pionless PDS equations (4) and (5).
The readout keeps the on-shell energy, subtraction scale, momentum, contact
polynomial, PDS loop family, and resummed amplitude distinct. Complex-valued
formulae are retained literally; loop integration, analytic continuation,
and bubble summation remain imported calculations rather than fake Lean
proofs of the paper's analysis. The legacy API names EquationFivePDSLoopAt
and EquationSixPDSAmplitudeAt are retained for compatibility; their printed
v2 source numbers are (4) and (5), not their historical Lean identifiers.
-/
structure PionlessPDSFormulaReadout
    (Channel : Type uChannel) (Scale : Type uScale)
    (Momentum : Type uMomentum) where
  nucleonMassValue : Real
  subtractionScaleValueAt : Scale -> Real
  momentumValueAt : Momentum -> Real
  centerOfMassEnergyValueAt : Momentum -> Real
  contactPolynomialValueAt : Channel -> Scale -> Momentum -> Complex
  pdsLoopValueAt : Nat -> Channel -> Scale -> Momentum -> Complex
  pdsAmplitudeValueAt : Channel -> Scale -> Momentum -> Complex

namespace PionlessPDSFormulaReadout

set_option backward.isDefEq.respectTransparency false

variable
  {Channel : Type uChannel}
  {Scale : Type uScale}
  {Momentum : Type uMomentum}

def PositiveMassAt
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum) : Prop :=
  0 < readout.nucleonMassValue

/--
The displayed loop formula is evaluated on the center-of-mass shell
`M E = p^2`, the relation used when the paper passes from the
dimensionally regulated integral to the PDS expression.
-/
def OnShellEnergyAt
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum) : Prop :=
  forall momentum,
    readout.nucleonMassValue *
        readout.centerOfMassEnergyValueAt momentum =
      readout.momentumValueAt momentum ^ 2

/-- The chosen nonrelativistic shell determines the entire energy family.
This is not a derivation of the shell from relativistic nucleon dynamics;
the source neglects energy-momentum corrections after author TeX label 1
and in the footnote preceding label 6. -/
theorem on_shell_energy_iff_nonrelativistic_dispersion
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum)
    (mass : readout.nucleonMassValue ≠ 0) :
    readout.OnShellEnergyAt ↔
      readout.centerOfMassEnergyValueAt =
        fun momentum => readout.momentumValueAt momentum ^ 2 / readout.nucleonMassValue := by
  constructor
  · intro shell
    funext momentum
    apply (eq_div_iff mass).mpr
    simpa only [mul_comm] using shell momentum
  · intro energy
    intro momentum
    rw [energy]
    field_simp

noncomputable def pdsLoopRightHandSideValueAt
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum)
    (power : Nat) (scale : Scale) (momentum : Momentum) : Complex :=
  -(Complex.ofReal
      ((readout.nucleonMassValue *
          readout.centerOfMassEnergyValueAt momentum) ^ power) *
      Complex.ofReal (readout.nucleonMassValue / (4 * Real.pi)) *
      (Complex.ofReal (readout.subtractionScaleValueAt scale) +
        Complex.I * Complex.ofReal (readout.momentumValueAt momentum)))

/--
Printed v2 equation (4):
`I_n^PDS = -(M E)^n (M / 4 pi) (mu + i p)`.
The equation is retained for every loop power. The selected bubble-chain
route uses its actual zero-power member, not a parallel abstract loop value.
-/
def EquationFivePDSLoopAt
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum) : Prop :=
  readout.PositiveMassAt /\
    readout.OnShellEnergyAt /\
      forall power channel scale momentum,
        readout.pdsLoopValueAt power channel scale momentum =
          readout.pdsLoopRightHandSideValueAt power scale momentum

noncomputable def bubbleDenominatorValueAt
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Complex :=
  1 +
    (Complex.ofReal readout.nucleonMassValue *
        readout.contactPolynomialValueAt channel scale momentum *
        (Complex.ofReal (readout.subtractionScaleValueAt scale) +
          Complex.I * Complex.ofReal (readout.momentumValueAt momentum))) /
      Complex.ofReal (4 * Real.pi)

/--
Printed v2 equation (5), author TeX label `6`:
`i A = -i C(p^2, mu) /
  (1 + M C(p^2, mu) (mu + i p) / (4 pi))`.
The denominator condition is explicit because the printed quotient is not a
totalized physical amplitude at its pole.
-/
def EquationSixPDSAmplitudeAt
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum) : Prop :=
  readout.PositiveMassAt /\
    readout.OnShellEnergyAt /\
      forall channel scale momentum,
        Ne (readout.bubbleDenominatorValueAt channel scale momentum) 0 /\
          Complex.I * readout.pdsAmplitudeValueAt channel scale momentum =
            (-Complex.I *
                readout.contactPolynomialValueAt channel scale momentum) /
              readout.bubbleDenominatorValueAt channel scale momentum

def EquationsFiveAndSixAt
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum) : Prop :=
  readout.EquationFivePDSLoopAt /\
    readout.EquationSixPDSAmplitudeAt

/-- Real contact couplings describe the selected elastic channel. A complex
absorptive contact is not silently treated as a unitary one-channel theory. -/
def ElasticContactDomainAt
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  0 ≤ readout.momentumValueAt momentum ∧
    (readout.contactPolynomialValueAt channel scale momentum).im = 0

noncomputable def scaledContactValueAt
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Real :=
  readout.nucleonMassValue / (4 * Real.pi) *
    (readout.contactPolynomialValueAt channel scale momentum).re

noncomputable def reducedAmplitudeValueAt
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Complex :=
  (readout.nucleonMassValue / (4 * Real.pi) : Real) *
    readout.pdsAmplitudeValueAt channel scale momentum

/-- The literal scalar normalization in printed source equation (6). -/
noncomputable def elasticSMatrixValueAt
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Complex :=
  1 + Complex.I *
    (readout.momentumValueAt momentum * readout.nucleonMassValue /
      (2 * Real.pi) : Real) *
    readout.pdsAmplitudeValueAt channel scale momentum

noncomputable def contactEffectiveRangeValueAt
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Real :=
  -(readout.scaledContactValueAt channel scale momentum)⁻¹ -
    readout.subtractionScaleValueAt scale

theorem source_scalar_s_matrix_has_reduced_amplitude_normalization
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    readout.elasticSMatrixValueAt channel scale momentum =
      PhysicsLogic.Framework.ElasticSWave.sMatrix
        (readout.momentumValueAt momentum)
        (readout.reducedAmplitudeValueAt channel scale momentum) := by
  unfold elasticSMatrixValueAt reducedAmplitudeValueAt
    PhysicsLogic.Framework.ElasticSWave.sMatrix
  push_cast
  ring

theorem real_contact_retains_actual_bubble_denominator
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (realContact :
      (readout.contactPolynomialValueAt channel scale momentum).im = 0) :
    readout.bubbleDenominatorValueAt channel scale momentum =
      PhysicsLogic.Framework.ElasticSWave.contactDenominator
        (readout.scaledContactValueAt channel scale momentum)
        (readout.subtractionScaleValueAt scale)
        (readout.momentumValueAt momentum) := by
  have contact : readout.contactPolynomialValueAt channel scale momentum =
      ((readout.contactPolynomialValueAt channel scale momentum).re : Complex) := by
    apply Complex.ext <;> simp [realContact]
  unfold bubbleDenominatorValueAt scaledContactValueAt
    PhysicsLogic.Framework.ElasticSWave.contactDenominator
  rw [contact]
  simp only [Complex.ofReal_re]
  push_cast
  ring

theorem equation_six_recovers_actual_reduced_contact_amplitude
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (formula : readout.EquationSixPDSAmplitudeAt)
    (realContact :
      (readout.contactPolynomialValueAt channel scale momentum).im = 0) :
    readout.reducedAmplitudeValueAt channel scale momentum =
      PhysicsLogic.Framework.ElasticSWave.contactAmplitude
        (readout.scaledContactValueAt channel scale momentum)
        (readout.subtractionScaleValueAt scale)
        (readout.momentumValueAt momentum) := by
  have contact : readout.contactPolynomialValueAt channel scale momentum =
      ((readout.contactPolynomialValueAt channel scale momentum).re : Complex) := by
    apply Complex.ext <;> simp [realContact]
  have amplitude : readout.pdsAmplitudeValueAt channel scale momentum =
      -readout.contactPolynomialValueAt channel scale momentum /
        readout.bubbleDenominatorValueAt channel scale momentum := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [(formula.2.2 channel scale momentum).2]
    ring
  unfold reducedAmplitudeValueAt
  rw [amplitude,
    readout.real_contact_retains_actual_bubble_denominator
      channel scale momentum realContact]
  unfold PhysicsLogic.Framework.ElasticSWave.contactAmplitude scaledContactValueAt
  rw [contact]
  simp only [Complex.ofReal_re]
  push_cast
  ring

theorem equation_six_with_real_contact_proves_elastic_unitarity
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (formula : readout.EquationSixPDSAmplitudeAt)
    (domain : readout.ElasticContactDomainAt channel scale momentum) :
    Complex.normSq (readout.elasticSMatrixValueAt channel scale momentum) = 1 := by
  exact real_contact_bubble_formula_has_unitary_source_normalization
    readout.nucleonMassValue (readout.subtractionScaleValueAt scale)
    (readout.momentumValueAt momentum)
    (readout.contactPolynomialValueAt channel scale momentum)
    (readout.pdsAmplitudeValueAt channel scale momentum)
    formula.1 domain.1 domain.2
    (formula.2.2 channel scale momentum).1 (formula.2.2 channel scale momentum).2

theorem nonzero_contact_recovers_source_inverse_amplitude
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (formula : readout.EquationSixPDSAmplitudeAt)
    (realContact :
      (readout.contactPolynomialValueAt channel scale momentum).im = 0)
    (nonzero : readout.scaledContactValueAt channel scale momentum ≠ 0) :
    Complex.I * (readout.momentumValueAt momentum : Complex) +
        (readout.reducedAmplitudeValueAt channel scale momentum)⁻¹ =
      (readout.contactEffectiveRangeValueAt channel scale momentum : Complex) := by
  rw [readout.equation_six_recovers_actual_reduced_contact_amplitude
    channel scale momentum formula realContact,
    PhysicsLogic.Framework.ElasticSWave.nonzero_contact_recovers_effective_range_function
      _ _ _ nonzero]
  exact PhysicsLogic.Framework.ElasticSWave.inverse_amplitude_recovers_real_effective_range_function
    _ _

/-- The phase-function remainder is a separate quantitative input. The
inverse readout in printed equation (7) transfers it only with the selected
positive-momentum stability scale; the PDS formula alone is not an error bound. -/
theorem controlled_phase_error_bounds_the_pds_amplitude_error
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (formula : readout.EquationSixPDSAmplitudeAt)
    (realContact : (readout.contactPolynomialValueAt channel scale momentum).im = 0)
    (nonzero : readout.scaledContactValueAt channel scale momentum ≠ 0)
    (approximatePhase error lowerMomentum : Real)
    (lowerPositive : 0 < lowerMomentum)
    (inBand : lowerMomentum ≤ readout.momentumValueAt momentum)
    (controlled : |approximatePhase - readout.contactEffectiveRangeValueAt channel scale momentum| ≤
      error) :
    PhysicsLogic.Framework.ElasticSWave.NonvacuousElasticSWaveAt
      approximatePhase (readout.momentumValueAt momentum)
      (PhysicsLogic.Framework.ElasticSWave.reducedAmplitude
        approximatePhase (readout.momentumValueAt momentum)) ∧
    ‖PhysicsLogic.Framework.ElasticSWave.reducedAmplitude
        approximatePhase (readout.momentumValueAt momentum) -
      readout.reducedAmplitudeValueAt channel scale momentum‖ ≤ error / lowerMomentum ^ 2 := by
  refine ⟨PhysicsLogic.Framework.ElasticSWave.real_effective_range_function_realizes_elastic_scattering
    _ _ (lt_of_lt_of_le lowerPositive inBand), ?_⟩
  rw [readout.equation_six_recovers_actual_reduced_contact_amplitude
    channel scale momentum formula realContact,
    PhysicsLogic.Framework.ElasticSWave.nonzero_contact_recovers_effective_range_function
      _ _ _ nonzero]
  exact PhysicsLogic.Framework.ElasticSWave.controlled_phase_error_bounds_amplitude_error
    _ _ _ _ _ lowerPositive inBand controlled

namespace Countermodels

noncomputable def elasticPDSSeed (contact : Complex) :
    PionlessPDSFormulaReadout Unit Unit Unit where
  nucleonMassValue := 4 * Real.pi
  subtractionScaleValueAt := fun _ => 0
  momentumValueAt := fun _ => 1
  centerOfMassEnergyValueAt := fun _ => (4 * Real.pi)⁻¹
  contactPolynomialValueAt := fun _ _ _ => contact
  pdsLoopValueAt := fun _ _ _ _ => 0
  pdsAmplitudeValueAt := fun _ _ _ => 0

noncomputable def elasticPDSControl (contact : Complex) :
    PionlessPDSFormulaReadout Unit Unit Unit :=
  { elasticPDSSeed contact with
    pdsLoopValueAt := fun power _ scale momentum =>
      (elasticPDSSeed contact).pdsLoopRightHandSideValueAt power scale momentum
    pdsAmplitudeValueAt := fun channel scale momentum =>
      -contact / (elasticPDSSeed contact).bubbleDenominatorValueAt
        channel scale momentum }

theorem elastic_control_bubble_denominator (contact : Complex) :
    (elasticPDSControl contact).bubbleDenominatorValueAt () () () =
      1 + contact * Complex.I := by
  simp only [elasticPDSControl, elasticPDSSeed, bubbleDenominatorValueAt]
  push_cast
  field_simp
  ring

theorem elastic_control_reduced_amplitude (contact : Complex) :
    (elasticPDSControl contact).reducedAmplitudeValueAt () () () =
      -contact / (1 + contact * Complex.I) := by
  have denominator := elastic_control_bubble_denominator contact
  change (elasticPDSSeed contact).bubbleDenominatorValueAt () () () = _ at denominator
  change (((4 * Real.pi) / (4 * Real.pi) : Real) : Complex) *
    (-contact / (elasticPDSSeed contact).bubbleDenominatorValueAt () () ()) = _
  rw [div_self (mul_ne_zero (by norm_num) Real.pi_ne_zero), denominator]
  simp

theorem elastic_control_realizes_source_bubble_formulas (contact : Complex)
    (nonpole : 1 + contact * Complex.I ≠ 0) :
    (elasticPDSControl contact).EquationsFiveAndSixAt := by
  have mass : (elasticPDSControl contact).PositiveMassAt := by
    exact mul_pos (by norm_num) Real.pi_pos
  have shell : (elasticPDSControl contact).OnShellEnergyAt := by
    intro momentum
    change (4 * Real.pi) * (4 * Real.pi)⁻¹ = (1 : Real) ^ 2
    rw [mul_inv_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
    norm_num
  refine ⟨⟨mass, shell, ?_⟩, mass, shell, ?_⟩
  · intro power channel scale momentum
    rfl
  · intro channel scale momentum
    cases channel; cases scale; cases momentum
    refine ⟨?_, ?_⟩
    · simpa [elastic_control_bubble_denominator] using nonpole
    · change Complex.I * (-contact /
        (elasticPDSSeed contact).bubbleDenominatorValueAt () () ()) = _
      simp only [elasticPDSControl, elasticPDSSeed, bubbleDenominatorValueAt]
      ring

theorem real_contact_bubble_sum_realizes_source_unitarity :
    (elasticPDSControl 1).EquationsFiveAndSixAt ∧
      (elasticPDSControl 1).ElasticContactDomainAt () () () ∧
        Complex.normSq ((elasticPDSControl 1).elasticSMatrixValueAt () () ()) = 1 := by
  have nonpole : (1 + (1 : Complex) * Complex.I) ≠ 0 := by
    intro zero
    have imaginary := congrArg Complex.im zero
    norm_num at imaginary
  have formulas := elastic_control_realizes_source_bubble_formulas 1 nonpole
  have domain : (elasticPDSControl 1).ElasticContactDomainAt () () () := by
    norm_num [ElasticContactDomainAt, elasticPDSControl, elasticPDSSeed]
  exact ⟨formulas, domain,
    (elasticPDSControl 1).equation_six_with_real_contact_proves_elastic_unitarity
      () () () formulas.2 domain⟩

theorem complex_contact_bubble_formula_does_not_supply_elastic_unitarity :
    (elasticPDSControl (Complex.I / 2)).EquationsFiveAndSixAt ∧
      ¬(elasticPDSControl (Complex.I / 2)).ElasticContactDomainAt () () () ∧
        ¬Complex.normSq
          ((elasticPDSControl (Complex.I / 2)).elasticSMatrixValueAt () () ()) = 1 := by
  have nonpole : 1 + (Complex.I / 2) * Complex.I ≠ 0 := by
    norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]
  refine ⟨elastic_control_realizes_source_bubble_formulas _ nonpole, ?_, ?_⟩
  · norm_num [ElasticContactDomainAt, elasticPDSControl, elasticPDSSeed,
      Complex.div_im]
  · rw [source_scalar_s_matrix_has_reduced_amplitude_normalization,
      elastic_control_reduced_amplitude]
    norm_num [PhysicsLogic.Framework.ElasticSWave.sMatrix,
      elasticPDSControl, elasticPDSSeed, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]

/--
A positive-scale PDS loop output with an on-shell energy and a nonsingular
bubble denominator still need not provide the resummed amplitude. This keeps
the actual equation-(4) loop family and the physical domain, rather than
treating a calculation name as evidence for printed equations (4) and (5).
-/
def NamedPDSOutputsAt
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum) : Prop :=
  readout.PositiveMassAt /\
    readout.OnShellEnergyAt /\
      (forall scale, 0 < readout.subtractionScaleValueAt scale) /\
        (forall power channel scale momentum,
          readout.pdsLoopValueAt power channel scale momentum =
            readout.pdsLoopRightHandSideValueAt power scale momentum) /\
          forall channel scale momentum,
            Ne (readout.bubbleDenominatorValueAt channel scale momentum) 0

noncomputable def wrongNamedPDSOutputs :
    PionlessPDSFormulaReadout Unit Unit Unit where
  nucleonMassValue := 1
  subtractionScaleValueAt := fun _ => 1
  momentumValueAt := fun _ => 0
  centerOfMassEnergyValueAt := fun _ => 0
  contactPolynomialValueAt := fun _ _ _ => 0
  pdsLoopValueAt := fun power _ _ _ =>
    -(Complex.ofReal ((1 * 0) ^ power) *
      Complex.ofReal (1 / (4 * Real.pi)) *
      (Complex.ofReal 1 + Complex.I * Complex.ofReal 0))
  pdsAmplitudeValueAt := fun _ _ _ => 1

theorem named_pds_outputs_do_not_supply_equations_five_and_six :
    NamedPDSOutputsAt wrongNamedPDSOutputs /\
      Not wrongNamedPDSOutputs.EquationsFiveAndSixAt := by
  constructor
  · norm_num [NamedPDSOutputsAt, PositiveMassAt, OnShellEnergyAt,
      wrongNamedPDSOutputs, pdsLoopRightHandSideValueAt,
      bubbleDenominatorValueAt]
  intro formulas
  have equation := (formulas.2.2.2 () () ()).2
  have imaginaryPart := congrArg Complex.im equation
  norm_num [wrongNamedPDSOutputs, EquationSixPDSAmplitudeAt,
    bubbleDenominatorValueAt] at imaginaryPart

end Countermodels

end PionlessPDSFormulaReadout

/--
Value-level content of KSW's displayed coupled-channel S-matrix relation.
The readout keeps the momentum-dependent amplitude matrix, `S - 1` matrix,
and the three real phase observables separate.  Its formula below retains the
printed complex matrix literally. Phase extraction below is derived from it
on an explicit zero-centered branch, not supplied as a desired conclusion.
-/
structure CoupledSMatrixFormulaReadout
    (Channel : Type uChannel) (Momentum : Type uMomentum)
    (Order : Type uOrder) where
  nucleonMassValue : Real
  momentumValueAt : Momentum -> Real
  amplitudeComponentValueAt :
    Channel -> Momentum -> CoupledAmplitudeComponent -> Order -> Complex
  sMatrixMinusIdentityComponentValueAt :
    Channel -> Momentum -> CoupledAmplitudeComponent -> Order -> Complex
  phaseObservableValueAt :
    Channel -> Momentum -> CoupledObservable -> Order -> Real

namespace CoupledSMatrixFormulaReadout

variable
  {Channel : Type uChannel}
  {Momentum : Type uMomentum}
  {Order : Type uOrder}

def PositiveMassAt
    (readout : CoupledSMatrixFormulaReadout Channel Momentum Order) : Prop :=
  0 < readout.nucleonMassValue

noncomputable def amplitudeSideValueAt
    (readout : CoupledSMatrixFormulaReadout Channel Momentum Order)
    (channel : Channel) (momentum : Momentum)
    (component : CoupledAmplitudeComponent) (order : Order) : Complex :=
  Complex.I *
      Complex.ofReal
        (readout.momentumValueAt momentum * readout.nucleonMassValue /
          (2 * Real.pi)) *
    readout.amplitudeComponentValueAt channel momentum component order

/--
The four entries on the right-hand side of KSW's displayed matrix:
`exp(2 i delta_0) cos(2 epsilon_1) - 1`,
`i exp(i(delta_0 + delta_2)) sin(2 epsilon_1)`, its symmetric partner, and
`exp(2 i delta_2) cos(2 epsilon_1) - 1`.
-/
noncomputable def phaseMatrixEntryValueAt
    (readout : CoupledSMatrixFormulaReadout Channel Momentum Order)
    (channel : Channel) (momentum : Momentum)
    (component : CoupledAmplitudeComponent) (order : Order) : Complex :=
  let deltaZero :=
    readout.phaseObservableValueAt channel momentum .sWave order
  let epsilonOne :=
    readout.phaseObservableValueAt channel momentum .mixingAngle order
  let deltaTwo :=
    readout.phaseObservableValueAt channel momentum .dWave order
  match component with
  | .sToS =>
      Complex.exp (Complex.I * Complex.ofReal (2 * deltaZero)) *
          Complex.ofReal (Real.cos (2 * epsilonOne)) -
        1
  | .sToD | .dToS =>
      Complex.I *
          Complex.exp
            (Complex.I * Complex.ofReal (deltaZero + deltaTwo)) *
        Complex.ofReal (Real.sin (2 * epsilonOne))
  | .dToD =>
      Complex.exp (Complex.I * Complex.ofReal (2 * deltaTwo)) *
          Complex.ofReal (Real.cos (2 * epsilonOne)) -
        1

set_option backward.isDefEq.respectTransparency false in
/-- First variation of the printed phase matrix about an unmixed S-wave
background. The real parameter is a formal expansion-family parameter, not
necessarily momentum. Vanishing background mixing and D-wave phases leave
independent first-order terms; they do not make those predictions zero. -/
theorem phase_matrix_first_variation_at_unmixed_background
    (readout : CoupledSMatrixFormulaReadout Channel Real Order)
    (channel : Channel) (order : Order) (slope : CoupledObservable -> Real)
    (derivatives : ∀ observable, HasDerivAt
      (fun t => readout.phaseObservableValueAt channel t observable order) (slope observable) 0)
    (unmixed : readout.phaseObservableValueAt channel 0 .mixingAngle order = 0 ∧
      readout.phaseObservableValueAt channel 0 .dWave order = 0) :
    ∀ component, HasDerivAt
      (fun t => readout.phaseMatrixEntryValueAt channel t component order)
      (match component with
       | .sToS => 2 * Complex.I * (slope .sWave : Complex) *
           Complex.exp (Complex.I * (2 * readout.phaseObservableValueAt channel 0 .sWave order : Real))
       | .sToD | .dToS => 2 * Complex.I * (slope .mixingAngle : Complex) *
           Complex.exp (Complex.I * (readout.phaseObservableValueAt channel 0 .sWave order : Real))
       | .dToD => 2 * Complex.I * (slope .dWave : Complex)) 0 := by
  have cosine := ((derivatives .mixingAngle).const_mul 2).cos.ofReal_comp
  have sine := ((derivatives .mixingAngle).const_mul 2).sin.ofReal_comp
  have sExp := (((derivatives .sWave).const_mul 2).ofReal_comp.const_mul Complex.I).cexp
  have dExp := (((derivatives .dWave).const_mul 2).ofReal_comp.const_mul Complex.I).cexp
  have mixedExp := (((derivatives .sWave).add (derivatives .dWave)).ofReal_comp.const_mul Complex.I).cexp
  intro component
  cases component with
  | sToS =>
    convert (sExp.mul cosine).sub_const 1 using 1 <;>
      simp [phaseMatrixEntryValueAt, unmixed.1, unmixed.2, Complex.ofReal_mul] <;> ring
  | sToD | dToS =>
    convert (mixedExp.const_mul Complex.I).mul sine using 1 <;>
      simp [phaseMatrixEntryValueAt, unmixed.1, unmixed.2, Complex.ofReal_mul] <;> ring
  | dToD =>
    convert (dExp.mul cosine).sub_const 1 using 1 <;>
      simp [phaseMatrixEntryValueAt, unmixed.1, unmixed.2, Complex.ofReal_mul] <;> ring

/--
Author TeX lines 495-501:
`S - 1 = i p M A / (2 pi)` equals the displayed two-by-two phase-shift
matrix.  The equality is retained componentwise over the momentum family for
the selected coupled channel and declared order.
-/
def EquationCoupledSMatrixAt
    (readout : CoupledSMatrixFormulaReadout Channel Momentum Order)
    (channel : Channel) (order : Order) : Prop :=
  readout.PositiveMassAt /\
    forall momentum component,
      readout.sMatrixMinusIdentityComponentValueAt
          channel momentum component order =
          readout.amplitudeSideValueAt channel momentum component order /\
        readout.sMatrixMinusIdentityComponentValueAt
            channel momentum component order =
          readout.phaseMatrixEntryValueAt channel momentum component order

/-- A sufficient local choice of real phase representatives for the leading
zero-phase statement in author TeX lines 504-510. The source does not specify
these intervals: they expose our convention, not an extra quoted source claim.
No restriction on the S-wave phase or division by momentum is needed. -/
def ZeroPhaseBranchAt
    (readout : CoupledSMatrixFormulaReadout Channel Momentum Order)
    (channel : Channel) (order : Order) : Prop :=
  forall momentum,
    -Real.pi / 4 < readout.phaseObservableValueAt channel momentum .mixingAngle order /\
      readout.phaseObservableValueAt channel momentum .mixingAngle order < Real.pi / 4 /\
    -Real.pi / 2 < readout.phaseObservableValueAt channel momentum .dWave order /\
      readout.phaseObservableValueAt channel momentum .dWave order < Real.pi / 2

/-- The displayed matrix determines the leading mixing and D-wave phases
on the declared branch. The vanishing amplitudes are calculation input;
the phase-zero consequence is not. -/
theorem zero_amplitudes_determine_phases_on_branch
    (readout : CoupledSMatrixFormulaReadout Channel Momentum Order)
    (channel : Channel) (order : Order)
    (formula : readout.EquationCoupledSMatrixAt channel order)
    (branch : readout.ZeroPhaseBranchAt channel order)
    (zeros : forall momentum,
      readout.amplitudeComponentValueAt channel momentum .sToD order = 0 /\
      readout.amplitudeComponentValueAt channel momentum .dToD order = 0) :
    forall momentum,
      readout.phaseObservableValueAt channel momentum .mixingAngle order = 0 /\
      readout.phaseObservableValueAt channel momentum .dWave order = 0 := by
  intro momentum
  have off := (formula.2 momentum .sToD).2.symm.trans (formula.2 momentum .sToD).1
  have diagonal := (formula.2 momentum .dToD).2.symm.trans (formula.2 momentum .dToD).1
  simp only [amplitudeSideValueAt, (zeros momentum).1, mul_zero,
    phaseMatrixEntryValueAt] at off
  have sine : Real.sin (2 * readout.phaseObservableValueAt channel momentum .mixingAngle order) = 0 := by
    have nonzero := mul_ne_zero Complex.I_ne_zero
      (Complex.exp_ne_zero (Complex.I * Complex.ofReal
        (readout.phaseObservableValueAt channel momentum .sWave order +
          readout.phaseObservableValueAt channel momentum .dWave order)))
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp off).resolve_left nonzero)
  rcases branch momentum with ⟨mixLower, mixUpper, dLower, dUpper⟩
  have mix : readout.phaseObservableValueAt channel momentum .mixingAngle order = 0 := by
    have angle := (Real.sin_eq_zero_iff_of_lt_of_lt
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).mp sine
    linarith
  simp only [amplitudeSideValueAt, (zeros momentum).2, mul_zero,
    phaseMatrixEntryValueAt, mix, Real.cos_zero, Complex.ofReal_one, mul_one] at diagonal
  have cosine : Real.cos (2 * readout.phaseObservableValueAt channel momentum .dWave order) = 1 := by
    have realPart := congrArg Complex.re (sub_eq_zero.mp diagonal)
    simpa [Complex.exp_re] using realPart
  have angle := (Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).mp cosine
  exact ⟨mix, by linarith⟩

namespace Countermodels

/--
A positive-momentum phase readout can retain the complete printed phase
matrix, including the symmetric off-diagonal entries, while failing to bind
that matrix to the scattering-amplitude normalization. A phase-output label
therefore cannot replace the full coupled S-matrix relation.
-/
def NamedCoupledPhaseOutputAt
    (readout : CoupledSMatrixFormulaReadout Channel Momentum Order) : Prop :=
  readout.PositiveMassAt /\
    (forall momentum, 0 < readout.momentumValueAt momentum) /\
      (forall channel momentum order,
        readout.sMatrixMinusIdentityComponentValueAt
            channel momentum .sToD order =
          readout.sMatrixMinusIdentityComponentValueAt
            channel momentum .dToS order) /\
        forall channel momentum component order,
          readout.sMatrixMinusIdentityComponentValueAt
              channel momentum component order =
            readout.phaseMatrixEntryValueAt
              channel momentum component order

noncomputable def wrongNamedCoupledPhaseOutput :
    CoupledSMatrixFormulaReadout Unit Unit Unit where
  nucleonMassValue := 1
  momentumValueAt := fun _ => 2 * Real.pi
  amplitudeComponentValueAt := fun _ _ component _ =>
    match component with
    | .sToS => 1
    | .sToD | .dToS | .dToD => 0
  sMatrixMinusIdentityComponentValueAt := fun _ _ _ _ => 0
  phaseObservableValueAt := fun _ _ _ _ => 0

theorem named_coupled_phase_output_does_not_supply_s_matrix_formula :
    NamedCoupledPhaseOutputAt wrongNamedCoupledPhaseOutput /\
      Not (wrongNamedCoupledPhaseOutput.EquationCoupledSMatrixAt () ()) := by
  constructor
  · norm_num [NamedCoupledPhaseOutputAt, PositiveMassAt,
      wrongNamedCoupledPhaseOutput, phaseMatrixEntryValueAt, Real.pi_pos]
    intro component
    cases component <;> rfl
  intro formula
  have component := (formula.2 () .sToS).1
  have imaginaryPart := congrArg Complex.im component
  norm_num [wrongNamedCoupledPhaseOutput, amplitudeSideValueAt,
    Real.pi_ne_zero] at imaginaryPart

end Countermodels

end CoupledSMatrixFormulaReadout

/-- The two pionless terms in printed equation (13), p. 5. The author TeX
uses label `14`; it is not the printed equation number. No pion contribution
or convergence of the full asymptotic expansion is asserted by this readout. -/
structure PionlessContactExpansionReadout where
  mass : Real
  momentum : Real
  subtractionScale : Real
  leadingCoupling : Real
  derivativeCoupling : Real
  leadingAmplitude : Complex
  derivativeInsertionAmplitude : Complex

namespace PionlessContactExpansionReadout

set_option backward.isDefEq.respectTransparency false

open PhysicsLogic.Framework

noncomputable section

def scaledLeadingCoupling (readout : PionlessContactExpansionReadout) : Real :=
  readout.mass / (4 * Real.pi) * readout.leadingCoupling

def scaledInsertion (readout : PionlessContactExpansionReadout) : Real :=
  readout.mass / (4 * Real.pi) * readout.derivativeCoupling * readout.momentum ^ 2

def bubbleDenominator (readout : PionlessContactExpansionReadout) : Complex :=
  ElasticSWave.contactDenominator readout.scaledLeadingCoupling
    readout.subtractionScale readout.momentum

def leadingReducedAmplitude (readout : PionlessContactExpansionReadout) : Complex :=
  (readout.mass / (4 * Real.pi) : Real) * readout.leadingAmplitude

def correctionReducedAmplitude (readout : PionlessContactExpansionReadout) : Complex :=
  (readout.mass / (4 * Real.pi) : Real) * readout.derivativeInsertionAmplitude

/-- The scalar PDS scattering residual through derivative grade one.
The formal variable counts insertions, not loops or numerical momentum.
The two local equations and printed equation (13) are derived below;
no infinite-series convergence or omitted-term estimate is asserted. -/
def EquationThirteenAt (readout : PionlessContactExpansionReadout) : Prop :=
  0 < readout.mass ∧ 0 ≤ readout.momentum ∧
    let interaction : PowerSeries Complex :=
      PowerSeries.C (readout.scaledLeadingCoupling : Complex) +
        PowerSeries.X * PowerSeries.C (readout.scaledInsertion : Complex)
    let result : PowerSeries Complex :=
      PowerSeries.C readout.leadingReducedAmplitude +
        PowerSeries.X * PowerSeries.C readout.correctionReducedAmplitude
    forall n : Nat, n <= 1 -> PowerSeries.coeff n
      (result + interaction * PowerSeries.C
        ((readout.subtractionScale : Complex) + Complex.I * (readout.momentum : Complex)) *
          result + interaction) = 0

/-- Exact preservation of the former two-equation specification, including
mass and zero-momentum domains. The single-insertion equation is coefficient
one of the same residual as the leading equation, not an extra chosen rule. -/
theorem equation_thirteen_iff_local_interaction_equations
    (readout : PionlessContactExpansionReadout) :
    readout.EquationThirteenAt ↔
      0 < readout.mass ∧ 0 ≤ readout.momentum ∧
    (readout.leadingReducedAmplitude + (readout.scaledLeadingCoupling : Complex) *
      ((readout.subtractionScale : Complex) + Complex.I * (readout.momentum : Complex)) *
        readout.leadingReducedAmplitude = -(readout.scaledLeadingCoupling : Complex) ∧
      readout.correctionReducedAmplitude + (readout.scaledLeadingCoupling : Complex) *
        ((readout.subtractionScale : Complex) + Complex.I * (readout.momentum : Complex)) *
          readout.correctionReducedAmplitude = -(readout.scaledInsertion : Complex) *
            (1 + ((readout.subtractionScale : Complex) + Complex.I * (readout.momentum : Complex)) *
              readout.leadingReducedAmplitude)) := by
  unfold EquationThirteenAt
  dsimp only
  rw [ContactChains.graded_scattering_equation_iff_first_two_terms]
  simp

/-- Arbitrary higher interaction and amplitude tails do not alter the two
retained equations. This is equality of formal coefficients only: their
numerical value at insertion parameter one need not be small or even defined. -/
theorem equation_thirteen_iff_graded_scattering_equation
    (readout : PionlessContactExpansionReadout)
    (higherInteraction higherResult : PowerSeries Complex) :
    readout.EquationThirteenAt ↔
      0 < readout.mass ∧ 0 ≤ readout.momentum ∧
        let interaction : PowerSeries Complex :=
          PowerSeries.C (readout.scaledLeadingCoupling : Complex) +
            PowerSeries.X * PowerSeries.C (readout.scaledInsertion : Complex) +
              PowerSeries.X ^ 2 * higherInteraction
        let result : PowerSeries Complex :=
          PowerSeries.C readout.leadingReducedAmplitude +
            PowerSeries.X * PowerSeries.C readout.correctionReducedAmplitude +
              PowerSeries.X ^ 2 * higherResult
        forall n : Nat, n <= 1 -> PowerSeries.coeff n
          (result + interaction * PowerSeries.C
            ((readout.subtractionScale : Complex) + Complex.I * (readout.momentum : Complex)) *
              result + interaction) = 0 := by
  rw [equation_thirteen_iff_local_interaction_equations]
  dsimp only
  rw [ContactChains.graded_scattering_equation_iff_first_two_terms]
  simp [PowerSeries.coeff_X_pow_mul']

/-- The source expansion solves the scalar contact scattering equation
through first order in a real insertion-counting parameter. The remaining
quadratic term is explicit. This characterization does not claim that the
truncated sum solves the full equation at parameter one. -/
theorem equation_thirteen_iff_first_order_scattering_equation
    (readout : PionlessContactExpansionReadout) :
    readout.EquationThirteenAt ↔
      0 < readout.mass ∧ 0 ≤ readout.momentum ∧
        (forall parameter : Real,
          (readout.leadingReducedAmplitude + (parameter : Complex) * readout.correctionReducedAmplitude) +
            ((readout.scaledLeadingCoupling + parameter * readout.scaledInsertion : Real) : Complex) *
              ((readout.subtractionScale : Complex) + Complex.I * (readout.momentum : Complex)) *
                (readout.leadingReducedAmplitude + (parameter : Complex) * readout.correctionReducedAmplitude) +
            ((readout.scaledLeadingCoupling + parameter * readout.scaledInsertion : Real) : Complex) =
          (parameter : Complex) ^ 2 * (readout.scaledInsertion : Complex) *
            ((readout.subtractionScale : Complex) + Complex.I * (readout.momentum : Complex)) *
              readout.correctionReducedAmplitude) := by
  rw [equation_thirteen_iff_local_interaction_equations]
  rw [ContactChains.local_equations_iff_quadratic_scattering_residual]

/-- Kernel-checked preservation of the previous reduced specification. The
nonpole condition follows from the leading equation, even at zero momentum. -/
theorem equation_thirteen_iff_reduced_source_terms (readout : PionlessContactExpansionReadout) :
    readout.EquationThirteenAt ↔
      0 < readout.mass ∧ 0 ≤ readout.momentum ∧ readout.bubbleDenominator ≠ 0 ∧
        readout.leadingReducedAmplitude = ElasticSWave.contactAmplitude
          readout.scaledLeadingCoupling readout.subtractionScale readout.momentum ∧
        readout.correctionReducedAmplitude = ElasticSWave.contactInsertionAmplitude
          readout.scaledLeadingCoupling readout.scaledInsertion
            readout.subtractionScale readout.momentum := by
  rw [equation_thirteen_iff_local_interaction_equations]
  rw [ContactChains.local_interaction_equations_iff_source_amplitudes]
  rfl

/-- Exact readback of printed equation (13). This equivalence includes the
old mass, zero-momentum and nonpole domain: normalization is invertible only
because the mass is positive. No running or effective-range matching is
required, and a zero leading contact remains allowed. -/
theorem equation_thirteen_iff_source_terms (readout : PionlessContactExpansionReadout) :
    readout.EquationThirteenAt ↔
      0 < readout.mass ∧ 0 ≤ readout.momentum ∧ readout.bubbleDenominator ≠ 0 ∧
        readout.leadingAmplitude = -(readout.leadingCoupling : Complex) / readout.bubbleDenominator ∧
        readout.derivativeInsertionAmplitude =
          -(readout.derivativeCoupling : Complex) * (readout.momentum : Complex) ^ 2 /
            readout.bubbleDenominator ^ 2 := by
  have normalizedLeading : ElasticSWave.contactAmplitude readout.scaledLeadingCoupling
      readout.subtractionScale readout.momentum =
      (readout.mass / (4 * Real.pi) : Real) *
        (-(readout.leadingCoupling : Complex) / readout.bubbleDenominator) := by
    unfold ElasticSWave.contactAmplitude bubbleDenominator scaledLeadingCoupling
    push_cast
    ring
  have normalizedInsertion : ElasticSWave.contactInsertionAmplitude readout.scaledLeadingCoupling
      readout.scaledInsertion readout.subtractionScale readout.momentum =
      (readout.mass / (4 * Real.pi) : Real) *
        (-(readout.derivativeCoupling : Complex) * (readout.momentum : Complex) ^ 2 /
          readout.bubbleDenominator ^ 2) := by
    unfold ElasticSWave.contactInsertionAmplitude scaledInsertion bubbleDenominator
    push_cast
    ring
  rw [equation_thirteen_iff_reduced_source_terms]
  unfold leadingReducedAmplitude correctionReducedAmplitude
  rw [normalizedLeading, normalizedInsertion]
  constructor
  · rintro ⟨mass, momentum, nonpole, leading, insertion⟩
    have normalization : ((readout.mass / (4 * Real.pi) : Real) : Complex) ≠ 0 := by
      exact_mod_cast (ne_of_gt (div_pos mass (by positivity : 0 < 4 * Real.pi)))
    exact ⟨mass, momentum, nonpole, mul_left_cancel₀ normalization leading,
      mul_left_cancel₀ normalization insertion⟩
  · rintro ⟨mass, momentum, nonpole, leading, insertion⟩
    exact ⟨mass, momentum, nonpole, congrArg _ leading, congrArg _ insertion⟩

theorem equation_thirteen_has_actual_reduced_amplitudes
    (readout : PionlessContactExpansionReadout) (formula : readout.EquationThirteenAt) :
    readout.leadingReducedAmplitude = ElasticSWave.contactAmplitude
        readout.scaledLeadingCoupling readout.subtractionScale readout.momentum ∧
      readout.correctionReducedAmplitude = ElasticSWave.contactInsertionAmplitude
        readout.scaledLeadingCoupling readout.scaledInsertion
          readout.subtractionScale readout.momentum :=
  ((readout.equation_thirteen_iff_reduced_source_terms).mp formula).2.2.2

theorem equation_thirteen_realizes_perturbative_elastic_unitarity
    (readout : PionlessContactExpansionReadout) (formula : readout.EquationThirteenAt)
    (positive : 0 < readout.momentum) :
    ElasticSWave.ElasticUnitaryAt readout.momentum readout.leadingReducedAmplitude ∧
      ElasticSWave.LinearizedOpticalTheoremAt readout.momentum
        readout.leadingReducedAmplitude readout.correctionReducedAmplitude := by
  have amplitudes := readout.equation_thirteen_has_actual_reduced_amplitudes formula
  have nonpole := ((readout.equation_thirteen_iff_reduced_source_terms).mp formula).2.2.1
  rw [amplitudes.1, amplitudes.2]
  exact ⟨ElasticSWave.real_contact_amplitude_is_elastic_unitary _ _ _ nonpole,
    ElasticSWave.real_contact_insertion_satisfies_linearized_unitarity
      _ _ _ _ positive nonpole⟩

theorem equation_thirteen_truncation_has_quadratic_optical_defect
    (readout : PionlessContactExpansionReadout) (formula : readout.EquationThirteenAt)
    (positive : 0 < readout.momentum) (parameter : Real) :
    ElasticSWave.opticalDefect readout.momentum
        (readout.leadingReducedAmplitude + (parameter : Complex) * readout.correctionReducedAmplitude) =
      -readout.momentum * parameter ^ 2 * Complex.normSq readout.correctionReducedAmplitude := by
  have unitarity := readout.equation_thirteen_realizes_perturbative_elastic_unitarity formula positive
  exact ElasticSWave.first_order_truncation_has_quadratic_optical_defect
    _ _ _ _ ((ElasticSWave.elastic_unitarity_iff_optical_theorem _ _ positive).mp unitarity.1)
    unitarity.2

namespace Countermodels

/-- Convenient units with M/(4 pi) = 1. These are exact source-formula
controls, not experimental values of the nuclear couplings. -/
def singleInsertionControl : PionlessContactExpansionReadout where
  mass := 4 * Real.pi
  momentum := 1
  subtractionScale := 0
  leadingCoupling := -1
  derivativeCoupling := 1 / 32
  leadingAmplitude := (1 + Complex.I) / 2
  derivativeInsertionAmplitude := -Complex.I / 64

def missingInsertionControl : PionlessContactExpansionReadout :=
  { singleInsertionControl with derivativeInsertionAmplitude := 0 }

def otherSubtractionScaleControl : PionlessContactExpansionReadout :=
  { singleInsertionControl with
    subtractionScale := 1
    leadingCoupling := -1 / 2
    derivativeCoupling := 1 / 128 }

def resummedTwoContactAmplitude (readout : PionlessContactExpansionReadout) : Complex :=
  ElasticSWave.contactAmplitude (readout.scaledLeadingCoupling + readout.scaledInsertion)
    readout.subtractionScale readout.momentum

def TwoTermScaleIndependentWithUnitaryResummationsAt
    (left right : PionlessContactExpansionReadout) : Prop :=
  left.EquationThirteenAt ∧ right.EquationThirteenAt ∧
    left.subtractionScale ≠ right.subtractionScale ∧
      left.leadingReducedAmplitude = right.leadingReducedAmplitude ∧
        left.correctionReducedAmplitude = right.correctionReducedAmplitude ∧
          ElasticSWave.ElasticUnitaryAt left.momentum (resummedTwoContactAmplitude left) ∧
            ElasticSWave.ElasticUnitaryAt right.momentum (resummedTwoContactAmplitude right)

def LeadingSourceTermAt (readout : PionlessContactExpansionReadout) : Prop :=
  0 < readout.mass ∧ 0 < readout.momentum ∧ readout.bubbleDenominator ≠ 0 ∧
    readout.leadingAmplitude = -(readout.leadingCoupling : Complex) / readout.bubbleDenominator

theorem single_insertion_control_realizes_source_formula :
    singleInsertionControl.EquationThirteenAt := by
  rw [equation_thirteen_iff_source_terms]
  norm_num [singleInsertionControl, bubbleDenominator,
    scaledLeadingCoupling, ElasticSWave.contactDenominator,
    Real.pi_pos, Real.pi_ne_zero, Complex.div_re, Complex.div_im,
    Complex.normSq_apply, Complex.ext_iff, pow_two, Complex.mul_re, Complex.mul_im]

theorem other_subtraction_scale_retains_source_amplitudes :
    otherSubtractionScaleControl.EquationThirteenAt := by
  rw [equation_thirteen_iff_source_terms]
  norm_num [otherSubtractionScaleControl, singleInsertionControl,
    bubbleDenominator, scaledLeadingCoupling, ElasticSWave.contactDenominator,
    Real.pi_pos, Real.pi_ne_zero, Complex.div_re, Complex.div_im,
    Complex.normSq_apply, Complex.ext_iff, pow_two, Complex.mul_re, Complex.mul_im]

theorem exact_unitarity_does_not_make_two_contact_resummation_scale_independent :
    TwoTermScaleIndependentWithUnitaryResummationsAt singleInsertionControl otherSubtractionScaleControl ∧
      resummedTwoContactAmplitude singleInsertionControl ≠
        resummedTwoContactAmplitude otherSubtractionScaleControl := by
  constructor
  · refine ⟨single_insertion_control_realizes_source_formula,
      other_subtraction_scale_retains_source_amplitudes,
      by norm_num [singleInsertionControl, otherSubtractionScaleControl], rfl, rfl, ?_, ?_⟩
    · exact ElasticSWave.real_contact_amplitude_is_elastic_unitary _ _ _
        (ElasticSWave.contact_denominator_ne_zero_of_positive_momentum _ _ _
          (by norm_num [singleInsertionControl]))
    · exact ElasticSWave.real_contact_amplitude_is_elastic_unitary _ _ _
        (ElasticSWave.contact_denominator_ne_zero_of_positive_momentum _ _ _
          (by norm_num [otherSubtractionScaleControl, singleInsertionControl]))
  · intro same
    have realPart := congrArg Complex.re same
    norm_num [resummedTwoContactAmplitude, otherSubtractionScaleControl, singleInsertionControl,
      scaledLeadingCoupling, scaledInsertion, ElasticSWave.contactAmplitude,
      ElasticSWave.contactDenominator, Real.pi_ne_zero,
      Complex.div_re, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] at realPart

theorem leading_source_term_does_not_supply_derivative_insertion :
    LeadingSourceTermAt missingInsertionControl ∧ ¬missingInsertionControl.EquationThirteenAt := by
  constructor
  · norm_num [LeadingSourceTermAt, missingInsertionControl, singleInsertionControl,
      bubbleDenominator, scaledLeadingCoupling, ElasticSWave.contactDenominator,
      Real.pi_pos, Real.pi_ne_zero, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, Complex.ext_iff, pow_two, Complex.mul_re, Complex.mul_im]
  · intro formula
    have source := equation_thirteen_iff_source_terms missingInsertionControl |>.mp formula
    have insertion := congrArg Complex.im source.2.2.2.2
    norm_num [missingInsertionControl, singleInsertionControl,
      bubbleDenominator, scaledLeadingCoupling, ElasticSWave.contactDenominator,
      Real.pi_ne_zero, Complex.div_im, Complex.normSq_apply, pow_two,
      Complex.mul_re, Complex.mul_im] at insertion

theorem source_single_insertion_is_not_an_exactly_unitary_truncation :
    singleInsertionControl.EquationThirteenAt ∧
      ¬ElasticSWave.ElasticUnitaryAt singleInsertionControl.momentum
        (singleInsertionControl.leadingReducedAmplitude + singleInsertionControl.correctionReducedAmplitude) := by
  refine ⟨single_insertion_control_realizes_source_formula, ?_⟩
  have firstOrder := singleInsertionControl.equation_thirteen_realizes_perturbative_elastic_unitarity
    single_insertion_control_realizes_source_formula (by norm_num [singleInsertionControl])
  have nonzero : singleInsertionControl.correctionReducedAmplitude ≠ 0 := by
    norm_num [correctionReducedAmplitude, singleInsertionControl, Real.pi_ne_zero,
      Complex.ext_iff]
  simpa using ElasticSWave.nonzero_first_order_truncation_is_not_exactly_unitary
    singleInsertionControl.momentum 1 singleInsertionControl.leadingReducedAmplitude
    singleInsertionControl.correctionReducedAmplitude (by norm_num [singleInsertionControl])
    (by norm_num) nonzero
    ((ElasticSWave.elastic_unitarity_iff_optical_theorem _ _
      (by norm_num [singleInsertionControl])).mp firstOrder.1) firstOrder.2

end Countermodels

end

end PionlessContactExpansionReadout

namespace ContactPowerCounting

/-- Interpretation of the existing treatment API through order p^0.
A contact's contribution grade is the order of its vertex C_(2n) p^(2n),
not every order of a chain containing it. The latter would assign C0 both
grades -1 and 0 when it dresses C2 and confuse an interaction with a graph.
Retention instead asks whether a chain containing the contact is required
at the requested order, restricted to q <= 0.
No interpretation of higher-order API labels is required: all higher contacts
still occur in the chain test and are excluded at this retained order by
enhanced counting. Resummed means unbounded
required occurrences, while perturbative means a finite insertion bound.
These are order-completeness meanings, not numerical convergence, actual
evaluation of a sum, or error control. Order comparison and physical
suppression in the broader API are deliberately not asserted here. -/
def InterpretsContactCountingAt
    {Term : Type uTerm} {Order : Type uOrder} {Regime : Type uRegime}
    (context : EffectiveTheory.PowerCountingContext Term Order Regime)
    (contact : Nat -> Term) (order : Int -> Order) (regime : Regime)
    (couplingOrder : Nat -> Int) (loopOrder : Int) : Prop :=
  (∀ n q (_ : q <= 0), context.contributesAt (contact n) regime (order q) ↔
    couplingOrder n + 2 * (n : Int) = q) ∧
  (∀ n q (_ : q <= 0), context.retainedThrough (contact n) (order q) ↔
    ∃ vertices : List Nat, vertices ≠ [] ∧ n ∈ vertices ∧
      momentumOrder couplingOrder loopOrder vertices <= q) ∧
  (∀ n, context.resummedAt (contact n) regime ↔
    ∀ bound : Nat, ∃ vertices : List Nat, vertices ≠ [] ∧
      momentumOrder couplingOrder loopOrder vertices <= 0 ∧
        bound < vertices.count n) ∧
  (∀ n, context.perturbativeAt (contact n) regime ↔
    ∃ bound : Nat, ∀ vertices : List Nat, vertices ≠ [] ->
      momentumOrder couplingOrder loopOrder vertices <= 0 ->
        vertices.count n <= bound)

/-- The shared treatment claims follow from actual insertion bounds. Only
the two retained contacts have fixed assigned orders; higher vertices need
only lie beyond order zero. The exact sector characterization proves these
are necessary and sufficient. Numerical scaling, convergence and remainder
control are not inferred from this diagram-order interpretation. -/
theorem diagram_interpretation_derives_mixed_treatments
    {Term : Type _} {Order : Type _} {Regime : Type _}
    (context : EffectiveTheory.PowerCountingContext Term Order Regime)
    (contact : Nat -> Term) (order : Int -> Order) (regime : Regime)
    (couplingOrder : Nat -> Int) (loopOrder : Int)
    (contactOrders : couplingOrder 0 = -1 ∧ couplingOrder 1 = -2 ∧
      (forall n, 2 <= n -> 1 <= couplingOrder n + 2 * (n : Int)))
    (loopScaling : loopOrder = 1)
    (interpretation : InterpretsContactCountingAt context contact order regime
      couplingOrder loopOrder) :
    context.contributesAt (contact 0) regime (order (-1)) ∧
      context.retainedThrough (contact 0) (order (-1)) ∧
      context.retainedThrough (contact 0) (order 0) ∧
      context.resummedAt (contact 0) regime ∧
      ¬context.perturbativeAt (contact 0) regime ∧
      context.contributesAt (contact 1) regime (order 0) ∧
      context.retainedThrough (contact 1) (order 0) ∧
      context.perturbativeAt (contact 1) regime := by
  have sector := minimal_orders_select_leading_bubbles_and_one_derivative_insertion
    couplingOrder loopOrder contactOrders.1 contactOrders.2.1 contactOrders.2.2 loopScaling
  have unbounded (bound : Nat) : ∃ vertices : List Nat, vertices ≠ [] ∧
      momentumOrder couplingOrder loopOrder vertices <= 0 ∧ bound < vertices.count 0 := by
    obtain ⟨vertices, nonempty, retained, exceeds⟩ :=
      leading_contact_occurrences_unbounded_through_first_correction bound
    exact ⟨vertices, nonempty, (sector.2 vertices nonempty).mpr
      ((through_first_correction_iff_leading_or_single_insertion vertices nonempty).mp retained),
      exceeds⟩
  have bounded (vertices : List Nat) (nonempty : vertices ≠ [])
      (retained : momentumOrder couplingOrder loopOrder vertices <= 0) :
      vertices.count 1 <= 1 :=
    derivative_contact_occurrences_bounded_through_first_correction 1 (by decide)
      vertices nonempty
      ((through_first_correction_iff_leading_or_single_insertion vertices nonempty).mpr
        ((sector.2 vertices nonempty).mp retained))
  refine ⟨(interpretation.1 0 (-1) (by omega)).mpr ?_,
    (interpretation.2.1 0 (-1) (by omega)).mpr ?_,
    (interpretation.2.1 0 0 le_rfl).mpr ?_, (interpretation.2.2.1 0).mpr
      unbounded, ?_,
    (interpretation.1 1 0 le_rfl).mpr ?_, (interpretation.2.1 1 0 le_rfl).mpr ?_,
    (interpretation.2.2.2 1).mpr ?_⟩
  · simpa using contactOrders.1
  · exact ⟨[0], by simp, by simp, by norm_num [momentumOrder, contactOrders.1]⟩
  · exact ⟨[0], by simp, by simp, by norm_num [momentumOrder, contactOrders.1]⟩
  · intro perturbative
    obtain ⟨bound, finite⟩ := (interpretation.2.2.2 0).mp perturbative
    obtain ⟨vertices, nonempty, retained, exceeds⟩ :=
      unbounded bound
    exact (not_lt_of_ge (finite vertices nonempty retained)) exceeds
  · norm_num [contactOrders.2.1]
  · exact ⟨[1], by simp, by simp, by norm_num [momentumOrder, contactOrders.2.1]⟩
  · exact ⟨1, bounded⟩

end ContactPowerCounting

structure NuclearScatteringFramework
    (Channel : Type uChannel)
    (Scale : Type uScale)
    (Momentum : Type uMomentum)
    (Coupling : Type uCoupling)
    (Term : Type uTerm)
    (Order : Type uOrder)
    (Regime : Type uRegime)
    (Fit : Type uFit) where
  singletChannel : Channel
  coupledChannel : Channel
  c0 : Coupling
  c2 : Coupling
  d2 : Coupling
  leadingContact : Term
  firstCorrection : Term
  quarkMassContact : Term
  onePionExchange : Term
  leadingOrder : Order
  subleadingOrder : Order
  regimeOf : Channel → Scale → Momentum → Regime
  powerCounting : EffectiveTheory.PowerCountingContext Term Order Regime

  AmplitudeValue : Type
  CouplingValue : Type
  pionlessContactPolynomialValueAt : Channel -> Scale -> Momentum -> Complex
  pionlessPDSLoopValueAt : Nat -> Channel -> Scale -> Momentum -> Complex
  pionlessPDSAmplitudeValueAt : Channel -> Scale -> Momentum -> Complex
  formulaOnShellEnergyFamilyRepresentsAt :
    (Momentum -> Real) -> Prop
  formulaContactPolynomialRepresentsAt :
    (Channel -> Scale -> Momentum -> Complex) -> Prop
  pionInclusiveCouplingValueAt : Coupling → Scale → CouplingValue
  pionlessCouplingValueAt : Channel → Coupling → Real → Real
  pionAxialCouplingValue : Real
  pionDecayConstantValue : Real
  pionInclusiveC0 : Real -> Real
  pionInclusiveC2 : Real -> Real
  pionInclusiveD2 : Real -> Real
  subtractionScaleValueAt : Scale → Real
  nucleonMassValue : Real
  couplingValueAsReal : CouplingValue → Real
  momentumValue : Momentum → Real
  scatteringLength : Channel → Real
  effectiveRange : Channel → Real
  momentumTimesPhaseShiftCotangentValueAt :
    Channel → Momentum → Real
  lowMomentumEffectiveRangeExpansionAt :
    Channel → Momentum → Prop
  fullAmplitudeValueAt :
    Channel → Scale → Momentum → AmplitudeValue
  physicalAmplitudeValue : Channel → Momentum → AmplitudeValue
  /-- Nominal complex value of graph IV in printed equation (15), author-TeX label 17. -/
  subleadingPionLoopValueAt :
    Channel → Scale → Momentum → Complex
  /-- Nominal complex value of graph V, separate from formal coefficients. -/
  subleadingPionMassInsertionValueAt :
    Channel → Scale → Momentum → Complex
  pionMassValue : Real
  truncatedAmplitudeValueWithTermAt :
    Term → Channel → Scale → Momentum → AmplitudeValue
  truncatedAmplitudeValueWithoutTermAt :
    Term → Channel → Scale → Momentum → AmplitudeValue
  amplitudeExpansionCoefficient : AmplitudeValue → Nat → Complex

  formulaCoupledAmplitudeValueAt :
    Channel -> Momentum -> CoupledAmplitudeComponent -> Order -> Complex
  formulaCoupledPhaseObservableValueAt :
    Channel -> Momentum -> CoupledObservable -> Order -> Real
  /-- Availability at one common formal phase degree. This is epistemic
  input, not a claim of nonzero value or independently certified accuracy. -/
  coupledPhaseCoefficientAvailable :
    Channel → CoupledObservable → Nat → Prop
  analyticCoupledAmplitudeFormulaProvided :
    Channel → CoupledAmplitudeComponent → Order → Prop
  fitUsesCoupledObservable :
    Fit → Channel → CoupledObservable → Prop
  requiresAdditionalFitParameterAt :
    Fit → Channel → CoupledObservable → Nat → Prop

  pionlessMomentum : Momentum → Prop
  pionScaleMomentum : Momentum → Prop
  naturalScatteringLength : Channel → Prop
  largeScatteringLength : Channel → Prop
  nearThresholdState : Channel → Prop
  pdsSubtractionAt : Scale → Prop
  pionlessScaleComparisonFactor : Real
  pionlessContactOrderAt : Channel → Scale → Momentum → Nat → Int
  pionlessBubbleLoopOrderAt : Scale → Momentum → Int

  physicalAmplitudeRequiredScaleIndependent : Channel → Momentum → Prop

  ordinaryMSCountingValid : Channel → Momentum → Prop
  momentumSmallComparedWithShortRangeScale :
    Channel → Momentum → Prop
  momentumSmallComparedWithInverseScatteringLength :
    Channel → Momentum → Prop
  pionlessLeadingAmplitudeValueAt : Channel → Scale → Momentum → Complex
  pionlessDerivativeInsertionAmplitudeValueAt : Channel → Scale → Momentum → Complex

  /-- Radiation-pion contribution, with coefficient index n representing
  formal momentum power n-1. Its physical graph identification is external. -/
  radiationPionAmplitudeCoefficientAt : Channel → Scale → Momentum → Nat → Complex

  fitUsesNijmegenPhaseShifts : Fit → Channel → Prop
  fitOptimizedThroughTwoHundredMeV : Fit → Prop
  leadingCouplingNearLargeLengthValue : Fit → Prop
  derivativeCouplingHasExpectedSize : Fit → Prop
  singletFitLeadingC0 : Fit -> Real -> Real
  singletFitFirstC0 : Fit -> Real -> Real
  singletFitC2 : Fit -> Real -> Real
  singletFitD2 : Fit -> Real -> Real
  phaseShiftAgreementGood : Fit → Channel → Prop
  fitSuggestsExpansionValid : Fit → Channel → Prop
  subleadingLeadingRatioAtLeastHalfAboveHundredMeV :
    Fit → Channel → Prop
  neglectedQuadraticTermsControlledAboveHundredMeV :
    Fit → Channel → Prop

  coupledPowerCountingAnalogous : Channel → Prop

namespace NuclearScatteringFramework

variable
  {Channel : Type uChannel}
  {Scale : Type uScale}
  {Momentum : Type uMomentum}
  {Coupling : Type uCoupling}
  {Term : Type uTerm}
  {Order : Type uOrder}
  {Regime : Type uRegime}
  {Fit : Type uFit}

/-- Radiation pions contribute neither retained grade. The source excludes
them from the leading bubble sum and from the first correction. This is
not the assertion that their entire amplitude vanishes. -/
def radiationPionsAbsentAtSubleadingOrder
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) : Prop :=
  ∀ scale n, n ≤ 1 -> framework.radiationPionAmplitudeCoefficientAt channel scale momentum n = 0

theorem radiation_absence_iff_zero_leading_and_first_coefficients
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    framework.radiationPionsAbsentAtSubleadingOrder channel momentum ↔
      ∀ scale, framework.radiationPionAmplitudeCoefficientAt channel scale momentum 0 = 0 ∧
        framework.radiationPionAmplitudeCoefficientAt channel scale momentum 1 = 0 := by
  constructor
  · exact fun absent scale => ⟨absent scale 0 (by omega), absent scale 1 (by omega)⟩
  · intro coefficients scale n retained
    have cases : n = 0 ∨ n = 1 := by omega
    rcases cases with rfl | rfl
    · exact (coefficients scale).1
    · exact (coefficients scale).2

/-- The nominal pion flow uses the same nucleon mass as the other paper
readouts. Its five other inputs remain independent data. This does not
identify nominal running couplings with formal expansion coefficients. -/
def pionInclusiveRetainedFlow
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit) : PionInclusiveRGFlow where
  mass := framework.nucleonMassValue
  axialCoupling := framework.pionAxialCouplingValue
  pionDecayConstant := framework.pionDecayConstantValue
  c0 := framework.pionInclusiveC0
  c2 := framework.pionInclusiveC2
  d2 := framework.pionInclusiveD2

/-- Equality of the entire former flow, not merely selected sample values.
Any property of a calibrated old flow is preserved by this reconstruction. -/
theorem pion_flow_eq_iff_calibrated_data
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (old : PionInclusiveRGFlow) :
    old = framework.pionInclusiveRetainedFlow ↔
      old.mass = framework.nucleonMassValue ∧
      old.axialCoupling = framework.pionAxialCouplingValue ∧
      old.pionDecayConstant = framework.pionDecayConstantValue ∧
      old.c0 = framework.pionInclusiveC0 ∧
      old.c2 = framework.pionInclusiveC2 ∧
      old.d2 = framework.pionInclusiveD2 := by
  rcases old with ⟨mass, axial, decay, c, r, d⟩
  simp only [pionInclusiveRetainedFlow, PionInclusiveRGFlow.mk.injEq]

/-- Equality of every formal amplitude coefficient through the selected
index. Index zero denotes p^-1 and index one denotes p^0 in the pion
expansion. This does not compare evaluated amplitudes or bound the tail. -/
def amplitudesAgreeThrough
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (left right : framework.AmplitudeValue) (degree : Nat) : Prop :=
  ∀ n, n <= degree ->
    framework.amplitudeExpansionCoefficient left n =
      framework.amplitudeExpansionCoefficient right n

/-- Total center-of-mass energy in the selected leading nonrelativistic
model, not the energy of one nucleon. Positive mass and physical
identification are separate requirements of the formula contracts. -/
noncomputable def pionlessOnShellEnergyValueAt
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (momentum : Momentum) : Real :=
  framework.momentumValue momentum ^ 2 / framework.nucleonMassValue

/-- The source uses one M, mu and p in the interaction, loop and bubble
amplitude (author TeX equations (1)-(5)). These are selected from the same
framework, not copied into a second freely chosen readout. The on-shell
energy is derived from M and p. The interaction polynomial, evaluated loop
and amplitude remain explicit data; their physical interpretation and
calculation are not established here. -/
noncomputable def pionlessPDSFormulaReadout
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit) :
    PionlessPDSFormulaReadout Channel Scale Momentum where
  nucleonMassValue := framework.nucleonMassValue
  subtractionScaleValueAt := framework.subtractionScaleValueAt
  momentumValueAt := framework.momentumValue
  centerOfMassEnergyValueAt := framework.pionlessOnShellEnergyValueAt
  contactPolynomialValueAt := framework.pionlessContactPolynomialValueAt
  pdsLoopValueAt := framework.pionlessPDSLoopValueAt
  pdsAmplitudeValueAt := framework.pionlessPDSAmplitudeValueAt

theorem generated_pds_readout_has_nonrelativistic_shell
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (mass : framework.nucleonMassValue ≠ 0) :
    framework.pionlessPDSFormulaReadout.OnShellEnergyAt := by
  apply (PionlessPDSFormulaReadout.on_shell_energy_iff_nonrelativistic_dispersion
    framework.pionlessPDSFormulaReadout mass).mpr
  rfl

/-- Complete readout preservation on the already selected nonrelativistic
shell. The independent old energy family is replaced, not its physical
interpretation, loop values, contact interaction or amplitude. Equality
transports every formula claim, including all loop powers. -/
theorem pds_readout_eq_generated_iff_kinematics_and_shell
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (old : PionlessPDSFormulaReadout Channel Scale Momentum)
    (massNonzero : framework.nucleonMassValue ≠ 0)
    (interaction : old.contactPolynomialValueAt = framework.pionlessContactPolynomialValueAt)
    (loop : old.pdsLoopValueAt = framework.pionlessPDSLoopValueAt)
    (amplitude : old.pdsAmplitudeValueAt = framework.pionlessPDSAmplitudeValueAt) :
    old = framework.pionlessPDSFormulaReadout ↔
      old.nucleonMassValue = framework.nucleonMassValue ∧
        old.subtractionScaleValueAt = framework.subtractionScaleValueAt ∧
        old.momentumValueAt = framework.momentumValue ∧ old.OnShellEnergyAt := by
  constructor
  · intro same
    rw [same]
    exact ⟨rfl, rfl, rfl, framework.generated_pds_readout_has_nonrelativistic_shell massNonzero⟩
  · rintro ⟨mass, scale, momentum, shell⟩
    have oldMassNonzero : old.nucleonMassValue ≠ 0 := by simpa [mass] using massNonzero
    have energy := (old.on_shell_energy_iff_nonrelativistic_dispersion oldMassNonzero).mp shell
    have alignedEnergy : old.centerOfMassEnergyValueAt = framework.pionlessOnShellEnergyValueAt := by
      rw [energy, momentum, mass]
      rfl
    cases old
    simp_all [pionlessPDSFormulaReadout]

/-- C0 uses index zero of the same order family used for derivative contacts.
The values are assigned counting data, not numerical bounds on couplings. -/
def pionlessLeadingContactOrderAt
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Int :=
  framework.pionlessContactOrderAt channel scale momentum 0

/-- The selected loop has assigned soft order one. Its dependence on the
subtraction scale must not be replaced by a momentum-only validity flag. -/
def loopHasOrderMomentum
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (scale : Scale) (momentum : Momentum) : Prop :=
  framework.pionlessBubbleLoopOrderAt scale momentum = 1

/-- The source's enhanced assigned coupling orders for every contact. This
is an explicit physical input, not a consequence of large scattering length
alone, nor a lower bound, convergence claim, or estimate of omitted terms. -/
def couplingScalingEstablished
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  forall n, framework.pionlessContactOrderAt channel scale momentum n = -((n : Int) + 1)

/-- A fixed multiplicative window realizes the source's choice mu ~ p
(author TeX before label 14). The same dimensionless factor applies to all
selected scale/momentum pairs; choosing a new factor at each pair would not
control a family of scales. Positive momentum and c >= 1 imply positive mu.
This finite-window interpretation does not supply contact orders, exclude
the contact pole, or control the omitted EFT terms. -/
def scaleComparableToMomentum
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (scale : Scale) (momentum : Momentum) : Prop :=
  1 <= framework.pionlessScaleComparisonFactor ∧
    0 < framework.momentumValue momentum ∧
    framework.momentumValue momentum <=
      framework.pionlessScaleComparisonFactor * framework.subtractionScaleValueAt scale ∧
    framework.subtractionScaleValueAt scale <=
      framework.pionlessScaleComparisonFactor * framework.momentumValue momentum

/-- In this PDS parametrization, the source identifies MS with mu=0
(author TeX after label 11). It is not a second independent scheme flag. -/
def minimalSubtractionAt
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (scale : Scale) : Prop :=
  framework.subtractionScaleValueAt scale = 0

/-- The scale choice is precisely a bounded dimensionless ratio, with a
single factor fixed in the framework rather than quantified after p and mu. -/
theorem scale_comparison_iff_fixed_ratio_bounds
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (scale : Scale) (momentum : Momentum) :
    framework.scaleComparableToMomentum scale momentum ↔
      1 <= framework.pionlessScaleComparisonFactor ∧
        0 < framework.momentumValue momentum ∧
        1 / framework.pionlessScaleComparisonFactor <=
          framework.subtractionScaleValueAt scale / framework.momentumValue momentum ∧
        framework.subtractionScaleValueAt scale / framework.momentumValue momentum <=
          framework.pionlessScaleComparisonFactor := by
  constructor
  · rintro ⟨factor, positive, lower, upper⟩
    have factorPositive : 0 < framework.pionlessScaleComparisonFactor := by linarith
    refine ⟨factor, positive, ?_, (div_le_iff₀ positive).2 upper⟩
    exact (div_le_div_iff₀ factorPositive positive).2 (by
      simpa only [one_mul, mul_comm] using lower)
  · rintro ⟨factor, positive, lower, upper⟩
    have factorPositive : 0 < framework.pionlessScaleComparisonFactor := by linarith
    refine ⟨factor, positive, ?_, (div_le_iff₀ positive).1 upper⟩
    simpa only [one_mul, mul_comm] using
      (div_le_div_iff₀ factorPositive positive).1 lower

theorem scale_comparison_excludes_minimal_subtraction
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (scale : Scale) (momentum : Momentum)
    (comparable : framework.scaleComparableToMomentum scale momentum) :
    ¬framework.minimalSubtractionAt scale := by
  intro minimal
  have lower := comparable.2.2.1
  change framework.subtractionScaleValueAt scale = 0 at minimal
  rw [minimal, mul_zero] at lower
  exact (not_le_of_gt comparable.2.1) lower

/-- The ordinary-MS validity domain excludes an actual momentum in the
selected pionless domain. This is a domain statement, not an independent
flag attached to an arbitrarily selected momentum. -/
def minimalSubtractionRangeRestricted
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) : Prop :=
  exists momentum, framework.pionlessMomentum momentum /\
    Not (framework.ordinaryMSCountingValid channel momentum)

/-- No finite loop cutoff contains every leading C0 chain at this selected
channel, subtraction scale and momentum. The exponents are assigned counting
data; identifying them with actual scaling is a separate physical input.
This is not a convergence or truncation-error claim. -/
def bubbleChainRequired
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  forall cutoff : Nat, exists loops : Nat, cutoff < loops ∧
    ContactPowerCounting.momentumOrder
      (fun _ => framework.pionlessLeadingContactOrderAt channel scale momentum)
      (framework.pionlessBubbleLoopOrderAt scale momentum)
      (List.replicate (loops + 1) 0) = -1

/-- The paper adapter uses the same two exposed exponents as the concrete
chain argument, rather than an independently assignable resummation flag. -/
theorem bubble_chain_required_iff_source_orders
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    framework.bubbleChainRequired channel scale momentum ↔
      (framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
        framework.pionlessBubbleLoopOrderAt scale momentum = 1) :=
  ContactPowerCounting.unbounded_leading_bubbles_iff_source_orders _ _

/-- One set of assigned exponents determines both the required bubble sector
and the derivative insertions retained through the first correction.
The two source routes cannot choose their leading-contact orders separately. -/
theorem enhanced_scaling_selects_the_resummed_sector
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (couplingScaling : framework.couplingScalingEstablished channel scale momentum)
    (loopScaling : framework.loopHasOrderMomentum scale momentum) :
    framework.bubbleChainRequired channel scale momentum ∧
      (forall vertices : List Nat, vertices ≠ [] ->
        (ContactPowerCounting.momentumOrder
          (framework.pionlessContactOrderAt channel scale momentum)
          (framework.pionlessBubbleLoopOrderAt scale momentum) vertices <= 0 ↔
          vertices = List.replicate vertices.length 0 ∨
            exists left right : Nat,
              vertices = List.replicate left 0 ++ [1] ++ List.replicate right 0)) := by
  refine ⟨(framework.bubble_chain_required_iff_source_orders channel scale momentum).mpr
    ⟨?_, loopScaling⟩, ?_⟩
  · simpa only [pionlessLeadingContactOrderAt, Nat.cast_zero, zero_add] using couplingScaling 0
  · exact (ContactPowerCounting.enhanced_counting_requires_all_leading_bubbles_and_only_one_first_correction
      _ _ couplingScaling loopScaling).2

/-- Select the actual mass, momentum, scale, C0, C2, and two pionless terms.
The later pion-inclusive subleading amplitude is a distinct object. -/
def pionlessContactExpansionReadoutAt
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    PionlessContactExpansionReadout where
  mass := framework.nucleonMassValue
  momentum := framework.momentumValue momentum
  subtractionScale := framework.subtractionScaleValueAt scale
  leadingCoupling := framework.pionlessCouplingValueAt channel framework.c0 (framework.subtractionScaleValueAt scale)
  derivativeCoupling := framework.pionlessCouplingValueAt channel framework.c2 (framework.subtractionScaleValueAt scale)
  leadingAmplitude := framework.pionlessLeadingAmplitudeValueAt channel scale momentum
  derivativeInsertionAmplitude := framework.pionlessDerivativeInsertionAmplitudeValueAt channel scale momentum

/-- Actual first two pionless terms of the source expansion, rather than an
independently assignable expansion label. Order assignments remain in
KSWMixedExpansionAt; no infinite-series convergence or exact truncation is asserted. -/
def amplitudeHasKSWExpansion
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  (framework.pionlessContactExpansionReadoutAt channel scale momentum).EquationThirteenAt

theorem source_mixed_expansion_has_perturbative_elastic_unitarity
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (expansion : framework.amplitudeHasKSWExpansion channel scale momentum)
    (positive : 0 < framework.momentumValue momentum) :
    let readout := framework.pionlessContactExpansionReadoutAt channel scale momentum
    PhysicsLogic.Framework.ElasticSWave.ElasticUnitaryAt
        readout.momentum readout.leadingReducedAmplitude ∧
      PhysicsLogic.Framework.ElasticSWave.LinearizedOpticalTheoremAt readout.momentum
        readout.leadingReducedAmplitude readout.correctionReducedAmplitude :=
  PionlessContactExpansionReadout.equation_thirteen_realizes_perturbative_elastic_unitarity
    (framework.pionlessContactExpansionReadoutAt channel scale momentum) expansion positive

/--
The mass, subtraction scale and momentum are the existing selected values
by construction, not independent data with equality obligations. The two
remaining interpretation obligations concern the energy and contact
interaction. The loop and PDS amplitude are the concrete complex-valued
readouts, without abstract mirrors.
Numerical agreement does not discharge the remaining
physical identifications or establish applicability to a nuclear system.
-/
def PionlessPDSFormulaReadoutRepresentsSelectedPhysicsAt
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit) : Prop :=
  framework.formulaOnShellEnergyFamilyRepresentsAt
      framework.pionlessPDSFormulaReadout.centerOfMassEnergyValueAt /\
    framework.formulaContactPolynomialRepresentsAt
      framework.pionlessPDSFormulaReadout.contactPolynomialValueAt

def EquationFivePDSLoopFormulaAt
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit) : Prop :=
  framework.PionlessPDSFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.pionlessPDSFormulaReadout.EquationFivePDSLoopAt

def EquationSixPDSAmplitudeFormulaAt
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit) : Prop :=
  framework.PionlessPDSFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.pionlessPDSFormulaReadout.EquationSixPDSAmplitudeAt

/-- Printed source equations (5)-(7), with an actual scalar S-matrix. The inverse
amplitude is used only away from a zero of the contact polynomial. -/
def amplitudeConsistentWithUnitarity
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  let readout := framework.pionlessPDSFormulaReadout
  framework.EquationSixPDSAmplitudeFormulaAt ∧
    readout.ElasticContactDomainAt channel scale momentum ∧
      Complex.normSq (readout.elasticSMatrixValueAt channel scale momentum) = 1 ∧
        (readout.scaledContactValueAt channel scale momentum ≠ 0 →
          framework.momentumTimesPhaseShiftCotangentValueAt channel momentum =
            readout.contactEffectiveRangeValueAt channel scale momentum)

/-- The exact residual is determined by the observable and the two selected
coefficients. Defining it supplies no smallness, threshold matching or error
bound (author TeX labels 8-9). -/
noncomputable def effectiveRangeExpansionRemainderAt
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) : Real :=
  framework.momentumTimesPhaseShiftCotangentValueAt channel momentum -
    (-(framework.scatteringLength channel)⁻¹ +
      (1 / 2 : Real) * framework.effectiveRange channel *
        framework.momentumValue momentum ^ 2)

/-- Exact reconstruction, including the residual, not a two-term
approximation or a physical matching assertion. -/
noncomputable def effectiveRangeExpansionValueAt
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) : Real :=
  -(framework.scatteringLength channel)⁻¹ +
    (1 / 2 : Real) * framework.effectiveRange channel *
      framework.momentumValue momentum ^ 2 +
    framework.effectiveRangeExpansionRemainderAt channel momentum

open Filter in
/-- The actual threshold coefficients of the selected observable. A sampling
family realizes positive momenta near zero; the error condition applies to
every sufficiently small momentum in the selected physical domain, not only
one chosen family. The finite-length chart requires a nonzero scattering
length; the standalone inverse-length model separately allows the unitary
limit. The uniform radius is selected after the tolerance and before the
momentum. No value at zero, analyticity, quartic bound or error
estimate at a fixed prediction momentum is asserted.

This corrects the former free-remainder identity, which alone did not
identify either coefficient. It is not equivalent to that weaker input. -/
def effectiveRangeDataMatched
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) : Prop :=
  framework.scatteringLength channel ≠ 0 ∧
  (∃ sample : Real -> Momentum,
    ∀ᶠ p in PhysicsLogic.Framework.EffectiveRangeExpansion.approach,
      framework.momentumValue (sample p) = p ∧
        framework.lowMomentumEffectiveRangeExpansionAt channel (sample p)) ∧
  ∀ tolerance : Real, 0 < tolerance ->
    ∃ radius : Real, 0 < radius ∧
      ∀ momentum, framework.lowMomentumEffectiveRangeExpansionAt channel momentum ->
        0 < framework.momentumValue momentum ->
        framework.momentumValue momentum < radius ->
        |(framework.momentumTimesPhaseShiftCotangentValueAt channel momentum -
            (-(framework.scatteringLength channel)⁻¹)) /
              framework.momentumValue momentum ^ 2 - framework.effectiveRange channel / 2| < tolerance

theorem effective_range_remainder_reconstructs_observable
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    framework.momentumTimesPhaseShiftCotangentValueAt channel momentum =
      framework.effectiveRangeExpansionValueAt channel momentum := by
  unfold effectiveRangeExpansionValueAt effectiveRangeExpansionRemainderAt
  ring

open Filter in
/-- Eliminating a separately chosen residual preserves the entire uniform
threshold condition exactly, when that residual reconstructs the observable
on the physical domain. No equality is asserted outside that domain. The
uniform small-residual condition is essential; the identity alone does not
calibrate the two coefficients. -/
theorem effective_range_matching_iff_uniform_remainder
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (remainder : Momentum -> Real)
    (expansion : ∀ momentum,
      framework.lowMomentumEffectiveRangeExpansionAt channel momentum ->
      framework.momentumTimesPhaseShiftCotangentValueAt channel momentum =
        -(framework.scatteringLength channel)⁻¹ +
          framework.effectiveRange channel / 2 * framework.momentumValue momentum ^ 2 +
            remainder momentum) :
    framework.effectiveRangeDataMatched channel ↔
      framework.scatteringLength channel ≠ 0 ∧
      (∃ sample : Real -> Momentum,
        ∀ᶠ p in PhysicsLogic.Framework.EffectiveRangeExpansion.approach,
          framework.momentumValue (sample p) = p ∧
            framework.lowMomentumEffectiveRangeExpansionAt channel (sample p)) ∧
      ∀ tolerance : Real, 0 < tolerance ->
        ∃ radius : Real, 0 < radius ∧
          ∀ momentum, framework.lowMomentumEffectiveRangeExpansionAt channel momentum ->
            0 < framework.momentumValue momentum ->
            framework.momentumValue momentum < radius ->
            |remainder momentum / framework.momentumValue momentum ^ 2| < tolerance := by
  have normalized (momentum : Momentum)
      (physical : framework.lowMomentumEffectiveRangeExpansionAt channel momentum)
      (positive : 0 < framework.momentumValue momentum) :
      (framework.momentumTimesPhaseShiftCotangentValueAt channel momentum -
          (-(framework.scatteringLength channel)⁻¹)) /
            framework.momentumValue momentum ^ 2 - framework.effectiveRange channel / 2 =
        remainder momentum / framework.momentumValue momentum ^ 2 := by
    rw [expansion momentum physical]
    field_simp [ne_of_gt positive]
    ring
  constructor
  · rintro ⟨nonzero, domain, estimate⟩
    refine ⟨nonzero, domain, fun tolerance positive => ?_⟩
    obtain ⟨radius, radiusPositive, bound⟩ := estimate tolerance positive
    refine ⟨radius, radiusPositive, fun momentum physical momentumPositive small => ?_⟩
    simpa only [normalized momentum physical momentumPositive] using
      bound momentum physical momentumPositive small
  · rintro ⟨nonzero, domain, estimate⟩
    refine ⟨nonzero, domain, fun tolerance positive => ?_⟩
    obtain ⟨radius, radiusPositive, bound⟩ := estimate tolerance positive
    refine ⟨radius, radiusPositive, fun momentum physical momentumPositive small => ?_⟩
    simpa only [normalized momentum physical momentumPositive] using
      bound momentum physical momentumPositive small

open Filter in
/-- Matching identifies the coefficients on every admissible physical
sampling family. This is the input consumed by the actual RG/amplitude
argument; the residual reconstruction identity is not used as calibration. -/
theorem effective_range_matching_identifies_observable_coefficients
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (matching : framework.effectiveRangeDataMatched channel)
    (sample : Real -> Momentum)
    (domain : ∀ᶠ p in PhysicsLogic.Framework.EffectiveRangeExpansion.approach,
      framework.momentumValue (sample p) = p ∧
        framework.lowMomentumEffectiveRangeExpansionAt channel (sample p)) :
    PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients
      (fun p => framework.momentumTimesPhaseShiftCotangentValueAt channel (sample p))
      (-(framework.scatteringLength channel)⁻¹) (framework.effectiveRange channel / 2) := by
  apply Metric.tendsto_nhds.mpr
  intro tolerance positive
  obtain ⟨radius, radiusPositive, estimate⟩ := matching.2.2 tolerance positive
  filter_upwards [domain,
    PhysicsLogic.Framework.EffectiveRangeExpansion.every_positive_control_radius_contains_the_actual_approach
      radius radiusPositive] with p hp small
  simpa only [Real.dist_eq, hp.1] using
    estimate (sample p) hp.2 (by simpa only [hp.1] using small.1)
      (by simpa only [hp.1] using small.2)

open Filter in
/-- The derived residual retains the former sampled little-o obligation.
This follows from actual threshold matching; exact reconstruction by itself
would not imply this limit. -/
theorem effective_range_matching_controls_sampled_remainder
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (matching : framework.effectiveRangeDataMatched channel)
    (sample : Real -> Momentum)
    (domain : ∀ᶠ p in PhysicsLogic.Framework.EffectiveRangeExpansion.approach,
      framework.momentumValue (sample p) = p ∧
        framework.lowMomentumEffectiveRangeExpansionAt channel (sample p)) :
    Tendsto (fun p => framework.effectiveRangeExpansionRemainderAt channel (sample p) / p ^ 2)
      PhysicsLogic.Framework.EffectiveRangeExpansion.approach (nhds 0) := by
  have coefficients := framework.effective_range_matching_identifies_observable_coefficients
    channel matching sample domain
  have equal : (fun p =>
      (framework.momentumTimesPhaseShiftCotangentValueAt channel (sample p) -
        (-(framework.scatteringLength channel)⁻¹)) / p ^ 2 - framework.effectiveRange channel / 2)
        =ᶠ[PhysicsLogic.Framework.EffectiveRangeExpansion.approach]
      (fun p => framework.effectiveRangeExpansionRemainderAt channel (sample p) / p ^ 2) := by
    have positive : ∀ᶠ p in PhysicsLogic.Framework.EffectiveRangeExpansion.approach, 0 < p :=
      self_mem_nhdsWithin
    filter_upwards [domain, positive] with p hp hpos
    unfold effectiveRangeExpansionRemainderAt
    rw [hp.1]
    field_simp [ne_of_gt hpos]
    ring
  simpa using (coefficients.sub_const (framework.effectiveRange channel / 2)).congr' equal

theorem zero_momentum_effective_range_matching_retains_inverse_scattering_length
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (zeroMomentum : framework.momentumValue momentum = 0)
    (zeroRemainder :
      framework.effectiveRangeExpansionRemainderAt channel momentum = 0) :
    framework.momentumTimesPhaseShiftCotangentValueAt channel momentum =
      -(framework.scatteringLength channel)⁻¹ := by
  rw [framework.effective_range_remainder_reconstructs_observable channel momentum]
  unfold effectiveRangeExpansionValueAt
  rw [zeroMomentum, zeroRemainder]
  norm_num

/-- The zero-derivative PDS loop with the selected mass, scale and momentum.
It is derived from the imported all-power formula, not supplied as an
independent equality between two abstract loop values. -/
def pdsLoopIntegralObtained
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  framework.pionlessPDSFormulaReadout.pdsLoopValueAt 0 channel scale momentum =
    -((framework.nucleonMassValue / (4 * Real.pi) : Real) : Complex) *
      ((framework.subtractionScaleValueAt scale : Complex) +
        Complex.I * (framework.momentumValue momentum : Complex))

/-- The actual source quotient for the full pionless contact polynomial.
This is not the C0-only leading term, nor the later pion-inclusive amplitude.
The physical pole restriction belongs to pdsAmplitudeObtained below. -/
noncomputable def pdsAmplitudeFormulaValue
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Complex :=
  -framework.pionlessPDSFormulaReadout.contactPolynomialValueAt channel scale momentum /
    framework.pionlessPDSFormulaReadout.bubbleDenominatorValueAt channel scale momentum

def pdsAmplitudeObtained
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  framework.pionlessPDSFormulaReadout.bubbleDenominatorValueAt channel scale momentum ≠ 0 ∧
    framework.pionlessPDSFormulaReadout.pdsAmplitudeValueAt channel scale momentum =
      framework.pdsAmplitudeFormulaValue channel scale momentum

/-- The selected channel's real-scale coupling family, shared by its sampled
and continuous equation-(11) interfaces. Different channels need not share
couplings or effective-range data (source: equation (11) and Fig. 3). -/
noncomputable def pionlessRGFlow
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) : PionlessRGFlow :=
  ⟨framework.nucleonMassValue, (framework.scatteringLength channel)⁻¹,
    framework.effectiveRange channel, framework.pionlessCouplingValueAt channel framework.c0,
    framework.pionlessCouplingValueAt channel framework.c2⟩

/--
Author TeX equation (11): the leading pionless contact is fixed by the
scattering length and PDS subtraction scale. The denominator condition keeps
the displayed inverse away from its pole; the positive mass and nonzero
scattering length retain the physical domain used in the paper.
-/
noncomputable def equationElevenC0RunningValueAt
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) : Real :=
  (framework.pionlessRGFlow channel).c0Solution (framework.subtractionScaleValueAt scale)

/--
Author TeX equation (11): the first derivative contact carries the same PDS
pole squared and one factor of the effective range.
-/
noncomputable def equationElevenC2RunningValueAt
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) : Real :=
  (framework.pionlessRGFlow channel).c2Solution (framework.subtractionScaleValueAt scale)

/-- Kernel-checked literal readback of the consolidated sampled formulas. -/
theorem sampled_equation_eleven_formulas_unchanged
    {Channel : Type _} {Scale : Type _} {Momentum : Type _} {Coupling : Type _}
    {Term : Type _} {Order : Type _} {Regime : Type _} {Fit : Type _}
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) :
    framework.equationElevenC0RunningValueAt channel scale =
        (4 * Real.pi / framework.nucleonMassValue) *
          (1 / (-framework.subtractionScaleValueAt scale +
            (framework.scatteringLength channel)⁻¹)) ∧
      framework.equationElevenC2RunningValueAt channel scale =
        (2 * Real.pi / framework.nucleonMassValue) *
          (1 / (-framework.subtractionScaleValueAt scale +
            (framework.scatteringLength channel)⁻¹)) ^ 2 * framework.effectiveRange channel := by
  simp only [equationElevenC0RunningValueAt, equationElevenC2RunningValueAt,
    pionlessRGFlow, PionlessRGFlow.c0Solution, PionlessRGFlow.c2Solution, one_div,
    and_self]

/--
Equation (11) is retained as the actual `C₀(μ)` and `C₂(μ)` value family
at every non-pole subtraction scale, not merely as an opaque
selected-running-solution label. The observable-family contract below now
derives these formulas; applicability of that family remains imported physics.
-/
def equationElevenPionlessRunningValuesAt
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) : Prop :=
  framework.scatteringLength channel ≠ 0 ∧
    (framework.pionlessRGFlow channel).EquationElevenAt

open Filter in
/-- Contact calibration and its physical readout on a realized momentum
family. mu is held fixed while p approaches zero. The same sampled observable
is used for all mu; its ERE coefficients are supplied by the separate,
nonvacuous `effectiveRangeDataMatched` input, not a free remainder.
The normalized contact is the canonical -1/(K+mu), not a second freely
selected family. Its threshold coefficients identify the actual couplings;
the final clause identifies the physical contact readout with this function. Pionless
coupling samples are evaluations of the real functions, not additional data
identified with pion-inclusive couplings. No running-solution formula or beta equation occurs here.
The observable coefficient condition and nonzero scattering length reside
in `effectiveRangeDataMatched`. At each nonpole scale they also imply an
eventually nonzero contact denominator, so neither condition is duplicated
here. This contact-only contract must not substitute for observable matching.
No uniform EFT error or naturalness bound is asserted. -/
def PionlessObservableMatchingAt
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) : Prop :=
  (framework.pionlessRGFlow channel).PhysicalAt ∧
    ∃ sample : Real -> Momentum,
      (∀ᶠ p in PhysicsLogic.Framework.EffectiveRangeExpansion.approach,
        framework.momentumValue (sample p) = p ∧
          framework.lowMomentumEffectiveRangeExpansionAt channel (sample p)) ∧
      (∀ mu, (framework.pionlessRGFlow channel).NonpoleAt mu ->
        PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients
          (fun p => -1 / (framework.momentumTimesPhaseShiftCotangentValueAt channel (sample p) + mu))
          (framework.nucleonMassValue / (4 * Real.pi) *
            framework.pionlessCouplingValueAt channel framework.c0 mu)
          (framework.nucleonMassValue / (4 * Real.pi) *
            framework.pionlessCouplingValueAt channel framework.c2 mu)) ∧
      (∀ scale, (framework.pionlessRGFlow channel).NonpoleAt
          (framework.subtractionScaleValueAt scale) ->
        ∀ᶠ p in PhysicsLogic.Framework.EffectiveRangeExpansion.approach,
          -1 / (framework.momentumTimesPhaseShiftCotangentValueAt channel (sample p) +
            framework.subtractionScaleValueAt scale) =
            framework.pionlessPDSFormulaReadout.scaledContactValueAt channel scale (sample p))

open Filter in
/-- Under the separate observable matching input, exact elimination of the
former independently selected contact family and duplicate nonzero clauses.
The coefficient limit keeps the denominator nonzero near threshold at each
fixed nonpole scale. No uniform neighborhood, value at zero, or off-domain
contact equality is inferred. Without observable matching the reduced
contact-only contract is weaker, not equivalent. -/
theorem pionless_observable_matching_iff_contact_family
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit) (channel : Channel)
    (matching : framework.effectiveRangeDataMatched channel) :
    framework.PionlessObservableMatchingAt channel ↔
      (((framework.pionlessRGFlow channel).PhysicalAt ∧ framework.scatteringLength channel ≠ 0) ∧
        ∃ sample : Real -> Momentum, ∃ contact : Real -> Real -> Real,
          (∀ᶠ p in PhysicsLogic.Framework.EffectiveRangeExpansion.approach,
            framework.momentumValue (sample p) = p ∧
              framework.lowMomentumEffectiveRangeExpansionAt channel (sample p)) ∧
          (∀ mu, (framework.pionlessRGFlow channel).NonpoleAt mu ->
            PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients (contact mu)
              (framework.nucleonMassValue / (4 * Real.pi) *
                framework.pionlessCouplingValueAt channel framework.c0 mu)
              (framework.nucleonMassValue / (4 * Real.pi) *
                framework.pionlessCouplingValueAt channel framework.c2 mu) ∧
            ∀ᶠ p in PhysicsLogic.Framework.EffectiveRangeExpansion.approach,
              (framework.momentumTimesPhaseShiftCotangentValueAt channel (sample p) + mu) *
                contact mu p = -1) ∧
          (∀ scale, (framework.pionlessRGFlow channel).NonpoleAt
              (framework.subtractionScaleValueAt scale) ->
            ∀ᶠ p in PhysicsLogic.Framework.EffectiveRangeExpansion.approach,
              contact (framework.subtractionScaleValueAt scale) p =
                framework.pionlessPDSFormulaReadout.scaledContactValueAt channel scale (sample p))) := by
  constructor
  · rintro ⟨physical, sample, domain, couplings, readout⟩
    have observable := framework.effective_range_matching_identifies_observable_coefficients
      channel matching sample domain
    refine ⟨⟨physical, matching.1⟩, sample,
      (fun mu p => -1 / (framework.momentumTimesPhaseShiftCotangentValueAt channel (sample p) + mu)),
      domain, ?_, readout⟩
    intro mu nonpole
    have nonzeroLimit : -(framework.scatteringLength channel)⁻¹ + mu ≠ 0 := by
      change -mu + (framework.scatteringLength channel)⁻¹ ≠ 0 at nonpole
      intro zero
      apply nonpole
      linarith
    refine ⟨couplings mu nonpole, ?_⟩
    filter_upwards [(observable.constant_limit.add_const mu).eventually_ne nonzeroLimit]
      with p nonzero
    field_simp
  · rintro ⟨physical, sample, contact, domain, couplings, readout⟩
    have canonical (mu : Real) (nonpole : (framework.pionlessRGFlow channel).NonpoleAt mu) :=
      ContactMatching.inverse_amplitude_identity_fixes_contact_germ
        (fun p => framework.momentumTimesPhaseShiftCotangentValueAt channel (sample p))
        (contact mu) mu (couplings mu nonpole).2
    refine ⟨physical.1, sample, domain, ?_, ?_⟩
    · intro mu nonpole
      apply ((couplings mu nonpole).1).congr'
      filter_upwards [(canonical mu nonpole).2] with p equality
      rw [equality]
    · intro scale nonpole
      filter_upwards [(canonical (framework.subtractionScaleValueAt scale) nonpole).2,
        readout scale nonpole] with p canonicalEquality readoutEquality
      exact canonicalEquality.symm.trans readoutEquality

open Filter in
/-- The actual observable family now determines equation (11), instead of
assuming it as the output of the RG calculation. The imported obligations
are the ERE remainder, the contact coefficients and their physical readout. -/
theorem observable_matching_derives_running_values
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel)
    (matching : framework.effectiveRangeDataMatched channel)
    (families : framework.PionlessObservableMatchingAt channel) :
    framework.equationElevenPionlessRunningValuesAt channel := by
  obtain ⟨physical, sample, contact, domain, couplings, _readout⟩ :=
    (framework.pionless_observable_matching_iff_contact_family channel matching).mp families
  have observable := framework.effective_range_matching_identifies_observable_coefficients
    channel matching sample domain
  refine ⟨physical.2, ?_⟩
  exact (framework.pionlessRGFlow channel).observable_family_derives_equation_eleven
    (fun p => framework.momentumTimesPhaseShiftCotangentValueAt channel (sample p)) contact
    physical.1 observable (fun mu h => (couplings mu h).1) (fun mu h => (couplings mu h).2)

theorem equation_eleven_values_derive_real_beta_equations
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel)
    (values : framework.equationElevenPionlessRunningValuesAt channel)
    (mu : Real) (nonpole : (framework.pionlessRGFlow channel).NonpoleAt mu) :
    (framework.pionlessRGFlow channel).ExactBetaDerivativesAt mu :=
  (framework.pionlessRGFlow channel).equation_eleven_derives_actual_beta_derivatives
    values.2 mu nonpole

/-- The actual observable/contact family fixes the two pionless source terms.
The coefficient matches are derived from that family, not independently
supplied. The displayed graph calculation and range naturalness remain
inputs. These two terms agree at every other nonpole scale at which the same
graph formula holds; no full-amplitude invariance or physical remainder bound
is assumed or concluded. -/
theorem observable_matching_controls_the_first_two_pionless_amplitudes
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) (cutoff bound : Real)
    (matching : framework.effectiveRangeDataMatched channel)
    (families : framework.PionlessObservableMatchingAt channel)
    (nonpole : (framework.pionlessRGFlow channel).NonpoleAt (framework.subtractionScaleValueAt scale))
    (formula : (framework.pionlessContactExpansionReadoutAt channel scale momentum).EquationThirteenAt)
    (positive : 0 < framework.momentumValue momentum) (cutoffPositive : 0 < cutoff)
    (naturalRange : |cutoff * (framework.effectiveRange channel / 2)| <= bound) :
    let readout := framework.pionlessContactExpansionReadoutAt channel scale momentum
    readout.leadingReducedAmplitude =
        (-(framework.scatteringLength channel)⁻¹ - Complex.I * (framework.momentumValue momentum : Complex))⁻¹ ∧
      readout.correctionReducedAmplitude =
        -((framework.effectiveRange channel / 2 * framework.momentumValue momentum ^ 2 : Real) : Complex) *
          readout.leadingReducedAmplitude ^ 2 ∧
      ‖readout.correctionReducedAmplitude‖ <=
        (bound * framework.momentumValue momentum / cutoff) * ‖readout.leadingReducedAmplitude‖ ∧
      ∀ otherScale, (framework.pionlessRGFlow channel).NonpoleAt
          (framework.subtractionScaleValueAt otherScale) ->
        (framework.pionlessContactExpansionReadoutAt channel otherScale momentum).EquationThirteenAt ->
        let other := framework.pionlessContactExpansionReadoutAt channel otherScale momentum
        other.leadingReducedAmplitude = readout.leadingReducedAmplitude ∧
          other.correctionReducedAmplitude = readout.correctionReducedAmplitude := by
  obtain ⟨physical, sample, contact, domain, couplings, _readout⟩ :=
    (framework.pionless_observable_matching_iff_contact_family channel matching).mp families
  have observable := framework.effective_range_matching_identifies_observable_coefficients
    channel matching sample domain
  have core := (framework.pionlessRGFlow channel).observable_family_controls_running_and_resummed_terms
    (fun p => framework.momentumTimesPhaseShiftCotangentValueAt channel (sample p)) contact
    (framework.momentumValue momentum) cutoff bound physical.1 observable
    (fun mu h => (couplings mu h).1) (fun mu h => (couplings mu h).2)
    positive cutoffPositive naturalRange
  have terms (s : Scale) (h : (framework.pionlessRGFlow channel).NonpoleAt
      (framework.subtractionScaleValueAt s))
      (f : (framework.pionlessContactExpansionReadoutAt channel s momentum).EquationThirteenAt) :
      let r := framework.pionlessContactExpansionReadoutAt channel s momentum
      r.leadingReducedAmplitude =
          (-(framework.scatteringLength channel)⁻¹ - Complex.I * (framework.momentumValue momentum : Complex))⁻¹ ∧
        r.correctionReducedAmplitude =
          -((framework.effectiveRange channel / 2 * framework.momentumValue momentum ^ 2 : Real) : Complex) *
            r.leadingReducedAmplitude ^ 2 ∧
        ‖r.correctionReducedAmplitude‖ <=
          (bound * framework.momentumValue momentum / cutoff) * ‖r.leadingReducedAmplitude‖ :=
    core.2.2 (framework.subtractionScaleValueAt s)
      (framework.pionlessContactExpansionReadoutAt channel s momentum).leadingReducedAmplitude
      (framework.pionlessContactExpansionReadoutAt channel s momentum).correctionReducedAmplitude h
      ((PionlessContactExpansionReadout.equation_thirteen_iff_local_interaction_equations _).mp f).2.2
  have atScale := terms scale nonpole formula
  refine ⟨atScale.1, atScale.2.1, atScale.2.2, ?_⟩
  intro s h f
  have other := terms s h f
  refine ⟨other.1.trans atScale.1.symm, ?_⟩
  rw [other.2.1, atScale.2.1, other.1, atScale.1]

/--
The pion-inclusive beta-function display and the D2 equation: the actual
scale-weighted derivative equals the retained-model beta formula at each
positive sampled scale. The intrinsic contact index avoids interpreting an
unrelated coupling label as a second numerical beta-function family.
These computed-order equations differ from the pionless equations and do
not identify an exact all-orders physical flow.
-/
def pionInclusiveRetainedBetaFunction
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (contact : PionInclusiveContact) : Prop :=
  ∀ scale, 0 < framework.subtractionScaleValueAt scale →
    let mu := framework.subtractionScaleValueAt scale
    mu * deriv (framework.pionInclusiveRetainedFlow.coupling contact) mu =
      framework.pionInclusiveRetainedFlow.beta contact mu

/-- Compatibility name for the retained-model equation, not an exact
all-orders physical beta function. -/
abbrev pionInclusiveExactBetaFunction := @pionInclusiveRetainedBetaFunction

def pionInclusiveContact (framework :
    NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit) :
    PionInclusiveContact -> Coupling
  | .c0 => framework.c0
  | .c2 => framework.c2
  | .d2 => framework.d2

def PionInclusiveRetainedFlowRepresentsAt (framework :
    NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit) : Prop :=
  ∀ kind scale, 0 < framework.subtractionScaleValueAt scale ->
      let coupling := framework.pionInclusiveContact kind
      let mu := framework.subtractionScaleValueAt scale
      framework.couplingValueAsReal (framework.pionInclusiveCouplingValueAt coupling scale) =
        framework.pionInclusiveRetainedFlow.coupling kind mu

/-- The mass calibration formerly supplied alongside the numerical coupling
readout is now definitional; the complete previous contract is retained. -/
theorem pion_flow_representation_iff_with_mass_calibration
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit) :
    framework.PionInclusiveRetainedFlowRepresentsAt ↔
      framework.pionInclusiveRetainedFlow.mass = framework.nucleonMassValue ∧
        ∀ kind scale, 0 < framework.subtractionScaleValueAt scale ->
          framework.couplingValueAsReal
            (framework.pionInclusiveCouplingValueAt (framework.pionInclusiveContact kind) scale) =
          framework.pionInclusiveRetainedFlow.coupling kind (framework.subtractionScaleValueAt scale) := by
  exact ⟨fun readout => ⟨rfl, readout⟩, fun former => former.2⟩

def runningCoupling
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (coupling : Coupling) : Prop :=
  ∃ leftScale rightScale,
    framework.pionInclusiveCouplingValueAt coupling leftScale ≠
      framework.pionInclusiveCouplingValueAt coupling rightScale

open Filter in
/-- The retained equations hold on a neighborhood of each represented
positive scale, with at least one such scale. This is a local differential
claim, not just a fitted derivative at one point or a global continuation
through every positive real scale. No nonconstant-running hypothesis or
connectedness of separate scale neighborhoods is asserted. -/
def pionInclusiveRGControlledCouplings
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit) : Prop :=
  framework.pionInclusiveRetainedFlow.PhysicalAt ∧
    (∃ scale, 0 < framework.subtractionScaleValueAt scale) ∧
    (∀ scale, 0 < framework.subtractionScaleValueAt scale ->
      ∀ᶠ mu in nhds (framework.subtractionScaleValueAt scale),
        framework.pionInclusiveRetainedFlow.RetainedBetaEquationsAt mu) ∧
    framework.PionInclusiveRetainedFlowRepresentsAt

open Filter in
/-- The former all-positive-scales contract is recovered when every positive
scale is represented. Without this coverage, equations
outside the selected neighborhoods are not part of the source contract. -/
theorem pion_rg_control_iff_global_on_positive_scale_coverage
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (coverage : ∀ mu : Real, 0 < mu ->
      ∃ scale, framework.subtractionScaleValueAt scale = mu) :
    framework.pionInclusiveRGControlledCouplings ↔
      framework.pionInclusiveRetainedFlow.PhysicalAt ∧
      (∀ mu, 0 < mu -> framework.pionInclusiveRetainedFlow.RetainedBetaEquationsAt mu) ∧
      framework.PionInclusiveRetainedFlowRepresentsAt := by
  constructor
  · rintro ⟨physical, _, localEquations, readout⟩
    refine ⟨physical, ?_, readout⟩
    intro mu positive
    obtain ⟨scale, selected⟩ := coverage mu positive
    have selectedPositive : 0 < framework.subtractionScaleValueAt scale := by simp [selected, positive]
    simpa only [selected] using (localEquations scale selectedPositive).self_of_nhds
  · rintro ⟨physical, equations, readout⟩
    obtain ⟨scale, selected⟩ := coverage 1 (by norm_num)
    refine ⟨physical, ⟨scale, by simpa [selected]⟩, ?_, readout⟩
    intro other positive
    filter_upwards [lt_mem_nhds positive] with mu muPositive
    exact equations mu muPositive

theorem controlled_pion_running_retains_actual_weighted_equations
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (controlled : framework.pionInclusiveRGControlledCouplings)
    (scale : Scale) (positive : 0 < framework.subtractionScaleValueAt scale) :
    let mu := framework.subtractionScaleValueAt scale
    ∀ kind, mu * deriv (framework.pionInclusiveRetainedFlow.coupling kind) mu =
      framework.pionInclusiveRetainedFlow.beta kind mu :=
  framework.pionInclusiveRetainedFlow.retained_derivatives_give_the_printed_weighted_equations
    (framework.subtractionScaleValueAt scale) ((controlled.2.2.1 scale positive).self_of_nhds)

theorem controlled_pion_running_identifies_sampled_values
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (controlled : framework.pionInclusiveRGControlledCouplings)
    (kind : PionInclusiveContact) (scale : Scale)
    (positive : 0 < framework.subtractionScaleValueAt scale) :
    framework.couplingValueAsReal
        (framework.pionInclusiveCouplingValueAt (framework.pionInclusiveContact kind) scale) =
      framework.pionInclusiveRetainedFlow.coupling kind
        (framework.subtractionScaleValueAt scale) :=
  controlled.2.2.2 kind scale positive

/-- Additional evidence for a nonconstant source-parameter family: two
positive sampled scales give different real values of one of C0, C2, D2.
This is separate from satisfying the retained equations. -/
def SampledPionParameterVariation
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit) : Prop :=
  ∃ contact : PionInclusiveContact, ∃ left right : Scale,
    0 < framework.subtractionScaleValueAt left ∧
    0 < framework.subtractionScaleValueAt right ∧
    framework.pionInclusiveRetainedFlow.coupling contact
        (framework.subtractionScaleValueAt left) ≠
      framework.pionInclusiveRetainedFlow.coupling contact
        (framework.subtractionScaleValueAt right)

/-- Scale independence of the actual full-contact pionless amplitude.
The threshold coefficient limits alone do not imply this all-scale claim. -/
def pionlessAmplitudeScaleIndependent
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) : Prop :=
  ∀ left right : Scale,
    framework.pionlessPDSFormulaReadout.pdsAmplitudeValueAt channel left momentum =
      framework.pionlessPDSFormulaReadout.pdsAmplitudeValueAt channel right momentum

/-- The separate pion-inclusive amplitude family agrees with its designated
physical target. No identification with the pionless amplitude is imposed. -/
def fullAmplitudeScaleIndependent
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) : Prop :=
  ∀ scale,
    framework.fullAmplitudeValueAt channel scale momentum =
      framework.physicalAmplitudeValue channel momentum

/-- The omitted coefficient is the full-minus-retained residual, not an
independently selected family. This identity does not assert its order,
size, convergence, or relation to an unexpanded physical remainder. -/
def pionAmplitudeScaleExpansion (framework : NuclearScatteringFramework
    Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) : PionAmplitudeScaleExpansion Scale where
  retained := fun scale => framework.amplitudeExpansionCoefficient
    (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale momentum)
  omitted := fun scale n =>
    framework.amplitudeExpansionCoefficient
        (framework.fullAmplitudeValueAt channel scale momentum) n -
      framework.amplitudeExpansionCoefficient
        (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale momentum) n
  full := fun scale => framework.amplitudeExpansionCoefficient
    (framework.fullAmplitudeValueAt channel scale momentum)

/-- Completeness through the two retained grades means that the computed
and full coefficients agree throughout the represented scale family.
The source-route scale argument is retained for API compatibility, not as
a restriction to one subtraction point. Higher coefficients, convergence
and finite-momentum accuracy remain unrestricted. -/
def subleadingAmplitudeComplete
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (_scale : Scale) (momentum : Momentum) : Prop :=
  ∀ evaluationScale n, n ≤ 1 ->
    framework.amplitudeExpansionCoefficient
      (framework.fullAmplitudeValueAt channel evaluationScale momentum) n =
    framework.amplitudeExpansionCoefficient
      (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel evaluationScale momentum) n

theorem subleading_complete_iff_omitted_coefficients_vanish
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    framework.subleadingAmplitudeComplete channel scale momentum ↔
      (framework.pionAmplitudeScaleExpansion channel momentum).OmittedBeyondSubleadingAt := by
  simp only [subleadingAmplitudeComplete, pionAmplitudeScaleExpansion,
    PionAmplitudeScaleExpansion.OmittedBeyondSubleadingAt, sub_eq_zero]

/-- Exact coefficient bookkeeping, not the physical truncation claim. -/
theorem pion_amplitude_scale_expansion_is_complete
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    (framework.pionAmplitudeScaleExpansion channel momentum).CompletesAt := by
  intro scale n
  simp only [pionAmplitudeScaleExpansion]
  ring

/-- A former readout with the same full and retained coefficients equals
the generated one exactly when its bookkeeping identity holds. The entire
omitted family is fixed; no order or smallness assumption is discharged. -/
theorem pion_amplitude_readout_eq_generated_iff
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) (old : PionAmplitudeScaleExpansion Scale) :
    old = framework.pionAmplitudeScaleExpansion channel momentum ↔
      old.retained = (framework.pionAmplitudeScaleExpansion channel momentum).retained ∧
      old.full = (framework.pionAmplitudeScaleExpansion channel momentum).full ∧ old.CompletesAt := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, framework.pion_amplitude_scale_expansion_is_complete channel momentum⟩
  · rintro ⟨retained, full, completion⟩
    have omitted : old.omitted = (framework.pionAmplitudeScaleExpansion channel momentum).omitted := by
      funext scale n
      have identity := completion scale n
      rw [full, retained] at identity
      change _ = _ - _
      dsimp only [pionAmplitudeScaleExpansion] at identity
      linear_combination -identity
    cases old
    simp only [pionAmplitudeScaleExpansion, PionAmplitudeScaleExpansion.mk.injEq] at *
    exact ⟨retained, omitted, full⟩

/-- Compatibility statement for the former agreement input. Agreement is
now derived from the coefficients, so this statement needs no extra input. -/
def PionAmplitudeCoefficientAgreementAt (framework : NuclearScatteringFramework
    Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) : Prop :=
  ∀ left right, framework.amplitudesAgreeThrough
      (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel left momentum)
      (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel right momentum)
      1 ↔
    ∀ n, n ≤ 1 -> (framework.pionAmplitudeScaleExpansion channel momentum).retained left n =
      (framework.pionAmplitudeScaleExpansion channel momentum).retained right n

theorem pion_amplitude_coefficient_agreement_is_derived
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    framework.PionAmplitudeCoefficientAgreementAt channel momentum := by
  intro left right
  rfl

def residualScaleDependenceIsHigherOrder (framework : NuclearScatteringFramework
    Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) : Prop :=
  (framework.pionAmplitudeScaleExpansion channel momentum).ThroughSubleadingAt

theorem full_amplitude_invariance_preserves_every_formal_coefficient
    (framework : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (invariant : framework.fullAmplitudeScaleIndependent channel momentum) :
    (framework.pionAmplitudeScaleExpansion channel momentum).FullScaleIndependentAt := by
  intro left right n
  change framework.amplitudeExpansionCoefficient (framework.fullAmplitudeValueAt channel left momentum) n =
    framework.amplitudeExpansionCoefficient (framework.fullAmplitudeValueAt channel right momentum) n
  rw [invariant left, invariant right]

def amplitudeScaleMatchingContext
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    RenormalizationGroup.ScaleMatchingContext
      Unit Scale Scale Unit Unit framework.AmplitudeValue
        (Coupling → framework.CouplingValue) where
  effectiveAt := id
  parameterAt := fun scale coupling =>
    framework.pionInclusiveCouplingValueAt coupling scale
  observableIn := fun _ _ => True
  targetPredicts := fun _ _ value =>
    value = framework.physicalAmplitudeValue channel momentum
  effectivePredicts := fun scale _ value =>
    value = framework.fullAmplitudeValueAt channel scale momentum

theorem sampled_pion_parameter_variation_realizes_rg_parameter_flow
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (controlled : framework.pionInclusiveRGControlledCouplings)
    (variation : framework.SampledPionParameterVariation) :
    (framework.amplitudeScaleMatchingContext channel momentum).ParametersRun := by
  rcases variation with ⟨contact, left, right, leftPositive, rightPositive, different⟩
  refine ⟨left, right, ?_⟩
  intro parametersEqual
  have valuesEqual := congrFun parametersEqual (framework.pionInclusiveContact contact)
  apply different
  rw [← framework.controlled_pion_running_identifies_sampled_values controlled contact left leftPositive,
    ← framework.controlled_pion_running_identifies_sampled_values controlled contact right rightPositive]
  exact congrArg framework.couplingValueAsReal valuesEqual

theorem running_coupling_realizes_rg_parameter_flow
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) (coupling : Coupling)
    (running : framework.runningCoupling coupling) :
    (framework.amplitudeScaleMatchingContext channel momentum).ParametersRun := by
  rcases running with ⟨leftScale, rightScale, valuesDiffer⟩
  refine ⟨leftScale, rightScale, ?_⟩
  intro parameterFunctionsEqual
  exact
    valuesDiffer
      (congrFun parameterFunctionsEqual coupling)

theorem full_amplitude_scale_independence_realizes_matching_at_every_scale
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (scaleIndependent :
      framework.fullAmplitudeScaleIndependent channel momentum) :
    ∀ scale,
      (framework.amplitudeScaleMatchingContext channel momentum).MatchedAt
        () scale () (fun _ => True) := by
  intro scale observable inSector observableIn value
  simp only [amplitudeScaleMatchingContext]
  change
    (value = framework.fullAmplitudeValueAt channel scale momentum) ↔
      value = framework.physicalAmplitudeValue channel momentum
  rw [scaleIndependent scale]

theorem full_amplitude_scale_independence_realizes_cross_scale_prediction_agreement
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (scaleIndependent :
      framework.fullAmplitudeScaleIndependent channel momentum) :
    RenormalizationGroup.ScaleMatchingContext.PredictionsAgreeAcrossScalesAt
      (framework.amplitudeScaleMatchingContext channel momentum)
        () (fun _ => True) :=
  RenormalizationGroup.matching_at_every_scale_implies_prediction_agreement_across_scales
    (framework.amplitudeScaleMatchingContext channel momentum)
      () () (fun _ => True)
        (framework.full_amplitude_scale_independence_realizes_matching_at_every_scale
          channel momentum scaleIndependent)

theorem full_amplitude_target_prediction_is_active
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    (framework.amplitudeScaleMatchingContext channel momentum)
      |>.TargetPredictionActiveAt () () (fun _ => True) :=
  ⟨(), framework.physicalAmplitudeValue channel momentum,
    trivial, trivial, rfl⟩

theorem full_amplitude_scale_independence_and_running_coupling_realize_nonvacuous_rg_prediction_independence
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) (coupling : Coupling)
    (scaleIndependent :
      framework.fullAmplitudeScaleIndependent channel momentum)
    (running : framework.runningCoupling coupling) :
    RenormalizationGroup.ScaleMatchingContext.NonvacuousScaleIndependentPredictionsAt
      (framework.amplitudeScaleMatchingContext channel momentum)
        () (fun _ => True) := by
  have parameterFlow :=
    framework.running_coupling_realizes_rg_parameter_flow
      channel momentum coupling running
  obtain ⟨leftScale, rightScale, parametersDiffer⟩ := parameterFlow
  have distinctScales : leftScale ≠ rightScale := by
    intro scalesEqual
    subst rightScale
    exact parametersDiffer rfl
  exact
    RenormalizationGroup.all_scale_matching_and_active_target_establish_nonvacuous_scale_independent_predictions
      (framework.amplitudeScaleMatchingContext channel momentum)
      () () (fun _ => True)
      ⟨leftScale, rightScale, distinctScales⟩
      (framework.full_amplitude_target_prediction_is_active channel momentum)
      (framework.full_amplitude_scale_independence_realizes_matching_at_every_scale
        channel momentum scaleIndependent)

/--
Shared technical view of KSW's running-coupling and invariant-amplitude
renormalization route. The selected full-amplitude family and every relation
used by the shared inference are retained in one exact proof-free model.
Actual variation of the selected source couplings is additional sampled
evidence, not a consequence assumed inside the retained beta equations.
-/
def toRenormalizedPredictionContext
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    PhysicsLogic.Framework.RenormalizedPredictionContext
      (PionInclusiveScatteringSystem Channel Momentum)
        Unit Scale Scale Unit Unit framework.AmplitudeValue
        (Coupling → framework.CouplingValue) where
  selectedSystem := ⟨channel, momentum⟩
  selectedTargetDescription := ()
  selectedRegimeValue := ()
  selectedObservableSector := fun _ => True
  foundation := framework.amplitudeScaleMatchingContext channel momentum
  selectedPhysicalSystem := fun system =>
    system.channel = channel /\ system.momentum = momentum
  selectedTarget := fun _ _ => True
  selectedRegime := fun _ _ => True
  selectedSector := fun _ _ => True
  parameterFlowCalculation := fun _ =>
    framework.pionInclusiveRGControlledCouplings ∧
      framework.SampledPionParameterVariation
  allScaleMatchingCalculation := fun _ =>
    framework.fullAmplitudeScaleIndependent channel momentum

def pionInclusiveRenormalizationModel
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    PhysicsLogic.Framework.RenormalizedPredictionCalculationModel
      (PionInclusiveScatteringSystem Channel Momentum)
        Unit Scale Scale Unit Unit framework.AmplitudeValue
        (Coupling → framework.CouplingValue) :=
  framework.toRenormalizedPredictionContext channel momentum
    |>.calculationModel

theorem pion_inclusive_renormalization_model_retains_paper_semantics
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    framework.toRenormalizedPredictionContext channel momentum
      |>.SelectedRenormalizedPredictionSemanticsAt
        (framework.pionInclusiveRenormalizationModel channel momentum) :=
  rfl

def SharedRenormalizedPredictionSetup
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) : Prop :=
  framework.toRenormalizedPredictionContext channel momentum
    |>.SelectedRenormalizedPredictionSetupAt
      (framework.pionInclusiveRenormalizationModel channel momentum)

theorem pion_inclusive_inputs_select_shared_renormalized_prediction_setup
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    framework.SharedRenormalizedPredictionSetup channel momentum :=
  ⟨framework
      |>.pion_inclusive_renormalization_model_retains_paper_semantics
        channel momentum,
    ⟨⟨rfl, rfl⟩, trivial, trivial, trivial⟩⟩

theorem selected_pion_inclusive_system_retains_channel_and_momentum
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    (framework.pionInclusiveRenormalizationModel channel momentum).system.channel =
        channel /\
      (framework.pionInclusiveRenormalizationModel channel momentum).system.momentum =
        momentum :=
  ⟨rfl, rfl⟩

/--
KSW's typed source relation keeps the pion-inclusive RG-controlled
couplings and scale-independent full amplitude distinct from the later shared
renormalized-prediction endpoint.
-/
def kswRenormalizedPredictionDerivationObtains
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    KSWRenormalizedPredictionDerivation -> Prop
  | .pionInclusiveRunningCouplingsAndScaleIndependentFullAmplitude =>
      framework.pionInclusiveRGControlledCouplings /\ framework.fullAmplitudeScaleIndependent channel momentum

theorem pion_inclusive_inputs_make_shared_renormalization_route_applicable
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (rgControl : framework.pionInclusiveRGControlledCouplings)
    (parameterVariation :
      framework.SampledPionParameterVariation)
    (scaleIndependent :
      framework.fullAmplitudeScaleIndependent channel momentum) :
    framework.toRenormalizedPredictionContext channel momentum
      |>.RenormalizationRouteApplicableAt
        (framework.pionInclusiveRenormalizationModel channel momentum) :=
  framework.toRenormalizedPredictionContext channel momentum
    |>.setup_calculations_and_bridges_make_route_applicable
      (framework
        |>.pion_inclusive_inputs_select_shared_renormalized_prediction_setup
          channel momentum)
      ⟨rgControl, parameterVariation⟩
      scaleIndependent
      (fun supplied => framework.sampled_pion_parameter_variation_realizes_rg_parameter_flow
        channel momentum supplied.1 supplied.2)
      (fun supplied =>
        framework.full_amplitude_scale_independence_realizes_matching_at_every_scale
          channel momentum supplied)
      (framework.full_amplitude_target_prediction_is_active channel momentum)

theorem
    pion_inclusive_inputs_realize_structural_renormalized_prediction_explanation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (rgControl : framework.pionInclusiveRGControlledCouplings)
    (parameterVariation :
      framework.SampledPionParameterVariation)
    (scaleIndependent :
      framework.fullAmplitudeScaleIndependent channel momentum) :
    framework.toRenormalizedPredictionContext channel momentum
      |>.DirectStructuralRenormalizedPredictionExplanationAt
        (framework.pionInclusiveRenormalizationModel channel momentum) :=
  framework.toRenormalizedPredictionContext channel momentum
    |>.applicable_route_realizes_structural_renormalized_prediction_explanation
      (framework
        |>.pion_inclusive_inputs_make_shared_renormalization_route_applicable
          channel momentum rgControl parameterVariation scaleIndependent)

theorem
    pion_inclusive_source_derivation_makes_shared_renormalization_route_applicable
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (derivation : KSWRenormalizedPredictionDerivation)
    (source :
      framework.kswRenormalizedPredictionDerivationObtains
        channel momentum derivation)
    (parameterVariation :
      framework.SampledPionParameterVariation) :
    framework.toRenormalizedPredictionContext channel momentum
      |>.RenormalizationRouteApplicableAt
        (framework.pionInclusiveRenormalizationModel channel momentum) := by
  cases derivation
  rcases source with ⟨rgControl, scaleIndependent⟩
  exact
    framework
      |>.pion_inclusive_inputs_make_shared_renormalization_route_applicable
        channel momentum rgControl parameterVariation scaleIndependent

/--
The original pion-inclusive running-and-matching route realizes a
source-sensitive shared explanation without consuming the established shared
prediction.

Primary-source anchors: original arXiv v2 pp. 5-7, especially equations
(13)-(18) and the scale-independent full-amplitude conclusion.
-/
theorem
    pion_inclusive_running_couplings_and_scale_independent_full_amplitude_realize_source_structural_renormalized_prediction_explanation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (rgControl : framework.pionInclusiveRGControlledCouplings)
    (parameterVariation :
      framework.SampledPionParameterVariation)
    (scaleIndependent :
      framework.fullAmplitudeScaleIndependent channel momentum) :
    framework.toRenormalizedPredictionContext channel momentum
      |>.DirectSourceStructuralRenormalizedPredictionExplanationAt
        (framework.pionInclusiveRenormalizationModel channel momentum)
        KSWRenormalizedPredictionDerivation.pionInclusiveRunningCouplingsAndScaleIndependentFullAmplitude
        (framework.kswRenormalizedPredictionDerivationObtains
          channel momentum) := by
  let source :
      framework.kswRenormalizedPredictionDerivationObtains
        channel momentum
          .pionInclusiveRunningCouplingsAndScaleIndependentFullAmplitude :=
    ⟨rgControl, scaleIndependent⟩
  apply
    framework.toRenormalizedPredictionContext channel momentum
      |>.source_derivation_and_applicable_route_realize_source_structural_renormalized_prediction_explanation
        .pionInclusiveRunningCouplingsAndScaleIndependentFullAmplitude
        (framework.kswRenormalizedPredictionDerivationObtains
          channel momentum)
  · exact source
  · exact
      framework
        |>.pion_inclusive_source_derivation_makes_shared_renormalization_route_applicable
          channel momentum
            .pionInclusiveRunningCouplingsAndScaleIndependentFullAmplitude
              source parameterVariation

/--
The direct shared endpoint uses the paper's exact full-amplitude equality.
Residual subtraction-scale dependence of an order-truncated amplitude remains
in the paper-local finite-order route.
-/
theorem pion_inclusive_renormalization_realizes_shared_prediction
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (rgControl : framework.pionInclusiveRGControlledCouplings)
    (parameterVariation :
      framework.SampledPionParameterVariation)
    (scaleIndependent :
      framework.fullAmplitudeScaleIndependent channel momentum) :
    framework.toRenormalizedPredictionContext channel momentum
      |>.EstablishedRenormalizedPredictionAt
        (framework.pionInclusiveRenormalizationModel channel momentum) := by
  have selectedSetup :=
    framework.pion_inclusive_inputs_select_shared_renormalized_prediction_setup
      channel momentum
  have parametersRun :=
    framework.sampled_pion_parameter_variation_realizes_rg_parameter_flow
      channel momentum rgControl parameterVariation
  have matched :=
    framework.full_amplitude_scale_independence_realizes_matching_at_every_scale
      channel momentum scaleIndependent
  have targetActive :=
    framework.full_amplitude_target_prediction_is_active channel momentum
  have nonvacuousPrediction :=
    RenormalizationGroup.all_scale_matching_and_active_target_establish_nonvacuous_scale_independent_predictions
      (framework.amplitudeScaleMatchingContext channel momentum)
      () () (fun _ => True)
      (by
        obtain ⟨left, right, different⟩ := parametersRun
        refine ⟨left, right, ?_⟩
        intro equal
        subst right
        exact different rfl)
      targetActive matched
  have agreement :=
    framework
      |>.full_amplitude_scale_independence_realizes_cross_scale_prediction_agreement
        channel momentum scaleIndependent
  exact
    ⟨selectedSetup.1,
      ⟨selectedSetup.2.1, selectedSetup.2.2.1,
        selectedSetup.2.2.2.1, selectedSetup.2.2.2.2,
        ⟨rgControl, parameterVariation⟩, scaleIndependent, targetActive, parametersRun,
        matched, nonvacuousPrediction⟩,
      agreement⟩

theorem pion_inclusive_renormalization_exhibits_nonvacuous_shared_prediction
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (rgControl : framework.pionInclusiveRGControlledCouplings)
    (parameterVariation :
      framework.SampledPionParameterVariation)
    (scaleIndependent :
      framework.fullAmplitudeScaleIndependent channel momentum) :
    (framework.pionInclusiveRenormalizationModel channel momentum)
      |>.NonvacuousRenormalizedPredictionAt :=
  (framework.pion_inclusive_renormalization_realizes_shared_prediction
    channel momentum rgControl parameterVariation scaleIndependent).2.1

/--
KSW's designated physical amplitude supplies the physical outcome relation
for the selected channel and momentum. The target and each scale-indexed
full-amplitude calculation remain distinct descriptions of that one
scattering problem.
-/
def toAmplitudeEmpiricalInterpretation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    PhysicsLogic.Framework.RenormalizedPredictionInterpretation
      (PionInclusiveScatteringSystem Channel Momentum)
        Unit Scale Unit Unit framework.AmplitudeValue where
  targetDescribes := fun _ system _ =>
    system.channel = channel /\
      system.momentum = momentum /\
        framework.effectiveRangeDataMatched system.channel
  effectiveDescribes := fun _ system _ =>
    system.channel = channel /\
      system.momentum = momentum /\
        framework.effectiveRangeDataMatched system.channel
  physicalObtains := fun system _ value =>
    value = framework.physicalAmplitudeValue system.channel system.momentum

inductive PionInclusiveRenormalizationTheory where
  | pionInclusiveTwoNucleonEFT

inductive PionInclusiveRenormalizationWorld where
  | selectedTwoNucleonScatteringProblem

def toRenormalizedPredictionTheoryModelInterpretation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    PhysicsLogic.Framework.RenormalizedPredictionTheoryModelInterpretation
      PionInclusiveRenormalizationTheory
      PionInclusiveRenormalizationWorld
      (PionInclusiveScatteringSystem Channel Momentum)
        Unit Scale Scale Unit Unit framework.AmplitudeValue
        (Coupling → framework.CouplingValue) where
  empiricalInterpretation :=
    framework.toAmplitudeEmpiricalInterpretation channel momentum
  theoryUsesRenormalizedPredictionModel := fun theory model =>
    theory = .pionInclusiveTwoNucleonEFT ∧
      model = framework.pionInclusiveRenormalizationModel channel momentum ∧
        framework.effectiveRangeDataMatched channel
  renormalizedPredictionModelRepresentsWorld := fun model world =>
    model = framework.pionInclusiveRenormalizationModel channel momentum ∧
      world = .selectedTwoNucleonScatteringProblem ∧
        framework.effectiveRangeDataMatched channel
  theoryClaim := fun _ model claim =>
    framework.toRenormalizedPredictionContext channel momentum
      |>.RenormalizedPredictionClaimHoldsAt
        (framework.toAmplitudeEmpiricalInterpretation channel momentum)
        model claim
  physicalClaim := fun _ model claim =>
    framework.toRenormalizedPredictionContext channel momentum
      |>.RenormalizedPredictionClaimHoldsAt
        (framework.toAmplitudeEmpiricalInterpretation channel momentum)
        model claim

theorem selected_amplitude_family_makes_shared_empirical_grounding_route_applicable
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (rangeMatching : framework.effectiveRangeDataMatched channel) :
    framework.toRenormalizedPredictionContext channel momentum
      |>.EmpiricalGroundingRouteApplicableAt
        (framework.toAmplitudeEmpiricalInterpretation channel momentum)
        (framework.pionInclusiveRenormalizationModel channel momentum) := by
  apply
    framework.toRenormalizedPredictionContext channel momentum
      |>.setup_target_adequacy_and_effective_representation_make_empirical_route_applicable
        (framework.toAmplitudeEmpiricalInterpretation channel momentum)
  · exact
      framework
        |>.pion_inclusive_inputs_select_shared_renormalized_prediction_setup
          channel momentum
  · refine
      ⟨⟨rfl, rfl, rangeMatching⟩,
        ⟨(), framework.physicalAmplitudeValue channel momentum,
          trivial, trivial, rfl⟩, ?_⟩
    intro observable inSector observableIn value
    rfl
  · intro scale
    exact ⟨rfl, rfl, rangeMatching⟩

theorem pion_inclusive_renormalization_establishes_empirically_grounded_prediction
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (rgControl : framework.pionInclusiveRGControlledCouplings)
    (parameterVariation :
      framework.SampledPionParameterVariation)
    (rangeMatching : framework.effectiveRangeDataMatched channel)
    (scaleIndependent :
      framework.fullAmplitudeScaleIndependent channel momentum) :
    framework.toRenormalizedPredictionContext channel momentum
      |>.EmpiricallyGroundedRenormalizedPredictionAt
        (framework.toAmplitudeEmpiricalInterpretation channel momentum)
        (framework.pionInclusiveRenormalizationModel channel momentum) :=
  framework.toRenormalizedPredictionContext channel momentum
    |>.applicable_routes_establish_empirically_grounded_prediction
      (framework.toAmplitudeEmpiricalInterpretation channel momentum)
      (framework
        |>.pion_inclusive_inputs_make_shared_renormalization_route_applicable
          channel momentum rgControl parameterVariation scaleIndependent)
      (framework
        |>.selected_amplitude_family_makes_shared_empirical_grounding_route_applicable
          channel momentum rangeMatching)

theorem pion_inclusive_renormalization_realizes_every_shared_claim
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (rgControl : framework.pionInclusiveRGControlledCouplings)
    (parameterVariation :
      framework.SampledPionParameterVariation)
    (rangeMatching : framework.effectiveRangeDataMatched channel)
    (scaleIndependent :
      framework.fullAmplitudeScaleIndependent channel momentum) :
    ∀ claim,
      framework.toRenormalizedPredictionContext channel momentum
        |>.RenormalizedPredictionClaimHoldsAt
          (framework.toAmplitudeEmpiricalInterpretation channel momentum)
          (framework.pionInclusiveRenormalizationModel channel momentum)
          claim :=
  framework.toRenormalizedPredictionContext channel momentum
    |>.empirically_grounded_prediction_realizes_every_shared_claim
      (framework.toAmplitudeEmpiricalInterpretation channel momentum)
      (framework
        |>.pion_inclusive_renormalization_establishes_empirically_grounded_prediction
          channel momentum rgControl parameterVariation rangeMatching scaleIndependent)

theorem pion_inclusive_model_inputs_establish_theory_model_grounding
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (rangeMatching : framework.effectiveRangeDataMatched channel) :
    framework.toRenormalizedPredictionContext channel momentum
      |>.TheoryModelGroundingAt
        (framework.toRenormalizedPredictionTheoryModelInterpretation
          channel momentum)
        .pionInclusiveTwoNucleonEFT
        .selectedTwoNucleonScatteringProblem
        (framework.pionInclusiveRenormalizationModel channel momentum) := by
  let interpretation :=
    framework.toRenormalizedPredictionTheoryModelInterpretation
      channel momentum
  let model :=
    framework.pionInclusiveRenormalizationModel channel momentum
  have theoryUse :
      interpretation.theoryUsesRenormalizedPredictionModel
        .pionInclusiveTwoNucleonEFT model :=
    ⟨rfl, rfl, rangeMatching⟩
  have worldRepresentation :
      interpretation.renormalizedPredictionModelRepresentsWorld
        model .selectedTwoNucleonScatteringProblem :=
    ⟨rfl, rfl, rangeMatching⟩
  apply
    framework.toRenormalizedPredictionContext channel momentum
      |>.theory_model_inputs_establish_grounding
        interpretation
        .pionInclusiveTwoNucleonEFT
        .selectedTwoNucleonScatteringProblem
        model
  · exact
      framework
        |>.pion_inclusive_inputs_select_shared_renormalized_prediction_setup
          channel momentum
  · exact theoryUse
  · exact worldRepresentation
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem pion_inclusive_renormalization_establishes_theory_model_grounded_prediction
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (rgControl : framework.pionInclusiveRGControlledCouplings)
    (parameterVariation :
      framework.SampledPionParameterVariation)
    (rangeMatching : framework.effectiveRangeDataMatched channel)
    (scaleIndependent :
      framework.fullAmplitudeScaleIndependent channel momentum) :
    framework.toRenormalizedPredictionContext channel momentum
      |>.TheoryModelGroundedRenormalizedPredictionAt
        (framework.toRenormalizedPredictionTheoryModelInterpretation
          channel momentum)
        .pionInclusiveTwoNucleonEFT
        .selectedTwoNucleonScatteringProblem
        (framework.pionInclusiveRenormalizationModel channel momentum) :=
  framework.toRenormalizedPredictionContext channel momentum
    |>.empirically_grounded_prediction_and_theory_model_grounding_establish_grounded_prediction
      (framework
        |>.pion_inclusive_renormalization_establishes_empirically_grounded_prediction
          channel momentum rgControl parameterVariation rangeMatching scaleIndependent)
      (framework
        |>.pion_inclusive_model_inputs_establish_theory_model_grounding
          channel momentum rangeMatching)

theorem grounded_pion_inclusive_renormalization_transfers_every_shared_claim
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (grounded :
      framework.toRenormalizedPredictionContext channel momentum
        |>.TheoryModelGroundedRenormalizedPredictionAt
          (framework.toRenormalizedPredictionTheoryModelInterpretation
            channel momentum)
          .pionInclusiveTwoNucleonEFT
          .selectedTwoNucleonScatteringProblem
          (framework.pionInclusiveRenormalizationModel channel momentum)) :
    ∀ claim,
      (framework.toRenormalizedPredictionContext channel momentum
        |>.toTheoryModelContext
          (framework.toRenormalizedPredictionTheoryModelInterpretation
            channel momentum)
        |>.theoryEntails
          (framework.toRenormalizedPredictionContext channel momentum
            |>.renormalizedPredictionTheoryAt
              PionInclusiveRenormalizationTheory.pionInclusiveTwoNucleonEFT
              (framework.pionInclusiveRenormalizationModel channel momentum))
          claim ()) ∧
        (framework.toRenormalizedPredictionContext channel momentum
          |>.toTheoryModelContext
            (framework.toRenormalizedPredictionTheoryModelInterpretation
              channel momentum)
          |>.trueIn
            (framework.toRenormalizedPredictionContext channel momentum
              |>.renormalizedPredictionWorldAt
                PionInclusiveRenormalizationWorld.selectedTwoNucleonScatteringProblem
                (framework.pionInclusiveRenormalizationModel
                  channel momentum))
            claim ()) :=
  framework.toRenormalizedPredictionContext channel momentum
    |>.theory_model_grounded_prediction_transfers_all_claims grounded


def KSWMixedExpansionAt
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  let regime := framework.regimeOf channel scale momentum
  framework.powerCounting.contributesAt
      framework.leadingContact regime framework.leadingOrder ∧
    framework.powerCounting.retainedThrough
      framework.leadingContact framework.leadingOrder ∧
    framework.powerCounting.retainedThrough
      framework.leadingContact framework.subleadingOrder ∧
    framework.powerCounting.resummedAt
      framework.leadingContact regime ∧
    ¬framework.powerCounting.perturbativeAt
      framework.leadingContact regime ∧
    framework.powerCounting.contributesAt
      framework.firstCorrection regime framework.subleadingOrder ∧
    framework.powerCounting.retainedThrough
      framework.firstCorrection framework.subleadingOrder ∧
    framework.powerCounting.perturbativeAt
      framework.firstCorrection regime

def potentialPionAtSubleadingOrder
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  framework.powerCounting.contributesAt
    framework.onePionExchange
      (framework.regimeOf channel scale momentum)
        framework.subleadingOrder

def quarkMassCountertermAtSubleadingOrder
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  framework.powerCounting.contributesAt
    framework.quarkMassContact
      (framework.regimeOf channel scale momentum)
        framework.subleadingOrder

/-- The explicit printed-equation-(15) two-loop formula uses the same scale,
momentum and running couplings as the source RG route. -/
noncomputable def logarithmicPionLoopFormulaValueAt
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (_channel : Channel) (scale : Scale) (momentum : Momentum) : Complex :=
  framework.pionInclusiveRetainedFlow.twoLoopPionAmplitude framework.pionMassValue
    (framework.subtractionScaleValueAt scale) (framework.momentumValue momentum)

/-- Identification of nominal graph V, separate from the formal
coefficient condition used for computed-order scale cancellation. -/
def PionCountertermInsertionAt
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) : Prop :=
  ∀ scale, framework.pionInclusiveRetainedFlow.PionDiagramDomainAt
      framework.pionMassValue (framework.subtractionScaleValueAt scale)
        (framework.momentumValue momentum) ->
    framework.subleadingPionMassInsertionValueAt channel scale momentum =
    framework.pionInclusiveRetainedFlow.dressedMassInsertion framework.pionMassValue
      (framework.subtractionScaleValueAt scale) (framework.momentumValue momentum)
      (framework.pionInclusiveRetainedFlow.d2 (framework.subtractionScaleValueAt scale))

/-- Printed equation (15) identifies the nominal order-p^0 graph on the finite
massive-pion domain. Its running couplings can contain higher-order effects;
this is not equality to a formal expansion coefficient.
The final witness asserts a nonzero explicit log coefficient, not variation
of the whole running graph. The latter also involves the running prefactor
and the nonlogarithmic terms. -/
def logarithmicScaleDependenceAtSubleadingOrder
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) : Prop :=
  (∀ scale, framework.pionInclusiveRetainedFlow.PionDiagramDomainAt
      framework.pionMassValue (framework.subtractionScaleValueAt scale)
        (framework.momentumValue momentum) ->
    framework.subleadingPionLoopValueAt channel scale momentum =
      framework.logarithmicPionLoopFormulaValueAt
        channel scale momentum) ∧
    ∃ scale,
      framework.pionInclusiveRetainedFlow.PionDiagramDomainAt
        framework.pionMassValue (framework.subtractionScaleValueAt scale)
          (framework.momentumValue momentum) ∧
      framework.pionInclusiveRetainedFlow.pionLogPrefactor framework.pionMassValue
        (framework.subtractionScaleValueAt scale) (framework.momentumValue momentum) ≠ 0

/-- The former two-scale graph contract is recovered by retaining its extra
variation witness. The explicit-log contract alone does not supply it. -/
theorem former_pion_log_contract_iff_explicit_log_and_graph_variation
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    ((∀ scale, framework.pionInclusiveRetainedFlow.PionDiagramDomainAt
        framework.pionMassValue (framework.subtractionScaleValueAt scale)
          (framework.momentumValue momentum) ->
      framework.subleadingPionLoopValueAt channel scale momentum =
        framework.logarithmicPionLoopFormulaValueAt channel scale momentum) ∧
      ∃ leftScale rightScale,
        framework.pionInclusiveRetainedFlow.PionDiagramDomainAt
          framework.pionMassValue (framework.subtractionScaleValueAt leftScale)
            (framework.momentumValue momentum) ∧
        framework.pionInclusiveRetainedFlow.PionDiagramDomainAt
          framework.pionMassValue (framework.subtractionScaleValueAt rightScale)
            (framework.momentumValue momentum) ∧
        framework.logarithmicPionLoopFormulaValueAt channel leftScale momentum ≠
          framework.logarithmicPionLoopFormulaValueAt channel rightScale momentum) ↔
    (framework.logarithmicScaleDependenceAtSubleadingOrder channel momentum ∧
      ∃ leftScale rightScale,
        framework.pionInclusiveRetainedFlow.PionDiagramDomainAt
          framework.pionMassValue (framework.subtractionScaleValueAt leftScale)
            (framework.momentumValue momentum) ∧
        framework.pionInclusiveRetainedFlow.PionDiagramDomainAt
          framework.pionMassValue (framework.subtractionScaleValueAt rightScale)
            (framework.momentumValue momentum) ∧
        framework.logarithmicPionLoopFormulaValueAt channel leftScale momentum ≠
          framework.logarithmicPionLoopFormulaValueAt channel rightScale momentum) := by
  constructor
  · rintro ⟨readout, variation⟩
    refine ⟨⟨readout, ?_⟩, variation⟩
    obtain ⟨left, right, leftDomain, rightDomain, different⟩ := variation
    by_cases zero : framework.pionInclusiveRetainedFlow.pionLogPrefactor
        framework.pionMassValue (framework.subtractionScaleValueAt left)
          (framework.momentumValue momentum) = 0
    · refine ⟨right, rightDomain, ?_⟩
      intro rightZero
      apply different
      simp [logarithmicPionLoopFormulaValueAt,
        PionInclusiveRGFlow.twoLoopPionAmplitude, zero, rightZero]
    · exact ⟨left, leftDomain, zero⟩
  · rintro ⟨explicitLog, variation⟩
    exact ⟨explicitLog.1, variation⟩

/-- The nominal source contract supplies a genuinely nonzero explicit-log
response, without claiming a total scale derivative or nominal RG invariance. -/
theorem explicit_pion_log_has_a_nonzero_fixed_dressing_response
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (logarithm : framework.logarithmicScaleDependenceAtSubleadingOrder channel momentum) :
    ∃ scale,
      framework.pionInclusiveRetainedFlow.PionDiagramDomainAt
        framework.pionMassValue (framework.subtractionScaleValueAt scale)
          (framework.momentumValue momentum) ∧
      (let mu := framework.subtractionScaleValueAt scale
       let prefactor := framework.pionInclusiveRetainedFlow.pionLogPrefactor
         framework.pionMassValue mu (framework.momentumValue momentum)
       HasDerivAt (fun v : Real => prefactor * (Real.log v : Complex))
         (prefactor / (mu : Complex)) mu ∧ prefactor / (mu : Complex) ≠ 0) := by
  obtain ⟨scale, domain, nonzero⟩ := logarithm.2
  refine ⟨scale, domain, ?_, ?_⟩
  · exact framework.pionInclusiveRetainedFlow.explicit_pion_log_response_at_fixed_dressing
      _ _ _ domain.2.2.1
  · exact div_ne_zero nonzero (Complex.ofReal_ne_zero.mpr (ne_of_gt domain.2.2.1))

def subleadingAmplitudeScaleIndependentWith
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (term : Term) (channel : Channel) (momentum : Momentum) : Prop :=
  ∀ leftScale rightScale,
    framework.amplitudesAgreeThrough
      (framework.truncatedAmplitudeValueWithTermAt
        term channel leftScale momentum)
      (framework.truncatedAmplitudeValueWithTermAt
        term channel rightScale momentum)
      1

def subleadingAmplitudeScaleIndependentWithout
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (term : Term) (channel : Channel) (momentum : Momentum) : Prop :=
  ∀ leftScale rightScale,
    framework.amplitudesAgreeThrough
      (framework.truncatedAmplitudeValueWithoutTermAt
        term channel leftScale momentum)
      (framework.truncatedAmplitudeValueWithoutTermAt
        term channel rightScale momentum)
      1

/--
The `D₂ m_π²` interaction is required precisely when including it restores
subtraction-point independence through order `p⁰`, while omitting it does not.
-/
def quarkMassCountertermRequired
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) : Prop :=
  framework.subleadingAmplitudeScaleIndependentWith
      framework.quarkMassContact channel momentum ∧
    ¬framework.subleadingAmplitudeScaleIndependentWithout
      framework.quarkMassContact channel momentum

/-- The counterterm conclusion means equality of both retained coefficients
with D2 and a coefficient mismatch without D2. The graded calculation below
derives this witness from explicit formula/readout identifications. -/
theorem quark_mass_counterterm_required_iff_coefficient_witness
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    framework.quarkMassCountertermRequired channel momentum ↔
      (∀ left right n, n <= 1 ->
        framework.amplitudeExpansionCoefficient
          (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel left momentum) n =
        framework.amplitudeExpansionCoefficient
          (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel right momentum) n) ∧
      (∃ left right n, n <= 1 ∧
        framework.amplitudeExpansionCoefficient
          (framework.truncatedAmplitudeValueWithoutTermAt framework.quarkMassContact channel left momentum) n ≠
        framework.amplitudeExpansionCoefficient
          (framework.truncatedAmplitudeValueWithoutTermAt framework.quarkMassContact channel right momentum) n) := by
  classical
  simp only [quarkMassCountertermRequired, subleadingAmplitudeScaleIndependentWith,
    subleadingAmplitudeScaleIndependentWithout, amplitudesAgreeThrough, not_forall, exists_prop]

/-- Build a graded jet from the paper's one set of physical constants and
four independently selected contact functions. These functions are not the
nominal RG trajectories; the same construction also serves fitted jets. -/
def pionCoefficientJet
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (c s r d : Real -> Real) : PionAmplitudeJet :=
  { couplings := {
      mass := framework.nucleonMassValue
      axialCoupling := framework.pionAxialCouplingValue
      pionDecayConstant := framework.pionDecayConstantValue
      c0 := c
      c2 := r
      d2 := d }
    firstC0 := s }

/-- The reconstruction preserves the entire calibrated jet, including all
four functions, not merely its amplitude at a chosen subtraction point. -/
theorem pion_coefficient_jet_eq_iff_calibrated_data
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (c s r d : Real -> Real) (old : PionAmplitudeJet) :
    old = framework.pionCoefficientJet c s r d ↔
      old.couplings.mass = framework.nucleonMassValue ∧
      old.couplings.axialCoupling = framework.pionAxialCouplingValue ∧
      old.couplings.pionDecayConstant = framework.pionDecayConstantValue ∧
      old.couplings.c0 = c ∧ old.firstC0 = s ∧
      old.couplings.c2 = r ∧ old.couplings.d2 = d := by
  rcases old with ⟨⟨mass, axial, decay, c0, c2, d2⟩, first⟩
  simp only [pionCoefficientJet, PionAmplitudeJet.mk.injEq, PionInclusiveRGFlow.mk.injEq]
  tauto

/-- The coefficient argument's complete data projection at one channel.
No new data are chosen. The channel's singlet identity remains an explicit
condition in the paper contracts, not a property inferred from coefficients. -/
def pionCoefficientData
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) : PionCoefficientData Scale Momentum where
  mass := framework.nucleonMassValue
  axialCoupling := framework.pionAxialCouplingValue
  decayConstant := framework.pionDecayConstantValue
  pionMass := framework.pionMassValue
  scaleValue := framework.subtractionScaleValueAt
  momentumValue := framework.momentumValue
  selectedMomentum := framework.pionScaleMomentum
  withMassInsertion := fun scale momentum =>
    (framework.amplitudeExpansionCoefficient
      (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale momentum) 0,
     framework.amplitudeExpansionCoefficient
      (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale momentum) 1)
  withoutMassInsertion := fun scale momentum =>
    (framework.amplitudeExpansionCoefficient
      (framework.truncatedAmplitudeValueWithoutTermAt framework.quarkMassContact channel scale momentum) 0,
     framework.amplitudeExpansionCoefficient
      (framework.truncatedAmplitudeValueWithoutTermAt framework.quarkMassContact channel scale momentum) 1)

/-- The four observed retained coefficients of the projected printed-equation-(15)
calculation. This does not choose a different jet at each momentum. -/
def PionCoefficientReadoutAt
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) (jet : PionAmplitudeJet) : Prop :=
  (framework.pionCoefficientData channel).ReadoutAt momentum jet

/-- Pointwise identification of the singlet formal coefficients with the projected
printed-equation-(15) calculation. The nominal running couplings are not equated
with their leading grades. The scale domain is the actual image of the
framework's scale map, not a second freely chosen set. Its open connected
extent remains an input; a one-point sample cannot satisfy this contract.
Only four graded contact values at the interacting witness scale are chosen.
Their running is reconstructed, with the pole excluded on the actual scale
image; the physical constants come from the existing framework. -/
def PionSubleadingCoefficientCalculationAt
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) : Prop :=
  channel = framework.singletChannel ∧
    (framework.pionCoefficientData channel).CalculationAt momentum

/-- One EFT uses one reference scale and one set of graded contact values
throughout its declared pion-scale momentum family. The existential choice
is outside the momentum quantifier. This is stronger than separately valid
pointwise calculations; no all-momentum EFT validity is asserted. -/
def PionSubleadingCoefficientFamily
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) : Prop :=
  channel = framework.singletChannel ∧
    (framework.pionCoefficientData channel).CalculationFamily

/-- Exact correspondence of the whole pointwise contract, shared-family
contract and counterterm endpoint. Singlet identification is not discarded. -/
theorem pion_coefficient_argument_iff_selected_data
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    (framework.PionSubleadingCoefficientCalculationAt channel momentum ↔
      channel = framework.singletChannel ∧ (framework.pionCoefficientData channel).CalculationAt momentum) ∧
    (framework.PionSubleadingCoefficientFamily channel ↔
      channel = framework.singletChannel ∧ (framework.pionCoefficientData channel).CalculationFamily) ∧
    (framework.quarkMassCountertermRequired channel momentum ↔
      (framework.pionCoefficientData channel).RequiresMassInsertionAt momentum) := by
  refine ⟨Iff.rfl, Iff.rfl,
    (framework.quark_mass_counterterm_required_iff_coefficient_witness channel momentum).trans ?_⟩
  constructor
  · rintro ⟨constant, left, right, n, retained, different⟩
    refine ⟨fun left right => Prod.ext (constant left right 0 (by omega))
      (constant left right 1 (by omega)), left, right, ?_⟩
    intro equal
    have cases : n = 0 ∨ n = 1 := by omega
    rcases cases with rfl | rfl
    · exact different (congrArg Prod.fst equal)
    · exact different (congrArg Prod.snd equal)
  · rintro ⟨constant, left, right, different⟩
    constructor
    · intro left right n retained
      have cases : n = 0 ∨ n = 1 := by omega
      rcases cases with rfl | rfl
      · exact congrArg Prod.fst (constant left right)
      · exact congrArg Prod.snd (constant left right)
    · classical
      by_cases leading : framework.amplitudeExpansionCoefficient
          (framework.truncatedAmplitudeValueWithoutTermAt framework.quarkMassContact channel left momentum) 0 =
        framework.amplitudeExpansionCoefficient
          (framework.truncatedAmplitudeValueWithoutTermAt framework.quarkMassContact channel right momentum) 0
      · refine ⟨left, right, 1, by omega, ?_⟩
        intro first
        exact different (Prod.ext leading first)
      · exact ⟨left, right, 0, by omega, leading⟩

/-- Changes to the rest of the paper adapter cannot change these complete
singlet coefficient contracts when the nine projected data agree. This is
a sufficient footprint, not a claim that its fields are independent or minimal.
Only the two retained coefficients must agree; higher orders can differ. -/
theorem singlet_coefficient_argument_preserved_by_same_data
    (framework other : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (sameData : framework.pionCoefficientData framework.singletChannel =
      other.pionCoefficientData other.singletChannel)
    (momentum : Momentum) :
    (framework.PionSubleadingCoefficientCalculationAt framework.singletChannel momentum ↔
      other.PionSubleadingCoefficientCalculationAt other.singletChannel momentum) ∧
    (framework.PionSubleadingCoefficientFamily framework.singletChannel ↔
      other.PionSubleadingCoefficientFamily other.singletChannel) ∧
    (framework.quarkMassCountertermRequired framework.singletChannel momentum ↔
      other.quarkMassCountertermRequired other.singletChannel momentum) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [PionSubleadingCoefficientCalculationAt, sameData]
  · simp [PionSubleadingCoefficientFamily, sameData]
  · rw [(framework.pion_coefficient_argument_iff_selected_data framework.singletChannel momentum).2.2,
      (other.pion_coefficient_argument_iff_selected_data other.singletChannel momentum).2.2, sameData]

theorem pion_coefficient_family_specializes_at_momentum
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (family : framework.PionSubleadingCoefficientFamily channel)
    (inside : framework.pionScaleMomentum momentum) :
    framework.PionSubleadingCoefficientCalculationAt channel momentum := by
  exact ⟨family.1, (framework.pionCoefficientData channel).family_specializes_at_momentum
    momentum family.2 inside⟩

/-- Reference values and a single running jet give exactly the same
momentum-family contract. A member is needed to establish the physical
domain when reconstructing the common flow, not to choose new couplings. -/
theorem pion_coefficient_family_iff_common_calibrated_jet
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (inhabited : ∃ momentum, framework.pionScaleMomentum momentum) :
    framework.PionSubleadingCoefficientFamily channel ↔
      channel = framework.singletChannel ∧
      ∃ jet : PionAmplitudeJet, ∃ witness : Scale,
        jet.couplings.mass = framework.nucleonMassValue ∧
        jet.couplings.axialCoupling = framework.pionAxialCouplingValue ∧
        jet.couplings.pionDecayConstant = framework.pionDecayConstantValue ∧
        IsOpen (Set.range framework.subtractionScaleValueAt) ∧
        IsPreconnected (Set.range framework.subtractionScaleValueAt) ∧
        (∀ scale, jet.RunsAt (framework.subtractionScaleValueAt scale)) ∧
        jet.couplings.axialCoupling ≠ 0 ∧
        jet.couplings.c0 (framework.subtractionScaleValueAt witness) ≠ 0 ∧
        ∀ momentum, framework.pionScaleMomentum momentum ->
          jet.AdmissibleOn framework.pionMassValue (framework.momentumValue momentum)
            (Set.range framework.subtractionScaleValueAt) ∧
          framework.PionCoefficientReadoutAt channel momentum jet := by
  obtain ⟨anchor, anchorInside⟩ := inhabited
  constructor
  · rintro ⟨singlet, c, s, r, d, witness, openScales, connected, regular,
      axialNonzero, contactNonzero, readouts⟩
    let jet := PionAmplitudeJet.fromReferenceValues framework.nucleonMassValue
      framework.pionAxialCouplingValue framework.pionDecayConstantValue
      (framework.subtractionScaleValueAt witness) c s r d
    have domain := (readouts anchor anchorInside).1
    have referencePositive := domain.2.2.2 _ ⟨witness, rfl⟩
    refine ⟨singlet, jet, witness, rfl, rfl, rfl, openScales, connected,
      ?_, axialNonzero, ?_, readouts⟩
    · intro scale
      exact PionAmplitudeJet.reference_values_satisfy_the_graded_running _ _ _ _ _ _ _ _ _
        referencePositive (domain.2.2.2 _ ⟨scale, rfl⟩) (regular scale)
    · simpa only [jet, PionAmplitudeJet.fromReferenceValues, sub_self, mul_zero,
        sub_zero, div_one] using contactNonzero
  · rintro ⟨singlet, jet, witness, mass, axial, decay, openScales, connected,
      running, axialNonzero, contactNonzero, readouts⟩
    let reference := framework.subtractionScaleValueAt witness
    let finite := PionAmplitudeJet.fromReferenceValues framework.nucleonMassValue
      framework.pionAxialCouplingValue framework.pionDecayConstantValue reference
      (jet.couplings.c0 reference) (jet.firstC0 reference)
      (jet.couplings.c2 reference) (jet.couplings.d2 reference)
    have allRunning : ∀ mu ∈ Set.range framework.subtractionScaleValueAt, jet.RunsAt mu := by
      rintro mu ⟨scale, rfl⟩
      exact running scale
    have reconstruction := jet.graded_running_is_determined_by_one_scale
      framework.pionMassValue (framework.momentumValue anchor)
      (Set.range framework.subtractionScaleValueAt) (readouts anchor anchorInside).1
      openScales connected allRunning reference ⟨witness, rfl⟩ contactNonzero
    simp only [mass, axial, decay] at reconstruction
    refine ⟨singlet, jet.couplings.c0 reference, jet.firstC0 reference,
      jet.couplings.c2 reference, jet.couplings.d2 reference, witness,
      openScales, connected, ?_, ?_, contactNonzero, ?_⟩
    · exact fun scale => (reconstruction _ ⟨scale, rfl⟩).1
    · change framework.pionAxialCouplingValue ≠ 0
      exact axial ▸ axialNonzero
    · intro momentum inside
      obtain ⟨domain, readout⟩ := readouts momentum inside
      refine ⟨⟨⟨?_, ?_⟩, domain.2⟩, ?_⟩
      · change 0 < framework.nucleonMassValue
        rw [← mass]
        exact domain.1.1
      · change 0 < framework.pionDecayConstantValue
        rw [← decay]
        exact domain.1.2
      · intro scale
        obtain ⟨_, cSame, sSame, rSame, dSame⟩ := reconstruction _ ⟨scale, rfl⟩
        have predictions := jet.retained_predictions_eq_of_contact_values finite
          framework.pionMassValue (framework.momentumValue momentum) (framework.subtractionScaleValueAt scale)
          mass axial decay cSame sSame rSame dSame
        obtain ⟨withLeading, withoutLeading, withFirst, withoutFirst⟩ := readout scale
        exact ⟨withLeading.trans predictions.1, withoutLeading.trans predictions.1,
          withFirst.trans predictions.2.1, withoutFirst.trans predictions.2.2⟩

/-- Exact recovery of the previous whole-jet contract. Its domain,
interacting witness, running equations and all four readouts are retained. -/
theorem pion_coefficient_calculation_iff_calibrated_jet
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    framework.PionSubleadingCoefficientCalculationAt channel momentum ↔
      channel = framework.singletChannel ∧
      ∃ jet : PionAmplitudeJet, ∃ witness : Scale,
        jet.couplings.mass = framework.nucleonMassValue ∧
        jet.couplings.axialCoupling = framework.pionInclusiveRetainedFlow.axialCoupling ∧
        jet.couplings.pionDecayConstant = framework.pionInclusiveRetainedFlow.pionDecayConstant ∧
        jet.AdmissibleOn framework.pionMassValue (framework.momentumValue momentum)
          (Set.range framework.subtractionScaleValueAt) ∧
        IsOpen (Set.range framework.subtractionScaleValueAt) ∧
        IsPreconnected (Set.range framework.subtractionScaleValueAt) ∧
        (∀ scale, jet.RunsAt (framework.subtractionScaleValueAt scale)) ∧
        jet.couplings.axialCoupling ≠ 0 ∧
        jet.couplings.c0 (framework.subtractionScaleValueAt witness) ≠ 0 ∧
        ∀ scale,
          framework.amplitudeExpansionCoefficient
            (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale momentum) 0 =
            jet.leadingCoefficient (framework.momentumValue momentum) (framework.subtractionScaleValueAt scale) ∧
          framework.amplitudeExpansionCoefficient
            (framework.truncatedAmplitudeValueWithoutTermAt framework.quarkMassContact channel scale momentum) 0 =
            jet.leadingCoefficient (framework.momentumValue momentum) (framework.subtractionScaleValueAt scale) ∧
          framework.amplitudeExpansionCoefficient
            (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale momentum) 1 =
            jet.firstCoefficient framework.pionMassValue (framework.momentumValue momentum)
              (framework.subtractionScaleValueAt scale) ∧
          framework.amplitudeExpansionCoefficient
            (framework.truncatedAmplitudeValueWithoutTermAt framework.quarkMassContact channel scale momentum) 1 =
            jet.withoutMassInsertion.firstCoefficient framework.pionMassValue (framework.momentumValue momentum)
              (framework.subtractionScaleValueAt scale) := by
  change (channel = framework.singletChannel ∧
    (framework.pionCoefficientData channel).CalculationAt momentum) ↔ _
  rw [PionCoefficientData.calculation_at_iff_reference_domain]
  constructor
  · rintro ⟨singlet, c, s, r, d, witness, domain, openScales, connected,
      regular, axialNonzero, contactNonzero, readout⟩
    let jet := PionAmplitudeJet.fromReferenceValues framework.nucleonMassValue
      framework.pionAxialCouplingValue framework.pionDecayConstantValue
      (framework.subtractionScaleValueAt witness) c s r d
    have referencePositive := domain.2.2.2 _ ⟨witness, rfl⟩
    refine ⟨singlet, jet, witness, rfl, rfl, rfl, domain, openScales, connected,
      ?_, axialNonzero, ?_, readout⟩
    · intro scale
      exact PionAmplitudeJet.reference_values_satisfy_the_graded_running _ _ _ _ _ _ _ _ _
        referencePositive (domain.2.2.2 _ ⟨scale, rfl⟩) (regular scale)
    · simpa only [jet, PionAmplitudeJet.fromReferenceValues, sub_self, mul_zero,
        sub_zero, div_one] using contactNonzero
  · rintro ⟨singlet, jet, witness, mass, axial, decay, domain, openScales, connected,
      running, axialNonzero, contactNonzero, readout⟩
    change jet.couplings.axialCoupling = framework.pionAxialCouplingValue at axial
    change jet.couplings.pionDecayConstant = framework.pionDecayConstantValue at decay
    let reference := framework.subtractionScaleValueAt witness
    let finite := PionAmplitudeJet.fromReferenceValues framework.nucleonMassValue
      framework.pionAxialCouplingValue framework.pionDecayConstantValue reference
      (jet.couplings.c0 reference) (jet.firstC0 reference)
      (jet.couplings.c2 reference) (jet.couplings.d2 reference)
    have allRunning : ∀ mu ∈ Set.range framework.subtractionScaleValueAt, jet.RunsAt mu := by
      rintro mu ⟨scale, rfl⟩
      exact running scale
    have reconstruction := jet.graded_running_is_determined_by_one_scale
      framework.pionMassValue (framework.momentumValue momentum)
      (Set.range framework.subtractionScaleValueAt) domain openScales connected allRunning
      reference ⟨witness, rfl⟩ contactNonzero
    simp only [mass, axial, decay] at reconstruction
    have finiteDomain : finite.AdmissibleOn framework.pionMassValue
        (framework.momentumValue momentum) (Set.range framework.subtractionScaleValueAt) :=
      ⟨⟨by change 0 < framework.nucleonMassValue; rw [← mass]; exact domain.1.1,
        by change 0 < framework.pionDecayConstantValue; rw [← decay]; exact domain.1.2⟩, domain.2⟩
    refine ⟨singlet, jet.couplings.c0 reference, jet.firstC0 reference,
      jet.couplings.c2 reference, jet.couplings.d2 reference, witness,
      finiteDomain, openScales, connected, ?_, ?_, contactNonzero, ?_⟩
    · exact fun scale => (reconstruction _ ⟨scale, rfl⟩).1
    · change framework.pionAxialCouplingValue ≠ 0
      exact axial ▸ axialNonzero
    · intro scale
      obtain ⟨_, cSame, sSame, rSame, dSame⟩ := reconstruction _ ⟨scale, rfl⟩
      have predictions := jet.retained_predictions_eq_of_contact_values finite
        framework.pionMassValue (framework.momentumValue momentum) (framework.subtractionScaleValueAt scale)
        mass axial decay cSame sSame rSame dSame
      obtain ⟨withLeading, withoutLeading, withFirst, withoutFirst⟩ := readout scale
      exact ⟨withLeading.trans predictions.1, withoutLeading.trans predictions.1,
        withFirst.trans predictions.2.1, withoutFirst.trans predictions.2.2⟩

/-- Exact preservation of the former separately chosen scale-domain contract.
The two coverage clauses force that domain to be the image of the scale map;
the interacting real witness therefore has an abstract scale representative. -/
theorem pion_coefficient_calculation_iff_explicit_scale_coverage
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    framework.PionSubleadingCoefficientCalculationAt channel momentum ↔
      channel = framework.singletChannel ∧
      ∃ jet : PionAmplitudeJet, ∃ scales : Set Real, ∃ witness : Real,
        jet.couplings.mass = framework.nucleonMassValue ∧
        jet.couplings.axialCoupling = framework.pionInclusiveRetainedFlow.axialCoupling ∧
        jet.couplings.pionDecayConstant = framework.pionInclusiveRetainedFlow.pionDecayConstant ∧
        jet.AdmissibleOn framework.pionMassValue (framework.momentumValue momentum) scales ∧
        IsOpen scales ∧ IsPreconnected scales ∧
        (∀ mu ∈ scales, jet.RunsAt mu) ∧
        (∀ scale, framework.subtractionScaleValueAt scale ∈ scales) ∧
        (∀ mu ∈ scales, ∃ scale, framework.subtractionScaleValueAt scale = mu) ∧
        witness ∈ scales ∧ jet.couplings.axialCoupling ≠ 0 ∧ jet.couplings.c0 witness ≠ 0 ∧
        ∀ scale,
          framework.amplitudeExpansionCoefficient
            (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale momentum) 0 =
            jet.leadingCoefficient (framework.momentumValue momentum) (framework.subtractionScaleValueAt scale) ∧
          framework.amplitudeExpansionCoefficient
            (framework.truncatedAmplitudeValueWithoutTermAt framework.quarkMassContact channel scale momentum) 0 =
            jet.leadingCoefficient (framework.momentumValue momentum) (framework.subtractionScaleValueAt scale) ∧
          framework.amplitudeExpansionCoefficient
            (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale momentum) 1 =
            jet.firstCoefficient framework.pionMassValue (framework.momentumValue momentum)
              (framework.subtractionScaleValueAt scale) ∧
          framework.amplitudeExpansionCoefficient
            (framework.truncatedAmplitudeValueWithoutTermAt framework.quarkMassContact channel scale momentum) 1 =
            jet.withoutMassInsertion.firstCoefficient framework.pionMassValue (framework.momentumValue momentum)
              (framework.subtractionScaleValueAt scale) := by
  rw [framework.pion_coefficient_calculation_iff_calibrated_jet]
  constructor
  · rintro ⟨singlet, jet, witness, mass, axial, decay, domain, openScales,
      connected, running, axialNonzero, contactNonzero, readout⟩
    refine ⟨singlet, jet, Set.range framework.subtractionScaleValueAt,
      framework.subtractionScaleValueAt witness, mass, axial, decay, domain,
      openScales, connected, ?_, ?_, ?_, ⟨witness, rfl⟩,
      axialNonzero, contactNonzero, readout⟩
    · rintro mu ⟨scale, rfl⟩
      exact running scale
    · exact fun scale => ⟨scale, rfl⟩
    · exact fun _ member => member
  · rintro ⟨singlet, jet, scales, witness, mass, axial, decay, domain,
      openScales, connected, running, samplesInside, samplesCover,
      witnessInside, axialNonzero, contactNonzero, readout⟩
    have domainEq : scales = Set.range framework.subtractionScaleValueAt := by
      ext mu
      constructor
      · exact samplesCover mu
      · rintro ⟨scale, rfl⟩
        exact samplesInside scale
    obtain ⟨sample, sampleValue⟩ := samplesCover witness witnessInside
    refine ⟨singlet, jet, sample, mass, axial, decay, ?_, ?_, ?_,
      fun scale => running _ (samplesInside scale), axialNonzero, ?_, readout⟩
    · exact domainEq ▸ domain
    · exact domainEq ▸ openScales
    · exact domainEq ▸ connected
    · exact sampleValue ▸ contactNonzero

/-- The with/without conclusion is derived from the same graded calculation,
not supplied by a pair of scale-independence hypotheses. -/
theorem pion_coefficient_calculation_requires_the_mass_counterterm
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (calculation : framework.PionSubleadingCoefficientCalculationAt channel momentum) :
    framework.quarkMassCountertermRequired channel momentum := by
  exact (framework.pion_coefficient_argument_iff_selected_data channel momentum).2.2.mpr
    ((framework.pionCoefficientData channel).calculation_requires_mass_insertion momentum calculation.2)

/-- At the selected resummed regime both terms are assigned order p^0,
and graph V actually changes a first retained coefficient at a represented
scale. This is a formal-order statement, not a numerical lower bound on
its size relative to pion exchange at every subtraction scale. -/
def quarkMassCountertermNotSubdominantToOnePionExchange
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  framework.potentialPionAtSubleadingOrder channel scale momentum ∧
    framework.quarkMassCountertermAtSubleadingOrder
      channel scale momentum ∧
    ∃ evaluationScale,
      framework.amplitudeExpansionCoefficient
        (framework.truncatedAmplitudeValueWithTermAt
          framework.quarkMassContact channel evaluationScale momentum) 1 ≠
      framework.amplitudeExpansionCoefficient
        (framework.truncatedAmplitudeValueWithoutTermAt
          framework.quarkMassContact channel evaluationScale momentum) 1

/-- The counterterm truncation claim tested by footnote 3: graph V can be
omitted through the first correction throughout the subtraction-scale
domain, with all other data fixed. This is not a claim about every version
of Weinberg counting or a reparametrization that moves D2 into C0. -/
def weinbergPowerCountingConsistent
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) : Prop :=
  ∀ scale,
    framework.KSWMixedExpansionAt channel scale momentum →
      framework.potentialPionAtSubleadingOrder
          channel scale momentum →
        ∀ evaluationScale, framework.amplitudesAgreeThrough
          (framework.truncatedAmplitudeValueWithTermAt
            framework.quarkMassContact channel evaluationScale momentum)
          (framework.truncatedAmplitudeValueWithoutTermAt
            framework.quarkMassContact channel evaluationScale momentum) 1

/-- The scale-cancellation argument forces a nonzero retained insertion
somewhere in the represented scale domain. It does not require nonzero D2
at each scale: the finite contact value can vanish at a chosen subtraction
point while its inhomogeneous running is still essential. -/
theorem pion_coefficient_calculation_exposes_a_nonzero_mass_insertion
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (calculation : framework.PionSubleadingCoefficientCalculationAt channel momentum) :
    ∃ evaluationScale,
      framework.amplitudeExpansionCoefficient
        (framework.truncatedAmplitudeValueWithTermAt
          framework.quarkMassContact channel evaluationScale momentum) 1 ≠
      framework.amplitudeExpansionCoefficient
        (framework.truncatedAmplitudeValueWithoutTermAt
          framework.quarkMassContact channel evaluationScale momentum) 1 := by
  exact (framework.pionCoefficientData channel).calculation_exposes_a_nonzero_insertion
    momentum calculation.2

def WeinbergCountingFailureAt
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  framework.quarkMassCountertermRequired channel momentum ∧
    framework.quarkMassCountertermNotSubdominantToOnePionExchange
      channel scale momentum ∧
    ¬framework.weinbergPowerCountingConsistent channel momentum

def truncatedAmplitudeScaleIndependentThroughSubleading
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) : Prop :=
  framework.subleadingAmplitudeScaleIndependentWith
    framework.quarkMassContact channel momentum

/--
Printed equations (3)-(4): subtract the three-dimensional pole and retain the
PDS-subtracted loop formula. Its zero-power instance is derived downstream.
The channel index is retained for the source-route API; the imported formula
already quantifies over all channels in the selected readout.
-/
def PDSLoopCalculation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (_channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  framework.pionlessMomentum momentum →
    framework.pdsSubtractionAt scale →
      framework.EquationFivePDSLoopFormulaAt

/-- Printed equation (5), author TeX label 6: sum the required bubble chain
using the PDS-subtracted loop. -/
def BubbleResummationCalculation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  framework.largeScatteringLength channel →
    framework.bubbleChainRequired channel scale momentum →
      framework.pdsLoopIntegralObtained channel scale momentum →
        framework.EquationSixPDSAmplitudeFormulaAt

/-- The source's elastic-channel and observable normalization, consuming the
previously obtained bubble formula. The real observable is the finite phase
function p cot(delta), with its inverse-amplitude identification imported from
printed equation (7). Its contact expression and scalar unitarity are derived,
not supplied again. The inverse readout is restricted to nonzero contact. -/
def PionlessUnitarityCalculation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  framework.EquationSixPDSAmplitudeFormulaAt →
      framework.pionlessPDSFormulaReadout.ElasticContactDomainAt
        channel scale momentum ∧
        (framework.pionlessPDSFormulaReadout.scaledContactValueAt
            channel scale momentum ≠ 0 →
          (framework.momentumTimesPhaseShiftCotangentValueAt channel momentum : Complex) =
            Complex.I *
                (framework.pionlessPDSFormulaReadout.momentumValueAt momentum : Complex) +
              (framework.pionlessPDSFormulaReadout.reducedAmplitudeValueAt
                channel scale momentum)⁻¹)

/-- Exact accounting for the old contract: the new normalization contract is
equivalent only after retaining the upstream supply of the bubble formula.
This removes a duplicate supplier, not an independent physical assumption. -/
theorem observable_normalization_and_upstream_formula_iff_contact_readout
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    ((framework.pdsAmplitudeObtained channel scale momentum →
        framework.EquationSixPDSAmplitudeFormulaAt) ∧
      framework.PionlessUnitarityCalculation channel scale momentum) ↔
    (framework.pdsAmplitudeObtained channel scale momentum →
      framework.EquationSixPDSAmplitudeFormulaAt ∧
        framework.pionlessPDSFormulaReadout.ElasticContactDomainAt
          channel scale momentum ∧
        (framework.pionlessPDSFormulaReadout.scaledContactValueAt
            channel scale momentum ≠ 0 →
          framework.momentumTimesPhaseShiftCotangentValueAt channel momentum =
            framework.pionlessPDSFormulaReadout.contactEffectiveRangeValueAt
              channel scale momentum)) := by
  constructor
  · rintro ⟨upstream, normalization⟩ amplitude
    have formula := upstream amplitude
    obtain ⟨domain, observable⟩ := normalization formula
    refine ⟨formula, domain, ?_⟩
    intro nonzero
    exact Complex.ofReal_injective ((observable nonzero).trans
      (framework.pionlessPDSFormulaReadout.nonzero_contact_recovers_source_inverse_amplitude
        channel scale momentum formula.2 domain.2 nonzero))
  · intro old
    refine ⟨fun amplitude => (old amplitude).1, ?_⟩
    intro formula
    have amplitude : framework.pdsAmplitudeObtained channel scale momentum := by
      refine ⟨(formula.2.2.2 channel scale momentum).1, ?_⟩
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [(formula.2.2.2 channel scale momentum).2]
      dsimp only [pdsAmplitudeFormulaValue]
      ring
    obtain ⟨_, domain, phase⟩ := old amplitude
    refine ⟨domain, ?_⟩
    intro nonzero
    rw [phase nonzero]
    exact (framework.pionlessPDSFormulaReadout.nonzero_contact_recovers_source_inverse_amplitude
      channel scale momentum formula.2 domain.2 nonzero).symm

/--
The effective-range matching and RG calculation following equations (7)-(11).
It supplies observable/contact families rather than the desired equation-(11)
values. Those values and actual derivatives are derived from the families.
Full-amplitude scale independence remains an imported output: a threshold
identity alone does not constrain an arbitrary prediction momentum. There is
no parallel abstract beta or running-solution output to supply independently.
-/
def PionlessRGCalculation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  framework.pdsAmplitudeObtained channel scale momentum →
    framework.effectiveRangeDataMatched channel →
      framework.physicalAmplitudeRequiredScaleIndependent channel momentum →
        framework.PionlessObservableMatchingAt channel ∧
          framework.pionlessAmplitudeScaleIndependent channel momentum

/--
The enhanced-regime inputs now identify the contact/order labels with the
explicit diagram interpretation and supply the two displayed amplitude
formulas as a separate bubble-sum calculation. The mixed treatment conclusion
is no longer an imported output. The API interpretation is required only
through the first correction, not at every higher order. It commits to assigned
enhanced orders; validity of higher-contact scaling and quantitative omitted
terms are not derived by this contract.
-/
def LargeScatteringLengthPowerCountingCalculation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  framework.largeScatteringLength channel →
    framework.pdsSubtractionAt scale →
      framework.scaleComparableToMomentum scale momentum →
        framework.loopHasOrderMomentum scale momentum →
          framework.couplingScalingEstablished channel scale momentum →
            ∃ contact : Nat -> Term, ∃ order : Int -> Order,
              contact 0 = framework.leadingContact ∧
              contact 1 = framework.firstCorrection ∧
              order (-1) = framework.leadingOrder ∧
              order 0 = framework.subleadingOrder ∧
              ContactPowerCounting.InterpretsContactCountingAt framework.powerCounting
                contact order (framework.regimeOf channel scale momentum)
                (framework.pionlessContactOrderAt channel scale momentum)
                (framework.pionlessBubbleLoopOrderAt scale momentum) ∧
              (framework.pionlessContactExpansionReadoutAt channel scale momentum).EquationThirteenAt

/--
For a natural scattering length, ordinary minimal subtraction supports the
usual perturbative momentum expansion when `p / Lambda` is small.
-/
def NaturalMSPowerCountingCalculation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  framework.naturalScatteringLength channel →
    framework.minimalSubtractionAt scale →
      framework.momentumSmallComparedWithShortRangeScale
          channel momentum →
        framework.ordinaryMSCountingValid channel momentum

/--
For an unnaturally large scattering length at `mu = 0`, the source requires
the narrower window `p << 1 / |a|`; it does not supply a converse theorem of
full EFT accuracy. The range calculation supplies a necessary condition over
the selected pionless domain and an actual momentum outside that window.
The excluded-validity conclusion is then derived by contraposition.
-/
def LargeLengthMSRestrictionCalculation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) : Prop :=
  framework.largeScatteringLength channel →
    framework.minimalSubtractionAt scale →
      (forall momentum, framework.pionlessMomentum momentum ->
        framework.ordinaryMSCountingValid channel momentum ->
          framework.momentumSmallComparedWithInverseScatteringLength channel momentum) /\
      (exists momentum, framework.pionlessMomentum momentum /\
        Not (framework.momentumSmallComparedWithInverseScatteringLength channel momentum))

/--
The explicit-pion calculation at momentum of order the pion mass. The D2
operator is required at the same order as one-pion exchange. The retained
coefficient formulas and their interpretation are supplied; their with/without
scale-invariance verdicts and nonzero retained insertion are derived downstream.
The same contact values serve the whole declared pion-scale momentum family;
they cannot be selected afresh for the momentum at this source-route call.
The two abstract order assignments remain explicit interpretation inputs.
-/
def ExplicitPionSubleadingCalculation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  framework.pionScaleMomentum momentum →
    framework.KSWMixedExpansionAt channel scale momentum →
      framework.potentialPionAtSubleadingOrder channel scale momentum ∧
        framework.radiationPionsAbsentAtSubleadingOrder channel momentum ∧
        framework.logarithmicScaleDependenceAtSubleadingOrder
          channel momentum ∧
        framework.PionSubleadingCoefficientFamily channel ∧
        framework.quarkMassCountertermAtSubleadingOrder
          channel scale momentum ∧
        framework.pionInclusiveRGControlledCouplings ∧
        framework.subleadingAmplitudeComplete channel scale momentum ∧
        framework.PionCountertermInsertionAt channel momentum

/--
The full-amplitude scale-independence claim remains an imported physics
input. Completeness already states equality of the retained coefficients
with the full ones, so the low-order residual is no longer supplied again.
-/
def ScaleCancellationCalculation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  framework.pionInclusiveRGControlledCouplings →
    framework.subleadingAmplitudeComplete channel scale momentum →
      framework.fullAmplitudeScaleIndependent channel momentum

/-- The former output pair is recovered only after the old completeness
marker is identified with the actual coefficient condition. Arbitrary
uninterpreted verdicts are not preserved by this semantic repair. -/
theorem scale_cancellation_iff_identified_legacy_contract
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (legacyComplete : Prop)
    (meaning : legacyComplete ↔ framework.subleadingAmplitudeComplete channel scale momentum) :
    framework.ScaleCancellationCalculation channel scale momentum ↔
      (framework.pionInclusiveRGControlledCouplings -> legacyComplete ->
        framework.fullAmplitudeScaleIndependent channel momentum ∧
          (framework.pionAmplitudeScaleExpansion channel momentum).OmittedBeyondSubleadingAt) := by
  constructor
  · intro calculation running legacy
    have complete := meaning.mp legacy
    exact ⟨calculation running complete,
      (framework.subleading_complete_iff_omitted_coefficients_vanish channel scale momentum).mp complete⟩
  · intro calculation running complete
    exact (calculation running (meaning.mpr complete)).1

/-- The fit uses the framework's existing physical constants. Only its four
graded contact functions are selected separately; these are not identified
with the full nominal RG trajectories. -/
def singletFitJet
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) : PionAmplitudeJet :=
  framework.pionCoefficientJet
    (framework.singletFitLeadingC0 fit) (framework.singletFitFirstC0 fit)
    (framework.singletFitC2 fit) (framework.singletFitD2 fit)

/-- Identify the fitted retained model, its reported contact values at one
subtraction scale, and its formal coefficient readout. This does not equate
nominal and graded RG trajectories or assert an all-momentum error bound.
The displayed C0 value is c+s at this scale, not c alone. -/
def SingletFitCoefficientReadbackAt
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel) (scale : Scale) (momentum : Momentum) : Prop :=
  let jet := framework.singletFitJet fit
  let mu := framework.subtractionScaleValueAt scale
  channel = framework.singletChannel ∧
    0 < framework.pionMassValue ∧ 0 < framework.momentumValue momentum ∧ 0 < mu ∧
    jet.couplings.PhysicalAt ∧
    jet.couplings.c0 mu + jet.firstC0 mu =
      framework.couplingValueAsReal (framework.pionInclusiveCouplingValueAt framework.c0 scale) ∧
    jet.couplings.c2 mu =
      framework.couplingValueAsReal (framework.pionInclusiveCouplingValueAt framework.c2 scale) ∧
    jet.couplings.d2 mu =
      framework.couplingValueAsReal (framework.pionInclusiveCouplingValueAt framework.d2 scale) ∧
    ∀ q : Momentum, 0 < framework.momentumValue q ->
      framework.amplitudeExpansionCoefficient
        (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale q) 0 =
          jet.leadingCoefficient (framework.momentumValue q) mu ∧
      framework.amplitudeExpansionCoefficient
        (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale q) 1 =
          jet.firstCoefficient framework.pionMassValue (framework.momentumValue q) mu

/-- Equal subleading contact combinations give equal complete retained
coefficients, with the other fitted data fixed. This is a computed model
property, not a stored fit verdict. -/
def amplitudeUsesOnlyPionMassCombinationThrough
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (leading massContact : Coupling) (channel : Channel)
    (scale : Scale) (momentum : Momentum) (order : Order) : Prop :=
  leading = framework.c0 ∧ massContact = framework.d2 ∧ order = framework.subleadingOrder ∧
    framework.SingletFitCoefficientReadbackAt fit channel scale momentum ∧
    ∀ s d s' d' : Real,
      s + d * framework.pionMassValue ^ 2 = s' + d' * framework.pionMassValue ^ 2 ->
      ∀ p > 0,
        ((framework.singletFitJet fit).withSubleadingContacts s d).firstCoefficient
            framework.pionMassValue p (framework.subtractionScaleValueAt scale) =
        ((framework.singletFitJet fit).withSubleadingContacts s' d').firstCoefficient
            framework.pionMassValue p (framework.subtractionScaleValueAt scale)

/-- Distinct numerical C0 and D2 values at the selected fit scale give the
same retained prediction curve. The replacements are local fit parameters,
not constant RG trajectories or a claim of indistinguishability beyond p^0. -/
def individualFitValuesNotSeparatelyMeaningfulThrough
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (leading massContact : Coupling) (channel : Channel)
    (scale : Scale) (momentum : Momentum) (order : Order) : Prop :=
  let jet := framework.singletFitJet fit
  let mu := framework.subtractionScaleValueAt scale
  leading = framework.c0 ∧ massContact = framework.d2 ∧ order = framework.subleadingOrder ∧
    framework.SingletFitCoefficientReadbackAt fit channel scale momentum ∧
    ∃ s d : Real,
      jet.couplings.c0 mu + s ≠
        framework.couplingValueAsReal (framework.pionInclusiveCouplingValueAt framework.c0 scale) ∧
      d ≠ framework.couplingValueAsReal (framework.pionInclusiveCouplingValueAt framework.d2 scale) ∧
      ∀ q : Momentum, 0 < framework.momentumValue q ->
        (jet.withSubleadingContacts s d).leadingCoefficient (framework.momentumValue q) mu =
          framework.amplitudeExpansionCoefficient
            (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale q) 0 ∧
        (jet.withSubleadingContacts s d).firstCoefficient
            framework.pionMassValue (framework.momentumValue q) mu =
          framework.amplitudeExpansionCoefficient
            (framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale q) 1

/-- Reconstruction preserves the entire old jet exactly when its constants
are calibrated and its four contact functions are the selected functions.
This preserves every property of that jet, not only one amplitude sample. -/
theorem singlet_fit_jet_eq_iff_calibrated_data
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (old : PionAmplitudeJet) :
    old = framework.singletFitJet fit ↔
      old.couplings.mass = framework.nucleonMassValue ∧
      old.couplings.axialCoupling = framework.pionInclusiveRetainedFlow.axialCoupling ∧
      old.couplings.pionDecayConstant = framework.pionInclusiveRetainedFlow.pionDecayConstant ∧
      old.couplings.c0 = framework.singletFitLeadingC0 fit ∧
      old.firstC0 = framework.singletFitFirstC0 fit ∧
      old.couplings.c2 = framework.singletFitC2 fit ∧
      old.couplings.d2 = framework.singletFitD2 fit := by
  exact framework.pion_coefficient_jet_eq_iff_calibrated_data _ _ _ _ old

theorem singlet_fit_readback_derives_the_contact_combination
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel) (scale : Scale) (momentum : Momentum)
    (readback : framework.SingletFitCoefficientReadbackAt fit channel scale momentum) :
    framework.amplitudeUsesOnlyPionMassCombinationThrough
      fit framework.c0 framework.d2 channel scale momentum framework.subleadingOrder := by
  refine ⟨rfl, rfl, rfl, readback, ?_⟩
  intro s d s' d' combination p positive
  exact ((framework.singletFitJet fit).subleading_contact_prediction_eq_iff_combination_eq
    framework.pionMassValue p (framework.subtractionScaleValueAt scale) s d s' d' positive).mpr combination

def SingletFitCalculation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (scale : Scale) (momentum : Momentum) : Prop :=
  framework.subleadingAmplitudeComplete channel scale momentum →
    framework.fitUsesNijmegenPhaseShifts fit channel →
      framework.fitOptimizedThroughTwoHundredMeV fit →
        framework.leadingCouplingNearLargeLengthValue fit ∧
          framework.derivativeCouplingHasExpectedSize fit ∧
          framework.SingletFitCoefficientReadbackAt fit channel scale momentum ∧
            framework.phaseShiftAgreementGood fit channel ∧
            framework.subleadingLeadingRatioAtLeastHalfAboveHundredMeV
              fit channel

/--
KSW's parenthetical after the numerical fit does not identify the two quoted
couplings separately. Through the computed order, the amplitude can instead
be written using the `C0 + D2 m_pi^2` combination; this is the explicit
bridge to the paper's non-separate-meaning qualification.
-/
def C0D2CombinationInterpretation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (scale : Scale) (momentum : Momentum) : Prop :=
  framework.amplitudeUsesOnlyPionMassCombinationThrough
      fit framework.c0 framework.d2 channel scale momentum
        framework.subleadingOrder →
    framework.individualFitValuesNotSeparatelyMeaningfulThrough
      fit framework.c0 framework.d2 channel scale momentum
        framework.subleadingOrder

/-- The interpretation bridge follows from the actual fitted amplitude
invariance and calibrated readout. It is not an additional source input. -/
theorem c0_d2_combination_interpretation_is_derived
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel) (scale : Scale) (momentum : Momentum) :
    framework.C0D2CombinationInterpretation fit channel scale momentum := by
  rintro ⟨leading, massContact, order, readback, invariant⟩
  refine ⟨leading, massContact, order, readback, ?_⟩
  obtain ⟨_channel, massive, _momentum, _scale, _physical,
    c0Value, _c2Value, d2Value, values⟩ := readback
  let jet := framework.singletFitJet fit
  let mu := framework.subtractionScaleValueAt scale
  let m := framework.pionMassValue
  refine ⟨jet.firstC0 mu - m ^ 2, jet.couplings.d2 mu + 1, ?_, ?_, ?_⟩
  · rw [← c0Value]
    have square : 0 < m ^ 2 := sq_pos_of_pos massive
    change jet.couplings.c0 mu + (jet.firstC0 mu - m ^ 2) ≠
      jet.couplings.c0 mu + jet.firstC0 mu
    linarith
  · rw [← d2Value]
    change jet.couplings.d2 mu + 1 ≠ jet.couplings.d2 mu
    linarith
  · intro q positive
    refine ⟨(values q positive).1.symm, ?_⟩
    have same := invariant (jet.firstC0 mu - m ^ 2) (jet.couplings.d2 mu + 1)
      (jet.firstC0 mu) (jet.couplings.d2 mu) (by dsimp [m]; ring)
      (framework.momentumValue q) positive
    exact same.trans ((jet.evaluating_current_subleading_contacts_preserves_prediction
      m (framework.momentumValue q) mu).trans (values q positive).2.symm)

/--
The authors interpret the expected fitted coupling sizes as channel-scoped
support for the expansion. This bridge is distinct from the numerical fit.
-/
def FitValidityInterpretation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel) : Prop :=
  framework.leadingCouplingNearLargeLengthValue fit →
    framework.derivativeCouplingHasExpectedSize fit →
      framework.fitSuggestsExpansionValid fit channel

def HighMomentumTruncationAssessment
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel) : Prop :=
  framework.subleadingLeadingRatioAtLeastHalfAboveHundredMeV fit channel →
    ¬framework.neglectedQuadraticTermsControlledAboveHundredMeV fit channel

/--
The paper's selected subleading amplitude, high-momentum fit, and omitted-term
assessment interpreted in the shared truncation vocabulary. Exact equalities
keep the context scoped to the channel, scale, momentum, regime, and order
chosen here.
-/
def highMomentumTruncationContext
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel) (scale : Scale) (momentum : Momentum) :
    EffectiveTheory.TruncationAssessmentContext Order Regime where
  calculationCompleteAt := fun truncation regime =>
    truncation = framework.subleadingOrder ∧
      regime = framework.regimeOf channel scale momentum ∧
        framework.subleadingAmplitudeComplete channel scale momentum
  remainderControlledAt := fun truncation regime =>
    truncation = framework.subleadingOrder ∧
      regime = framework.regimeOf channel scale momentum ∧
        framework.neglectedQuadraticTermsControlledAboveHundredMeV fit channel
  empiricallyAdequateAt := fun truncation regime =>
    truncation = framework.subleadingOrder ∧
      regime = framework.regimeOf channel scale momentum ∧
        framework.phaseShiftAgreementGood fit channel

/-- At order `p⁻¹`, only the `S -> S` matrix component may be nonzero. -/
def leadingCoupledAmplitudeOnlySComponent
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) : Prop :=
  forall momentum,
    framework.formulaCoupledAmplitudeValueAt channel momentum .sToD framework.leadingOrder = 0 /\
    framework.formulaCoupledAmplitudeValueAt channel momentum .dToS framework.leadingOrder = 0 /\
    framework.formulaCoupledAmplitudeValueAt channel momentum .dToD framework.leadingOrder = 0

def leadingMixingAngleZero
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) : Prop :=
  forall momentum,
    framework.formulaCoupledPhaseObservableValueAt channel momentum .mixingAngle framework.leadingOrder = 0

def leadingDWavePhaseZero
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) : Prop :=
  forall momentum,
    framework.formulaCoupledPhaseObservableValueAt channel momentum .dWave framework.leadingOrder = 0

/-- The source normalization fixes S - 1 from the selected amplitude, mass
and momentum (author TeX lines 495-501). It does not fix phase representatives
or assert that a truncated amplitude is exactly unitary. -/
noncomputable def formulaCoupledSMatrixMinusIdentityValueAt
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum)
    (component : CoupledAmplitudeComponent) (order : Order) : Complex :=
  Complex.I *
      Complex.ofReal (framework.momentumValue momentum * framework.nucleonMassValue /
        (2 * Real.pi)) *
    framework.formulaCoupledAmplitudeValueAt channel momentum component order

/-- One amplitude family determines the normalized S - 1 family. Matching
its entries to the selected real phase observables remains a separate
requirement; neither phase branches nor nuclear applicability are derived. -/
noncomputable def coupledSMatrixFormulaReadout
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit) :
    CoupledSMatrixFormulaReadout Channel Momentum Order where
  nucleonMassValue := framework.nucleonMassValue
  momentumValueAt := framework.momentumValue
  amplitudeComponentValueAt := framework.formulaCoupledAmplitudeValueAt
  sMatrixMinusIdentityComponentValueAt := framework.formulaCoupledSMatrixMinusIdentityValueAt
  phaseObservableValueAt := framework.formulaCoupledPhaseObservableValueAt

/-- Full readout preservation, not merely preservation of a phase-zero
consequence. The former independent S - 1 family is fixed exactly by its
normalization once the other four data selections agree. -/
theorem coupled_readout_eq_generated_iff_normalized
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (old : CoupledSMatrixFormulaReadout Channel Momentum Order) :
    old = framework.coupledSMatrixFormulaReadout ↔
      old.nucleonMassValue = framework.nucleonMassValue ∧
      old.momentumValueAt = framework.momentumValue ∧
      old.amplitudeComponentValueAt = framework.formulaCoupledAmplitudeValueAt ∧
      old.phaseObservableValueAt = framework.formulaCoupledPhaseObservableValueAt ∧
      (∀ channel momentum component order,
        old.sMatrixMinusIdentityComponentValueAt channel momentum component order =
          old.amplitudeSideValueAt channel momentum component order) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  · rintro ⟨mass, momentum, amplitude, phase, normalized⟩
    have matrix : old.sMatrixMinusIdentityComponentValueAt =
        framework.formulaCoupledSMatrixMinusIdentityValueAt := by
      funext channel p component order
      simpa only [CoupledSMatrixFormulaReadout.amplitudeSideValueAt, mass, momentum,
        amplitude, formulaCoupledSMatrixMinusIdentityValueAt] using
        normalized channel p component order
    cases old
    simp_all only [coupledSMatrixFormulaReadout]

/--
KSW's displayed coupled-channel S-matrix formula, retained at the selected
coupled channel and declared order before it is used to extract leading phase
zeros.
-/
def DisplayedCoupledSMatrixFormulaAt
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (order : Order) : Prop :=
  framework.coupledSMatrixFormulaReadout.EquationCoupledSMatrixAt channel order

/-- The generated normalization discharges only the duplicate matrix
readout. Positive mass and agreement with the entire phase matrix remain. -/
theorem displayed_coupled_formula_iff_phase_matrix
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (order : Order) :
    framework.DisplayedCoupledSMatrixFormulaAt channel order ↔
      0 < framework.nucleonMassValue ∧
      (∀ momentum component,
        framework.formulaCoupledSMatrixMinusIdentityValueAt channel momentum component order =
          framework.coupledSMatrixFormulaReadout.phaseMatrixEntryValueAt
            channel momentum component order) := by
  constructor
  · rintro ⟨mass, entries⟩
    exact ⟨mass, fun momentum component => (entries momentum component).2⟩
  · rintro ⟨mass, entries⟩
    exact ⟨mass, fun momentum component => ⟨rfl, entries momentum component⟩⟩

/-- Preservation on one source channel/order does not require global
normalization of an old readout outside that selected slice. -/
theorem old_coupled_formula_iff_generated_and_normalized
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (old : CoupledSMatrixFormulaReadout Channel Momentum Order)
    (channel : Channel) (order : Order)
    (mass : old.nucleonMassValue = framework.nucleonMassValue)
    (momentum : old.momentumValueAt = framework.momentumValue)
    (amplitude : old.amplitudeComponentValueAt = framework.formulaCoupledAmplitudeValueAt)
    (phase : old.phaseObservableValueAt = framework.formulaCoupledPhaseObservableValueAt) :
    old.EquationCoupledSMatrixAt channel order ↔
      framework.DisplayedCoupledSMatrixFormulaAt channel order ∧
      (∀ p component, old.sMatrixMinusIdentityComponentValueAt channel p component order =
        old.amplitudeSideValueAt channel p component order) := by
  have amp (p : Momentum) (component : CoupledAmplitudeComponent) :
      old.amplitudeSideValueAt channel p component order =
        framework.formulaCoupledSMatrixMinusIdentityValueAt channel p component order := by
    simp only [CoupledSMatrixFormulaReadout.amplitudeSideValueAt, mass, momentum,
      amplitude, formulaCoupledSMatrixMinusIdentityValueAt]
  have phases (p : Momentum) (component : CoupledAmplitudeComponent) :
      old.phaseMatrixEntryValueAt channel p component order =
        framework.coupledSMatrixFormulaReadout.phaseMatrixEntryValueAt channel p component order := by
    simp only [CoupledSMatrixFormulaReadout.phaseMatrixEntryValueAt, phase,
      coupledSMatrixFormulaReadout]
  rw [framework.displayed_coupled_formula_iff_phase_matrix channel order]
  constructor
  · rintro ⟨positive, entries⟩
    refine ⟨⟨?_, ?_⟩, fun p component => (entries p component).1⟩
    · simpa only [CoupledSMatrixFormulaReadout.PositiveMassAt, mass] using positive
    · intro p component
      rw [← amp p component, ← phases p component]
      exact (entries p component).1.symm.trans (entries p component).2
  · rintro ⟨⟨positive, entries⟩, normalized⟩
    refine ⟨?_, fun p component => ⟨normalized p component, ?_⟩⟩
    · simpa only [CoupledSMatrixFormulaReadout.PositiveMassAt, mass] using positive
    · exact (normalized p component).trans
        ((amp p component).trans ((entries p component).trans (phases p component).symm))

/--
The displayed coupled-channel S-matrix and a sufficient local phase convention.
The amplitude-zero to phase-zero implication is derived, not assumed here.
-/
def LeadingAmplitudeDeterminesPhaseCalculation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) : Prop :=
  framework.DisplayedCoupledSMatrixFormulaAt channel framework.leadingOrder /\
    framework.coupledSMatrixFormulaReadout.ZeroPhaseBranchAt channel framework.leadingOrder

/-- Cumulative calculation coverage includes every degree up to the
requested one, including known zero coefficients. Individual availability
remains source input; this definition does not validate their values. -/
def coupledObservableCalculatedThrough
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (observable : CoupledObservable) (degree : Nat) : Prop :=
  ∀ n, n <= degree -> framework.coupledPhaseCoefficientAvailable channel observable n

theorem coupled_coverage_is_downward_closed
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (observable : CoupledObservable) (lower upper : Nat)
    (bound : lower <= upper)
    (covered : framework.coupledObservableCalculatedThrough channel observable upper) :
    framework.coupledObservableCalculatedThrough channel observable lower := by
  intro n hn
  exact covered n (hn.trans bound)

theorem coupled_coverage_successor_iff
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (observable : CoupledObservable) (degree : Nat) :
    framework.coupledObservableCalculatedThrough channel observable (degree + 1) ↔
      framework.coupledObservableCalculatedThrough channel observable degree ∧
      framework.coupledPhaseCoefficientAvailable channel observable (degree + 1) := by
  constructor
  · intro covered
    exact ⟨framework.coupled_coverage_is_downward_closed channel observable degree (degree + 1)
      (by omega) covered, covered (degree + 1) le_rfl⟩
  · rintro ⟨covered, next⟩ n hn
    by_cases before : n <= degree
    · exact covered n before
    · have last : n = degree + 1 := by omega
      simpa only [last] using next

/-- Reading an old cumulative predicate as the pointwise input preserves
every degree exactly when that old predicate was downward closed. Arbitrary
old flags with holes do not have the intended cumulative meaning. -/
theorem coupled_coverage_matches_input_iff_downward_closed
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (observable : CoupledObservable) :
    (∀ degree, framework.coupledObservableCalculatedThrough channel observable degree ↔
      framework.coupledPhaseCoefficientAvailable channel observable degree) ↔
    (∀ lower upper, lower <= upper ->
      framework.coupledPhaseCoefficientAvailable channel observable upper ->
      framework.coupledPhaseCoefficientAvailable channel observable lower) := by
  constructor
  · intro agreement lower upper bound available
    exact (agreement upper).mpr available lower bound
  · intro downward degree
    exact ⟨fun covered => covered degree le_rfl,
      fun available n hn => downward n degree hn available⟩

def subleadingSPhaseCalculated
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) : Prop :=
  framework.coupledObservableCalculatedThrough
    channel .sWave (CoupledObservable.sWave.leadingPhaseDegree + 1)

def mixingAndDWaveOnlyLeadingOrder
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) : Prop :=
  framework.coupledObservableCalculatedThrough
      channel .mixingAngle CoupledObservable.mixingAngle.leadingPhaseDegree ∧
    ¬framework.coupledObservableCalculatedThrough
      channel .mixingAngle (CoupledObservable.mixingAngle.leadingPhaseDegree + 1) ∧
    framework.coupledObservableCalculatedThrough
      channel .dWave CoupledObservable.dWave.leadingPhaseDegree ∧
    ¬framework.coupledObservableCalculatedThrough
      channel .dWave (CoupledObservable.dWave.leadingPhaseDegree + 1)

/--
The paper does not provide a complete analytic order-`p⁰` formula for every
entry of the coupled amplitude matrix.
-/
def analyticSubleadingCoupledFormulaDeferred
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) : Prop :=
  ¬∀ component,
    framework.analyticCoupledAmplitudeFormulaProvided
      channel component framework.subleadingOrder

def coupledSPhaseFitted
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel) : Prop :=
  framework.fitUsesCoupledObservable fit channel .sWave

/--
After fitting the `S`-wave phase, the leading mixing-angle and `D`-wave
predictions require no additional fit parameters.
-/
def mixingAndDWaveParameterFreeAtDeclaredOrder
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel) : Prop :=
  ¬framework.requiresAdditionalFitParameterAt
      fit channel .mixingAngle CoupledObservable.mixingAngle.leadingPhaseDegree ∧
    ¬framework.requiresAdditionalFitParameterAt
      fit channel .dWave CoupledObservable.dWave.leadingPhaseDegree

def CoupledChannelCalculation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel) : Prop :=
  framework.largeScatteringLength channel →
    framework.coupledPowerCountingAnalogous channel →
      framework.leadingCoupledAmplitudeOnlySComponent channel ∧
        framework.LeadingAmplitudeDeterminesPhaseCalculation channel ∧
        framework.subleadingSPhaseCalculated channel ∧
        framework.mixingAndDWaveOnlyLeadingOrder channel ∧
        framework.analyticSubleadingCoupledFormulaDeferred channel ∧
        framework.coupledSPhaseFitted fit channel ∧
        framework.mixingAndDWaveParameterFreeAtDeclaredOrder fit channel

theorem pds_subtraction_yields_loop_integral
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionless : framework.pionlessMomentum momentum)
    (pds : framework.pdsSubtractionAt scale)
    (calculation :
      framework.PDSLoopCalculation channel scale momentum) :
    framework.pdsLoopIntegralObtained channel scale momentum := by
  have formula := calculation pionless pds
  have zeroPower := formula.2.2.2 0 channel scale momentum
  simpa only [PionlessPDSFormulaReadout.pdsLoopRightHandSideValueAt,
    pionlessPDSFormulaReadout, pow_zero, Complex.ofReal_one, one_mul, neg_mul,
    pdsLoopIntegralObtained] using zeroPower

theorem pds_loop_calculation_retains_equation_five_formula
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionless : framework.pionlessMomentum momentum)
    (pds : framework.pdsSubtractionAt scale)
    (calculation :
      framework.PDSLoopCalculation channel scale momentum) :
    framework.EquationFivePDSLoopFormulaAt :=
  calculation pionless pds

theorem bubble_chain_and_loop_yield_full_amplitude
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (largeLength : framework.largeScatteringLength channel)
    (bubbleOrders : framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
      framework.pionlessBubbleLoopOrderAt scale momentum = 1)
    (loop :
      framework.pdsLoopIntegralObtained channel scale momentum)
    (calculation :
      framework.BubbleResummationCalculation channel scale momentum) :
    framework.pdsAmplitudeObtained channel scale momentum := by
  have formula := calculation largeLength
    ((framework.bubble_chain_required_iff_source_orders channel scale momentum).mpr bubbleOrders) loop
  refine ⟨(formula.2.2.2 channel scale momentum).1, ?_⟩
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [(formula.2.2.2 channel scale momentum).2]
  dsimp only [pdsAmplitudeFormulaValue]
  ring

theorem bubble_resummation_retains_equation_six_formula
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (largeLength : framework.largeScatteringLength channel)
    (bubbleOrders : framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
      framework.pionlessBubbleLoopOrderAt scale momentum = 1)
    (loop :
      framework.pdsLoopIntegralObtained channel scale momentum)
    (calculation :
      framework.BubbleResummationCalculation channel scale momentum) :
    framework.EquationSixPDSAmplitudeFormulaAt :=
  calculation largeLength
    ((framework.bubble_chain_required_iff_source_orders channel scale momentum).mpr bubbleOrders) loop

theorem pds_amplitude_has_unitary_s_wave_form
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (formula : framework.EquationSixPDSAmplitudeFormulaAt)
    (calculation :
      framework.PionlessUnitarityCalculation channel scale momentum) :
    framework.amplitudeConsistentWithUnitarity
      channel scale momentum := by
  obtain ⟨domain, observable⟩ := calculation formula
  refine ⟨formula, domain,
    framework.pionlessPDSFormulaReadout.equation_six_with_real_contact_proves_elastic_unitarity
      channel scale momentum formula.2 domain,
    ?_⟩
  intro nonzero
  exact Complex.ofReal_injective ((observable nonzero).trans
    (framework.pionlessPDSFormulaReadout.nonzero_contact_recovers_source_inverse_amplitude
      channel scale momentum formula.2 domain.2 nonzero))

/-- Observable matching constrains the same contact that produced the bubble
amplitude. This is pointwise, with the entire ERE remainder retained; no
coefficient identity, naturalness, or remainder bound follows from it alone. -/
theorem pionless_observable_matching_constrains_the_bubble_contact
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (unitarity : framework.amplitudeConsistentWithUnitarity channel scale momentum)
    (nonzero : framework.pionlessPDSFormulaReadout.scaledContactValueAt
      channel scale momentum ≠ 0) :
    ((framework.scatteringLength channel)⁻¹ -
      framework.pionlessPDSFormulaReadout.subtractionScaleValueAt scale -
      (1 / 2 : Real) * framework.effectiveRange channel * framework.momentumValue momentum ^ 2 -
      framework.effectiveRangeExpansionRemainderAt channel momentum) *
      framework.pionlessPDSFormulaReadout.scaledContactValueAt channel scale momentum = 1 := by
  have relation := (unitarity.2.2.2 nonzero).symm.trans
    (framework.effective_range_remainder_reconstructs_observable channel momentum)
  unfold PionlessPDSFormulaReadout.contactEffectiveRangeValueAt
    effectiveRangeExpansionValueAt at relation
  have inverse : (framework.scatteringLength channel)⁻¹ -
      framework.pionlessPDSFormulaReadout.subtractionScaleValueAt scale -
      (1 / 2 : Real) * framework.effectiveRange channel * framework.momentumValue momentum ^ 2 -
      framework.effectiveRangeExpansionRemainderAt channel momentum =
      (framework.pionlessPDSFormulaReadout.scaledContactValueAt channel scale momentum)⁻¹ := by
    linarith
  rw [inverse, inv_mul_cancel₀ nonzero]

theorem pionless_unitarity_realizes_actual_nonvacuous_elastic_s_wave
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (unitarity : framework.amplitudeConsistentWithUnitarity channel scale momentum)
    (positive : 0 < framework.pionlessPDSFormulaReadout.momentumValueAt momentum)
    (nonzero : framework.pionlessPDSFormulaReadout.scaledContactValueAt
      channel scale momentum ≠ 0) :
    PhysicsLogic.Framework.ElasticSWave.NonvacuousElasticSWaveAt
      (framework.momentumTimesPhaseShiftCotangentValueAt channel momentum)
      (framework.pionlessPDSFormulaReadout.momentumValueAt momentum)
      (framework.pionlessPDSFormulaReadout.reducedAmplitudeValueAt channel scale momentum) := by
  rw [unitarity.2.2.2 nonzero]
  have amplitude :=
    (framework.pionlessPDSFormulaReadout.equation_six_recovers_actual_reduced_contact_amplitude
      channel scale momentum unitarity.1.2 unitarity.2.1.2).trans
      (PhysicsLogic.Framework.ElasticSWave.nonzero_contact_recovers_effective_range_function
        _ _ _ nonzero)
  exact ⟨positive, amplitude⟩

theorem pds_bubble_resummation_yields_pionless_amplitude
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionless : framework.pionlessMomentum momentum)
    (largeLength : framework.largeScatteringLength channel)
    (pds : framework.pdsSubtractionAt scale)
    (bubbleOrders : framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
      framework.pionlessBubbleLoopOrderAt scale momentum = 1)
    (loopCalculation :
      framework.PDSLoopCalculation channel scale momentum)
    (resummationCalculation :
      framework.BubbleResummationCalculation channel scale momentum)
    (unitarityCalculation :
      framework.PionlessUnitarityCalculation channel scale momentum) :
    framework.pdsLoopIntegralObtained channel scale momentum ∧
      framework.pdsAmplitudeObtained channel scale momentum ∧
      framework.amplitudeConsistentWithUnitarity channel scale momentum := by
  have loop :=
    framework.pds_subtraction_yields_loop_integral
      channel scale momentum pionless pds loopCalculation
  have amplitude :=
    framework.bubble_chain_and_loop_yield_full_amplitude
      channel scale momentum largeLength bubbleOrders loop
        resummationCalculation
  have formula := framework.bubble_resummation_retains_equation_six_formula
    channel scale momentum largeLength bubbleOrders loop resummationCalculation
  exact
    ⟨loop, amplitude,
      framework.pds_amplitude_has_unitary_s_wave_form
        channel scale momentum formula unitarityCalculation⟩

def selectedPionlessPDSSystem
    (channel : Channel) (scale : Scale) :
    PionlessPDSTwoNucleonSystem Channel Scale :=
  { nucleonCount := 2
    channel := channel
    subtractionScale := scale }

/--
Raw paper-local inputs constituting KSW's pionless PDS derivation. The token
retains the low-momentum and large-length setup, PDS subtraction, the selected
leading-contact and loop exponents, loop calculation, bubble sum, and unitarity
recovery. Unbounded leading bubble content is derived from the two exponents;
their physical scaling interpretation is still an input. No shared endpoint
or independently assignable bubble requirement is stored.
-/
def KSWLargeLengthResummationDerivationObtains
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    KSWLargeLengthResummationDerivation -> Prop
  | .pdsLoopBubbleChainAndUnitarityRecovery =>
      framework.pionlessMomentum momentum ∧
        framework.largeScatteringLength channel ∧
          framework.pdsSubtractionAt scale ∧
            (framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
              framework.pionlessBubbleLoopOrderAt scale momentum = 1) ∧
              framework.PDSLoopCalculation channel scale momentum ∧
                framework.BubbleResummationCalculation channel scale momentum ∧
                  framework.PionlessUnitarityCalculation channel scale momentum

/--
Shared large-scattering-length view of KSW's pionless PDS route.  The named
two-nucleon PDS system retains the channel and subtraction scale.  The
resummed object is the scale-indexed full amplitude, and the low-energy target
is the paper's PDS formula value together with the independent unitarity
check.
-/
noncomputable def toLargeScatteringLengthResummationContext
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    PhysicsLogic.Framework.LargeScatteringLengthResummationContext
      (PionlessPDSTwoNucleonSystem Channel Scale)
        Momentum Regime Complex Complex where
  selectedSystem := selectedPionlessPDSSystem channel scale
  selectedMomentum := momentum
  selectedRegime := framework.regimeOf channel scale momentum
  selectedResummedDescription :=
    framework.pionlessPDSFormulaReadout.pdsAmplitudeValueAt channel scale momentum
  selectedLowEnergyTarget :=
    framework.pdsAmplitudeFormulaValue channel scale momentum
  validity :=
    { validAt := fun systemMomentum regime =>
        systemMomentum.1 = selectedPionlessPDSSystem channel scale ∧
          regime =
              framework.regimeOf
                systemMomentum.1.channel
                  systemMomentum.1.subtractionScale systemMomentum.2 ∧
            framework.pionlessMomentum systemMomentum.2 ∧
              framework.pdsSubtractionAt
                systemMomentum.1.subtractionScale }
  largeTwoBodyScatteringLengthAt := fun system _ =>
    system = selectedPionlessPDSSystem channel scale ∧
      framework.largeScatteringLength system.channel
  allOrderTwoBodyResummationRequiredAt := fun description system momentum _ =>
    system = selectedPionlessPDSSystem channel scale ∧
      description =
          framework.pionlessPDSFormulaReadout.pdsAmplitudeValueAt
            system.channel system.subtractionScale momentum ∧
        framework.bubbleChainRequired system.channel system.subtractionScale momentum
  resummedDescriptionObtainedAt := fun result system momentum _ =>
    system = selectedPionlessPDSSystem channel scale ∧
      result =
          framework.pionlessPDSFormulaReadout.pdsAmplitudeValueAt
            system.channel system.subtractionScale momentum ∧
        framework.pdsAmplitudeObtained
          system.channel system.subtractionScale momentum
  lowEnergyTargetRecoveredByAt := fun target result system momentum _ =>
    system = selectedPionlessPDSSystem channel scale ∧
      target =
          framework.pdsAmplitudeFormulaValue
            system.channel system.subtractionScale momentum ∧
        result = target ∧
          framework.amplitudeConsistentWithUnitarity
            system.channel system.subtractionScale momentum

theorem pionless_pds_setup_realizes_shared_large_length_setup
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionless : framework.pionlessMomentum momentum)
    (largeLength : framework.largeScatteringLength channel)
    (pds : framework.pdsSubtractionAt scale) :
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.LargeLengthSetupAt
        (selectedPionlessPDSSystem channel scale) momentum
          (framework.regimeOf channel scale momentum) :=
  ⟨⟨rfl, rfl, pionless, pds⟩, rfl, largeLength⟩

theorem bubble_chain_realizes_shared_resummation_requirement
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (bubbleOrders : framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
      framework.pionlessBubbleLoopOrderAt scale momentum = 1) :
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.ResummationRequirementCalculationAt
        (selectedPionlessPDSSystem channel scale) momentum
          (framework.regimeOf channel scale momentum)
            (framework.pionlessPDSFormulaReadout.pdsAmplitudeValueAt channel scale momentum) := by
  intro _setup
  exact ⟨rfl, rfl,
    (framework.bubble_chain_required_iff_source_orders channel scale momentum).mpr bubbleOrders⟩

theorem pds_bubble_sum_realizes_shared_all_order_resummation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (loopCalculation :
      framework.PDSLoopCalculation channel scale momentum)
    (resummationCalculation :
      framework.BubbleResummationCalculation channel scale momentum) :
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.AllOrderResummationCalculationAt
        (selectedPionlessPDSSystem channel scale) momentum
          (framework.regimeOf channel scale momentum)
            (framework.pionlessPDSFormulaReadout.pdsAmplitudeValueAt channel scale momentum) := by
  intro setup required
  have loop :=
    framework.pds_subtraction_yields_loop_integral
      channel scale momentum setup.1.2.2.1 setup.1.2.2.2 loopCalculation
  have amplitude :=
    framework.bubble_chain_and_loop_yield_full_amplitude
      channel scale momentum setup.2.2
        ((framework.bubble_chain_required_iff_source_orders channel scale momentum).mp required.2.2) loop
        resummationCalculation
  exact ⟨rfl, rfl, amplitude⟩

theorem unitarity_realizes_shared_low_energy_recovery
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (formula : framework.EquationSixPDSAmplitudeFormulaAt)
    (unitarityCalculation :
      framework.PionlessUnitarityCalculation channel scale momentum) :
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.LowEnergyRecoveryCalculationAt
        (selectedPionlessPDSSystem channel scale) momentum
          (framework.regimeOf channel scale momentum)
            (framework.pionlessPDSFormulaReadout.pdsAmplitudeValueAt channel scale momentum)
              (framework.pdsAmplitudeFormulaValue
                channel scale momentum) := by
  intro obtained
  have amplitude := obtained.2.2
  have unitarity :=
    framework.pds_amplitude_has_unitary_s_wave_form
      channel scale momentum formula unitarityCalculation
  exact ⟨rfl, rfl, amplitude.2, unitarity⟩

theorem pionless_inputs_make_shared_large_length_route_applicable
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionless : framework.pionlessMomentum momentum)
    (largeLength : framework.largeScatteringLength channel)
    (pds : framework.pdsSubtractionAt scale)
    (bubbleOrders : framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
      framework.pionlessBubbleLoopOrderAt scale momentum = 1)
    (loopCalculation :
      framework.PDSLoopCalculation channel scale momentum)
    (resummationCalculation :
      framework.BubbleResummationCalculation channel scale momentum)
    (unitarityCalculation :
      framework.PionlessUnitarityCalculation channel scale momentum) :
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.LargeLengthResummationRouteApplicableAt
        (selectedPionlessPDSSystem channel scale) momentum
          (framework.regimeOf channel scale momentum)
            (framework.pionlessPDSFormulaReadout.pdsAmplitudeValueAt channel scale momentum)
              (framework.pdsAmplitudeFormulaValue
                channel scale momentum) := by
  have loop := framework.pds_subtraction_yields_loop_integral
    channel scale momentum pionless pds loopCalculation
  have formula := framework.bubble_resummation_retains_equation_six_formula
    channel scale momentum largeLength bubbleOrders loop resummationCalculation
  exact framework.toLargeScatteringLengthResummationContext channel scale momentum
    |>.setup_and_calculations_make_route_applicable
      rfl
      (framework.pionless_pds_setup_realizes_shared_large_length_setup
        channel scale momentum pionless largeLength pds)
      (framework.bubble_chain_realizes_shared_resummation_requirement
        channel scale momentum bubbleOrders)
      (framework.pds_bubble_sum_realizes_shared_all_order_resummation
        channel scale momentum loopCalculation resummationCalculation)
      (framework.unitarity_realizes_shared_low_energy_recovery
        channel scale momentum formula unitarityCalculation)

/--
The PDS loop, all-orders bubble sum, and unitary-amplitude recovery realize
the shared derivational reduction without consuming an established
resummation endpoint.
-/
theorem
    pionless_pds_route_realizes_large_length_resummation_derivational_reduction
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionless : framework.pionlessMomentum momentum)
    (largeLength : framework.largeScatteringLength channel)
    (pds : framework.pdsSubtractionAt scale)
    (bubbleOrders : framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
      framework.pionlessBubbleLoopOrderAt scale momentum = 1)
    (loopCalculation :
      framework.PDSLoopCalculation channel scale momentum)
    (resummationCalculation :
      framework.BubbleResummationCalculation channel scale momentum)
    (unitarityCalculation :
      framework.PionlessUnitarityCalculation channel scale momentum) :
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.LargeLengthResummationDerivationalReductionAt
        (selectedPionlessPDSSystem channel scale) momentum
          (framework.regimeOf channel scale momentum)
            (framework.pionlessPDSFormulaReadout.pdsAmplitudeValueAt channel scale momentum)
              (framework.pdsAmplitudeFormulaValue
                channel scale momentum) := by
  apply framework.toLargeScatteringLengthResummationContext
    channel scale momentum
      |>.applicable_route_realizes_large_length_resummation_derivational_reduction
  exact
    framework.pionless_inputs_make_shared_large_length_route_applicable
      channel scale momentum pionless largeLength pds bubbleOrders
        loopCalculation resummationCalculation unitarityCalculation

/--
KSW's raw PDS loop, bubble-chain, and unitarity inputs realize the ordinary
structural explanation of the selected resummed low-energy behavior without
consuming an established endpoint or derivational-reduction result.
-/
theorem
    pionless_pds_inputs_realize_structural_large_length_resummation_explanation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionless : framework.pionlessMomentum momentum)
    (largeLength : framework.largeScatteringLength channel)
    (pds : framework.pdsSubtractionAt scale)
    (bubbleOrders : framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
      framework.pionlessBubbleLoopOrderAt scale momentum = 1)
    (loopCalculation :
      framework.PDSLoopCalculation channel scale momentum)
    (resummationCalculation :
      framework.BubbleResummationCalculation channel scale momentum)
    (unitarityCalculation :
      framework.PionlessUnitarityCalculation channel scale momentum) :
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.DirectStructuralLargeLengthResummationExplanationAt
        (framework.toLargeScatteringLengthResummationContext
          channel scale momentum).selectedModel := by
  apply
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.selected_applicable_route_realizes_structural_large_length_resummation_explanation
        (framework.toLargeScatteringLengthResummationContext
          channel scale momentum).selectedModel
  exact
    framework.pionless_inputs_make_shared_large_length_route_applicable
      channel scale momentum pionless largeLength pds bubbleOrders
        loopCalculation resummationCalculation unitarityCalculation

theorem pionless_pds_realizes_shared_large_length_resummation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionless : framework.pionlessMomentum momentum)
    (largeLength : framework.largeScatteringLength channel)
    (pds : framework.pdsSubtractionAt scale)
    (bubbleOrders : framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
      framework.pionlessBubbleLoopOrderAt scale momentum = 1)
    (loopCalculation :
      framework.PDSLoopCalculation channel scale momentum)
    (resummationCalculation :
      framework.BubbleResummationCalculation channel scale momentum)
    (unitarityCalculation :
      framework.PionlessUnitarityCalculation channel scale momentum) :
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.EstablishedLargeScatteringLengthResummationAt
        (selectedPionlessPDSSystem channel scale) momentum
          (framework.regimeOf channel scale momentum)
            (framework.pionlessPDSFormulaReadout.pdsAmplitudeValueAt channel scale momentum)
              (framework.pdsAmplitudeFormulaValue
                channel scale momentum) :=
  framework.toLargeScatteringLengthResummationContext channel scale momentum
    |>.applicable_route_establishes_large_length_resummation
      (framework.pionless_inputs_make_shared_large_length_route_applicable
        channel scale momentum pionless largeLength pds bubbleOrders
          loopCalculation resummationCalculation unitarityCalculation)

inductive PionlessResummationTheory where
  | pdsTwoNucleonEFT

inductive PionlessResummationWorld where
  | selectedLowEnergyScattering

noncomputable def pionlessResummationCalculationModel
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    PhysicsLogic.Framework.LargeScatteringLengthResummationCalculationModel
      (PionlessPDSTwoNucleonSystem Channel Scale)
        Momentum Regime Complex Complex :=
  (framework.toLargeScatteringLengthResummationContext
    channel scale momentum).selectedModel

theorem pionless_resummation_model_retains_paper_semantics
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.SelectedLargeScatteringLengthResummationSemanticsAt
        (framework.pionlessResummationCalculationModel
          channel scale momentum) :=
  rfl

/--
KSW's typed PDS derivation reconstructs the model-native raw resummation
route without storing an established endpoint or ordinary explanation.
-/
theorem
    pionless_source_derivation_makes_shared_large_length_route_applicable
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (source :
      framework.KSWLargeLengthResummationDerivationObtains
        channel scale momentum
          .pdsLoopBubbleChainAndUnitarityRecovery) :
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.SelectedLargeLengthResummationRouteApplicableAt
        (framework.pionlessResummationCalculationModel
          channel scale momentum) := by
  rcases source with
    ⟨pionless, largeLength, pds, bubbleOrders, loopCalculation,
      resummationCalculation, unitarityCalculation⟩
  exact
    framework.pionless_inputs_make_shared_large_length_route_applicable
      channel scale momentum pionless largeLength pds bubbleOrders
        loopCalculation resummationCalculation unitarityCalculation

/--
KSW's typed PDS derivation realizes the source-sensitive structural
explanation while keeping its loop-and-bubble provenance distinct from the
dressed-dibaryon route.
-/
theorem
    pionless_pds_source_inputs_realize_source_structural_large_length_resummation_explanation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (source :
      framework.KSWLargeLengthResummationDerivationObtains
        channel scale momentum
          .pdsLoopBubbleChainAndUnitarityRecovery) :
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.DirectSourceStructuralLargeLengthResummationExplanationAt
        (framework.pionlessResummationCalculationModel
          channel scale momentum)
        .pdsLoopBubbleChainAndUnitarityRecovery
          (framework.KSWLargeLengthResummationDerivationObtains
            channel scale momentum) := by
  apply
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.source_derivation_and_selected_applicable_route_realize_source_structural_large_length_resummation_explanation
        (framework.pionlessResummationCalculationModel
          channel scale momentum)
        .pdsLoopBubbleChainAndUnitarityRecovery
        (framework.KSWLargeLengthResummationDerivationObtains
          channel scale momentum)
  · exact source
  · exact
      framework.pionless_source_derivation_makes_shared_large_length_route_applicable
        channel scale momentum source

/--
KSW's raw PDS inputs realize a source-sensitive large-length derivational
reduction without identifying the PDS loop-and-bubble construction with the
dressed-dibaryon route of Bedaque, Hammer, and van Kolck.

Primary-source anchors: original arXiv v2 pp. 2-5, especially eqs. (4)-(7)
for PDS subtraction, the bubble sum, and unitarity, and printed eq. (13) with the
preceding all-orders `C₀` power-counting argument.
-/
theorem
    pionless_source_inputs_realize_source_large_length_resummation_derivational_reduction
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionless : framework.pionlessMomentum momentum)
    (largeLength : framework.largeScatteringLength channel)
    (pds : framework.pdsSubtractionAt scale)
    (bubbleOrders : framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
      framework.pionlessBubbleLoopOrderAt scale momentum = 1)
    (loopCalculation :
      framework.PDSLoopCalculation channel scale momentum)
    (resummationCalculation :
      framework.BubbleResummationCalculation channel scale momentum)
    (unitarityCalculation :
      framework.PionlessUnitarityCalculation channel scale momentum) :
    (framework.pionlessResummationCalculationModel channel scale momentum)
      |>.DirectSourceLargeLengthResummationDerivationalReductionAt
        .pdsLoopBubbleChainAndUnitarityRecovery
        (framework.KSWLargeLengthResummationDerivationObtains
          channel scale momentum) := by
  have route :=
    framework.pionless_inputs_make_shared_large_length_route_applicable
      channel scale momentum pionless largeLength pds bubbleOrders
        loopCalculation resummationCalculation unitarityCalculation
  exact
    framework.toLargeScatteringLengthResummationContext
      channel scale momentum
      |>.source_derivation_and_applicable_route_realize_source_large_length_resummation_derivational_reduction
        .pdsLoopBubbleChainAndUnitarityRecovery
        (framework.KSWLargeLengthResummationDerivationObtains
          channel scale momentum)
        ⟨pionless, largeLength, pds, bubbleOrders, loopCalculation,
          resummationCalculation, unitarityCalculation⟩ route

theorem pionless_pds_exhibits_nonvacuous_shared_large_length_resummation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionless : framework.pionlessMomentum momentum)
    (largeLength : framework.largeScatteringLength channel)
    (pds : framework.pdsSubtractionAt scale)
    (bubbleOrders : framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
      framework.pionlessBubbleLoopOrderAt scale momentum = 1)
    (loopCalculation :
      framework.PDSLoopCalculation channel scale momentum)
    (resummationCalculation :
      framework.BubbleResummationCalculation channel scale momentum)
    (unitarityCalculation :
      framework.PionlessUnitarityCalculation channel scale momentum) :
    (framework.pionlessResummationCalculationModel
        channel scale momentum)
      |>.NonvacuousLargeScatteringLengthResummationAt := by
  apply
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.established_resummation_and_selected_model_exhibit_nonvacuous_large_scattering_length_resummation
  · exact
      framework.pionless_resummation_model_retains_paper_semantics
        channel scale momentum
  · exact
      framework.pionless_pds_realizes_shared_large_length_resummation
        channel scale momentum pionless largeLength pds bubbleOrders
          loopCalculation resummationCalculation unitarityCalculation

/--
KSW's full-contact pionless PDS amplitude enters the mixed expansion underlying
the later pion-inclusive scale-independent prediction. The selected
two-nucleon PDS record is not identified with the pion-inclusive scattering
record, and the recovered pionless amplitude is not identified with the
physical all-orders target.
-/
noncomputable def selectedResummedRenormalizationHandoff
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    PhysicsLogic.Framework.ResummedSectorRenormalizedPredictionHandoff
      (PionlessPDSTwoNucleonSystem Channel Scale) Momentum Regime
        Complex Complex
        (PionInclusiveScatteringSystem Channel Momentum) Unit Scale Scale
          Unit Unit framework.AmplitudeValue
            (Coupling -> framework.CouplingValue) where
  resummationModel :=
    framework.pionlessResummationCalculationModel channel scale momentum
  predictionModel :=
    framework.pionInclusiveRenormalizationModel channel momentum
  resummedSectorMatchesPredictionSystemAt :=
    fun twoNucleon selectedMomentum sourceRegime scattering predictionRegime
        sector =>
      twoNucleon = selectedPionlessPDSSystem channel scale ∧
        scattering.channel = twoNucleon.channel ∧
          scattering.momentum = selectedMomentum ∧
            selectedMomentum = momentum ∧
              sourceRegime = framework.regimeOf channel scale momentum ∧
                predictionRegime = () ∧ sector () ∧
                  framework.pionlessMomentum selectedMomentum
  resummedInputSupportsRenormalizationAt :=
    fun description lowEnergy twoNucleon selectedMomentum sourceRegime
        scattering target predictionRegime sector =>
      description = framework.pionlessPDSFormulaReadout.pdsAmplitudeValueAt channel scale momentum ∧
        lowEnergy = framework.pdsAmplitudeFormulaValue channel scale momentum ∧
          twoNucleon = selectedPionlessPDSSystem channel scale ∧
            selectedMomentum = momentum ∧
              sourceRegime = framework.regimeOf channel scale momentum ∧
                scattering.channel = channel ∧
                  scattering.momentum = momentum ∧ target = () ∧
                    predictionRegime = () ∧ sector () ∧
                      framework.pdsAmplitudeObtained channel scale momentum ∧
                        framework.KSWMixedExpansionAt channel scale momentum ∧
                          framework.amplitudeHasKSWExpansion
                              channel scale momentum ∧
                            framework.pionInclusiveRGControlledCouplings ∧
                              framework.fullAmplitudeScaleIndependent
                                channel momentum

/--
The joining derivation retains the PDS loop, nonperturbative bubble sum, and
unitarity recovery together with the mixed pion-inclusive expansion and its
independent RG cancellation. Its pionless target is not identified
with the later full-amplitude target.
-/
def kswResummedPredictionHandoffDerivationObtains
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    KSWResummedPredictionHandoffDerivation -> Prop
  | .pionlessPdsBubbleAmplitudeFeedsPionInclusiveMixedExpansion =>
      framework.pionlessMomentum momentum ∧
        framework.largeScatteringLength channel ∧
          framework.pdsSubtractionAt scale ∧
            (framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
              framework.pionlessBubbleLoopOrderAt scale momentum = 1) ∧
              framework.PDSLoopCalculation channel scale momentum ∧
                framework.BubbleResummationCalculation
                    channel scale momentum ∧
                  framework.PionlessUnitarityCalculation
                      channel scale momentum ∧
                    framework.pdsAmplitudeObtained
                        channel scale momentum ∧
                      framework.KSWMixedExpansionAt
                          channel scale momentum ∧
                        framework.amplitudeHasKSWExpansion
                            channel scale momentum ∧
                          framework.pionInclusiveRGControlledCouplings ∧
                            framework.fullAmplitudeScaleIndependent
                              channel momentum

/--
Printed v2 eqs. (5)-(13) compose the actual pionless bubble sum and its mixed
expansion with the independent pion-inclusive RG cancellation. No equality
between the full-contact PDS amplitude and the full physical target is assumed.
-/
theorem ksw_resummed_mixed_expansion_realizes_composed_renormalized_prediction
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionless : framework.pionlessMomentum momentum)
    (largeLength : framework.largeScatteringLength channel)
    (pds : framework.pdsSubtractionAt scale)
    (bubbleOrders : framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
      framework.pionlessBubbleLoopOrderAt scale momentum = 1)
    (loopCalculation :
      framework.PDSLoopCalculation channel scale momentum)
    (resummationCalculation :
      framework.BubbleResummationCalculation channel scale momentum)
    (unitarityCalculation :
      framework.PionlessUnitarityCalculation channel scale momentum)
    (mixedExpansion : framework.KSWMixedExpansionAt channel scale momentum)
    (expansion : framework.amplitudeHasKSWExpansion channel scale momentum)
    (rgControl : framework.pionInclusiveRGControlledCouplings)
    (parameterVariation :
      framework.SampledPionParameterVariation)
    (scaleIndependent :
      framework.fullAmplitudeScaleIndependent channel momentum) :
    framework.selectedResummedRenormalizationHandoff channel scale momentum
      |>.NonvacuousResummationGroundedRenormalizedPredictionAt := by
  have resummation :=
    framework.pionless_pds_exhibits_nonvacuous_shared_large_length_resummation
      channel scale momentum pionless largeLength pds bubbleOrders
        loopCalculation resummationCalculation unitarityCalculation
  have prediction :=
    framework.pion_inclusive_renormalization_exhibits_nonvacuous_shared_prediction
      channel momentum rgControl parameterVariation scaleIndependent
  have obtained : framework.pdsAmplitudeObtained channel scale momentum :=
    resummation.2.2.1.2.2
  apply
    framework.selectedResummedRenormalizationHandoff channel scale momentum
      |>.resummation_handoff_and_renormalized_prediction_realize_composition
        resummation _ prediction
  refine ⟨?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial, pionless⟩
  · exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial,
        obtained, mixedExpansion, expansion, rgControl, scaleIndependent⟩

/--
The original PDS resummation, pion-inclusive RG cancellation, and mixed
expansion remain three independently visible source derivations. Exact
selection of both shared child contexts prevents the later full amplitude
from silently replacing the paper's pionless two-nucleon result.
-/
theorem
    ksw_resummed_mixed_expansion_realizes_source_sensitive_renormalized_prediction
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionless : framework.pionlessMomentum momentum)
    (largeLength : framework.largeScatteringLength channel)
    (pds : framework.pdsSubtractionAt scale)
    (bubbleOrders : framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
      framework.pionlessBubbleLoopOrderAt scale momentum = 1)
    (loopCalculation :
      framework.PDSLoopCalculation channel scale momentum)
    (resummationCalculation :
      framework.BubbleResummationCalculation channel scale momentum)
    (unitarityCalculation :
      framework.PionlessUnitarityCalculation channel scale momentum)
    (mixedExpansion : framework.KSWMixedExpansionAt channel scale momentum)
    (expansion : framework.amplitudeHasKSWExpansion channel scale momentum)
    (rgControl : framework.pionInclusiveRGControlledCouplings)
    (parameterVariation :
      framework.SampledPionParameterVariation)
    (scaleIndependent :
      framework.fullAmplitudeScaleIndependent channel momentum) :
    framework.selectedResummedRenormalizationHandoff channel scale momentum
      |>.SourceSensitiveResummationGroundedRenormalizedPredictionAt
        (framework.toLargeScatteringLengthResummationContext
          channel scale momentum)
        (framework.toRenormalizedPredictionContext channel momentum)
        .pdsLoopBubbleChainAndUnitarityRecovery
        (framework.KSWLargeLengthResummationDerivationObtains
          channel scale momentum)
        .pionInclusiveRunningCouplingsAndScaleIndependentFullAmplitude
        (framework.kswRenormalizedPredictionDerivationObtains
          channel momentum)
        .pionlessPdsBubbleAmplitudeFeedsPionInclusiveMixedExpansion
        (framework.kswResummedPredictionHandoffDerivationObtains
          channel scale momentum) := by
  have composed :=
    framework
      |>.ksw_resummed_mixed_expansion_realizes_composed_renormalized_prediction
        channel scale momentum pionless largeLength pds bubbleOrders
          loopCalculation resummationCalculation unitarityCalculation
            mixedExpansion expansion rgControl parameterVariation scaleIndependent
  have obtained : framework.pdsAmplitudeObtained channel scale momentum :=
    composed.1.2.2.1.2.2
  have resummationSource :
      framework.KSWLargeLengthResummationDerivationObtains
        channel scale momentum .pdsLoopBubbleChainAndUnitarityRecovery :=
    ⟨pionless, largeLength, pds, bubbleOrders, loopCalculation,
      resummationCalculation, unitarityCalculation⟩
  exact
    framework.selectedResummedRenormalizationHandoff channel scale momentum
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_resummed_prediction_composition
        (framework.toLargeScatteringLengthResummationContext
          channel scale momentum)
        (framework.toRenormalizedPredictionContext channel momentum)
        KSWLargeLengthResummationDerivation.pdsLoopBubbleChainAndUnitarityRecovery
        (framework.KSWLargeLengthResummationDerivationObtains
          channel scale momentum)
        KSWRenormalizedPredictionDerivation.pionInclusiveRunningCouplingsAndScaleIndependentFullAmplitude
        (framework.kswRenormalizedPredictionDerivationObtains
          channel momentum)
        KSWResummedPredictionHandoffDerivation.pionlessPdsBubbleAmplitudeFeedsPionInclusiveMixedExpansion
        (framework.kswResummedPredictionHandoffDerivationObtains
          channel scale momentum)
        composed
        (framework.pionless_resummation_model_retains_paper_semantics
          channel scale momentum)
        (framework.pion_inclusive_renormalization_model_retains_paper_semantics
          channel momentum)
        (framework
          |>.pionless_pds_source_inputs_realize_source_structural_large_length_resummation_explanation
            channel scale momentum resummationSource)
        (framework
          |>.pion_inclusive_running_couplings_and_scale_independent_full_amplitude_realize_source_structural_renormalized_prediction_explanation
            channel momentum rgControl parameterVariation scaleIndependent)
        ⟨pionless, largeLength, pds, bubbleOrders, loopCalculation,
          resummationCalculation, unitarityCalculation, obtained,
          mixedExpansion, expansion, rgControl, scaleIndependent⟩

theorem pionless_resummation_model_retains_two_nucleon_pds_system
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    (framework.pionlessResummationCalculationModel
        channel scale momentum).system.nucleonCount = 2 ∧
      (framework.pionlessResummationCalculationModel
          channel scale momentum).system.channel = channel ∧
        (framework.pionlessResummationCalculationModel
            channel scale momentum).system.subtractionScale = scale ∧
          (framework.pionlessResummationCalculationModel
              channel scale momentum).momentum = momentum ∧
            (framework.pionlessResummationCalculationModel
                channel scale momentum).regime =
              framework.regimeOf channel scale momentum :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def toLargeScatteringLengthResummationInterpretation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    PhysicsLogic.Framework.LargeScatteringLengthResummationInterpretation
      PionlessResummationTheory PionlessResummationWorld
        (PionlessPDSTwoNucleonSystem Channel Scale)
          Momentum Regime Complex Complex where
  theoryUsesResummationModel := fun theory model =>
    theory = .pdsTwoNucleonEFT ∧
      model = framework.pionlessResummationCalculationModel
        channel scale momentum ∧
      model.system = selectedPionlessPDSSystem channel scale ∧
        framework.pionlessMomentum momentum ∧
          framework.pdsSubtractionAt scale
  resummationModelRepresentsWorld := fun model world =>
    model = framework.pionlessResummationCalculationModel
        channel scale momentum ∧
      model.system = selectedPionlessPDSSystem channel scale ∧
        world = .selectedLowEnergyScattering ∧
          framework.largeScatteringLength channel ∧
            framework.effectiveRangeDataMatched channel
  theoryClaim := fun _ model claim =>
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.ResummationClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.ResummationClaimHoldsAt model claim

theorem pionless_resummation_model_inputs_establish_theory_model_grounding
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionless : framework.pionlessMomentum momentum)
    (largeLength : framework.largeScatteringLength channel)
    (pds : framework.pdsSubtractionAt scale)
    (rangeMatching : framework.effectiveRangeDataMatched channel) :
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.TheoryModelGroundingAt
        (framework.toLargeScatteringLengthResummationInterpretation
          channel scale momentum)
        .pdsTwoNucleonEFT .selectedLowEnergyScattering
        (framework.pionlessResummationCalculationModel
          channel scale momentum) := by
  apply
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.theory_model_inputs_establish_grounding
        (framework.toLargeScatteringLengthResummationInterpretation
          channel scale momentum)
  · exact
      ⟨framework.pionless_resummation_model_retains_paper_semantics
          channel scale momentum,
        framework.pionless_pds_setup_realizes_shared_large_length_setup
          channel scale momentum pionless largeLength pds⟩
  · exact ⟨rfl, rfl, rfl, pionless, pds⟩
  · exact ⟨rfl, rfl, rfl, largeLength, rangeMatching⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem pionless_pds_establishes_grounded_large_length_resummation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionless : framework.pionlessMomentum momentum)
    (largeLength : framework.largeScatteringLength channel)
    (pds : framework.pdsSubtractionAt scale)
    (bubbleOrders : framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
      framework.pionlessBubbleLoopOrderAt scale momentum = 1)
    (loopCalculation :
      framework.PDSLoopCalculation channel scale momentum)
    (resummationCalculation :
      framework.BubbleResummationCalculation channel scale momentum)
    (unitarityCalculation :
      framework.PionlessUnitarityCalculation channel scale momentum)
    (rangeMatching : framework.effectiveRangeDataMatched channel) :
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.TheoryModelGroundedLargeScatteringLengthResummationAt
        (framework.toLargeScatteringLengthResummationInterpretation
          channel scale momentum)
        .pdsTwoNucleonEFT .selectedLowEnergyScattering
        (framework.pionlessResummationCalculationModel
          channel scale momentum) := by
  have established :=
    framework.pionless_pds_realizes_shared_large_length_resummation
      channel scale momentum pionless largeLength pds bubbleOrders
        loopCalculation resummationCalculation unitarityCalculation
  exact
    framework.toLargeScatteringLengthResummationContext channel scale momentum
      |>.established_resummation_and_grounding_establish_grounded_resummation
        established
        (framework
          |>.pionless_resummation_model_inputs_establish_theory_model_grounding
            channel scale momentum pionless largeLength pds rangeMatching)

theorem grounded_pionless_resummation_transfers_every_shared_claim
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (grounded :
      framework.toLargeScatteringLengthResummationContext channel scale momentum
        |>.TheoryModelGroundedLargeScatteringLengthResummationAt
          (framework.toLargeScatteringLengthResummationInterpretation
            channel scale momentum)
          .pdsTwoNucleonEFT .selectedLowEnergyScattering
          (framework.pionlessResummationCalculationModel
            channel scale momentum)) :
    ∀ claim,
      (framework.toLargeScatteringLengthResummationContext channel scale momentum
        |>.toTheoryModelContext
          (framework.toLargeScatteringLengthResummationInterpretation
            channel scale momentum)
        |>.theoryEntails
          (PhysicsLogic.Framework.LargeScatteringLengthResummationContext.resummationTheoryAt
            PionlessResummationTheory.pdsTwoNucleonEFT
            (framework.pionlessResummationCalculationModel
              channel scale momentum))
          claim ()) ∧
        (framework.toLargeScatteringLengthResummationContext channel scale momentum
          |>.toTheoryModelContext
            (framework.toLargeScatteringLengthResummationInterpretation
              channel scale momentum)
          |>.trueIn
            (PhysicsLogic.Framework.LargeScatteringLengthResummationContext.resummationWorldAt
              PionlessResummationWorld.selectedLowEnergyScattering
              (framework.pionlessResummationCalculationModel
                channel scale momentum))
            claim ()) :=
  framework.toLargeScatteringLengthResummationContext channel scale momentum
    |>.grounded_resummation_transfers_all_claims grounded

theorem scale_independence_yields_running_couplings_and_rg_equations
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (amplitude : framework.pdsAmplitudeObtained channel scale momentum)
    (matching : framework.effectiveRangeDataMatched channel)
    (scaleIndependence :
      framework.physicalAmplitudeRequiredScaleIndependent channel momentum)
    (calculation :
      framework.PionlessRGCalculation channel scale momentum) :
    (∀ mu, (framework.pionlessRGFlow channel).NonpoleAt mu ->
      (framework.pionlessRGFlow channel).ExactBetaDerivativesAt mu) ∧
      framework.equationElevenPionlessRunningValuesAt channel ∧
        framework.pionlessAmplitudeScaleIndependent channel momentum := by
  obtain ⟨families, independent⟩ := calculation amplitude matching scaleIndependence
  have values := framework.observable_matching_derives_running_values channel matching families
  exact ⟨framework.equation_eleven_values_derive_real_beta_equations channel values,
    values, independent⟩

/--
The completed pionless RG route retains KSW's displayed equation-(11)
couplings instead of forgetting them behind a named running-solution output.
-/
theorem pionless_rg_retains_equation_eleven_running_values
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (amplitude : framework.pdsAmplitudeObtained channel scale momentum)
    (matching : framework.effectiveRangeDataMatched channel)
    (scaleIndependence :
      framework.physicalAmplitudeRequiredScaleIndependent channel momentum)
    (calculation :
      framework.PionlessRGCalculation channel scale momentum) :
    framework.equationElevenPionlessRunningValuesAt channel :=
  (framework.scale_independence_yields_running_couplings_and_rg_equations
    channel scale momentum amplitude matching scaleIndependence calculation).2.1

/-- The source RG route supplies a real family, not only an opaque beta label. -/
theorem pionless_rg_retains_actual_beta_derivatives
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (amplitude : framework.pdsAmplitudeObtained channel scale momentum)
    (matching : framework.effectiveRangeDataMatched channel)
    (scaleIndependence :
      framework.physicalAmplitudeRequiredScaleIndependent channel momentum)
    (calculation : framework.PionlessRGCalculation channel scale momentum) :
    ∀ mu, (framework.pionlessRGFlow channel).NonpoleAt mu ->
      (framework.pionlessRGFlow channel).ExactBetaDerivativesAt mu := by
  have values := framework.pionless_rg_retains_equation_eleven_running_values
    channel scale momentum amplitude matching scaleIndependence calculation
  exact framework.equation_eleven_values_derive_real_beta_equations channel values

theorem pionless_rg_exposes_derivative_equations_and_running_solutions
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (amplitude : framework.pdsAmplitudeObtained channel scale momentum)
    (matching : framework.effectiveRangeDataMatched channel)
    (scaleIndependence :
      framework.physicalAmplitudeRequiredScaleIndependent channel momentum)
    (calculation :
      framework.PionlessRGCalculation channel scale momentum) :
    let flow := framework.pionlessRGFlow channel
    (∀ mu, flow.NonpoleAt mu -> mu * deriv flow.c0 mu = flow.beta0 mu) ∧
      (∀ mu, flow.NonpoleAt mu -> mu * deriv flow.c2 mu = flow.beta2 mu) ∧
      (∀ mu, flow.NonpoleAt mu -> flow.c0 mu = flow.c0Solution mu) ∧
      (∀ mu, flow.NonpoleAt mu -> flow.c2 mu = flow.c2Solution mu) ∧
      framework.equationElevenPionlessRunningValuesAt channel := by
  have result :=
    framework.scale_independence_yields_running_couplings_and_rg_equations
      channel scale momentum amplitude matching scaleIndependence calculation
  have weighted := fun mu nonpole =>
    (framework.pionlessRGFlow channel).actual_beta_derivatives_retain_the_printed_scale_weight
      mu (result.1 mu nonpole)
  exact ⟨fun mu h => (weighted mu h).1, fun mu h => (weighted mu h).2,
    fun mu h => (result.2.1.2.2 mu h).1,
    fun mu h => (result.2.1.2.2 mu h).2, result.2.1⟩

theorem large_scattering_length_requires_resummed_leading_contact
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (largeLength : framework.largeScatteringLength channel)
    (pds : framework.pdsSubtractionAt scale)
    (comparable : framework.scaleComparableToMomentum scale momentum)
    (loopScaling : framework.loopHasOrderMomentum scale momentum)
    (couplingScaling :
      framework.couplingScalingEstablished channel scale momentum)
    (calculation :
      framework.LargeScatteringLengthPowerCountingCalculation
        channel scale momentum) :
    framework.KSWMixedExpansionAt channel scale momentum ∧
      framework.amplitudeHasKSWExpansion channel scale momentum := by
  obtain ⟨contact, order, leading, correction, leadingOrder, subleadingOrder,
      interpretation, formulas⟩ :=
    calculation largeLength pds comparable loopScaling couplingScaling
  have treatments := ContactPowerCounting.diagram_interpretation_derives_mixed_treatments
    framework.powerCounting contact order (framework.regimeOf channel scale momentum)
    (framework.pionlessContactOrderAt channel scale momentum)
    (framework.pionlessBubbleLoopOrderAt scale momentum)
    ⟨by simpa using couplingScaling 0, by simpa using couplingScaling 1,
      fun n hn => by rw [couplingScaling n]; omega⟩ loopScaling interpretation
  refine ⟨?_, formulas⟩
  simpa only [KSWMixedExpansionAt, leading, correction, leadingOrder, subleadingOrder]
    using treatments

theorem natural_and_large_scattering_lengths_have_distinct_ms_scopes
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (naturalChannel largeLengthChannel : Channel)
    (scale : Scale) (momentum : Momentum)
    (natural :
      framework.naturalScatteringLength naturalChannel)
    (large :
      framework.largeScatteringLength largeLengthChannel)
    (minimalSubtraction : framework.minimalSubtractionAt scale)
    (pionless : framework.pionlessMomentum momentum)
    (smallComparedWithRange :
      framework.momentumSmallComparedWithShortRangeScale
        naturalChannel momentum)
    (naturalCalculation :
      framework.NaturalMSPowerCountingCalculation
        naturalChannel scale momentum)
    (largeLengthCalculation :
      framework.LargeLengthMSRestrictionCalculation
        largeLengthChannel scale) :
    framework.ordinaryMSCountingValid naturalChannel momentum ∧
      (framework.ordinaryMSCountingValid largeLengthChannel momentum →
        framework.momentumSmallComparedWithInverseScatteringLength
          largeLengthChannel momentum) ∧
      framework.minimalSubtractionRangeRestricted largeLengthChannel := by
  obtain ⟨necessary, excluded, inDomain, outside⟩ :=
    largeLengthCalculation large minimalSubtraction
  exact ⟨naturalCalculation natural minimalSubtraction smallComparedWithRange,
    necessary momentum pionless,
    excluded, inDomain, fun valid => outside (necessary excluded inDomain valid)⟩

theorem ksw_mixed_expansion_realizes_shared_power_counting
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (mixed : framework.KSWMixedExpansionAt channel scale momentum) :
    framework.powerCounting.HasResummedLeadingSector
        (framework.regimeOf channel scale momentum)
          framework.leadingOrder ∧
      ¬framework.powerCounting.UniformlyPerturbativeThrough
        (framework.regimeOf channel scale momentum)
          framework.subleadingOrder :=
  by
    constructor
    · exact
        ⟨framework.leadingContact, mixed.1, mixed.2.1,
          mixed.2.2.2.1⟩
    · intro uniform
      exact mixed.2.2.2.2.1
        (uniform framework.leadingContact mixed.2.2.1)

theorem explicit_pions_complete_subleading_order_only_with_d2_counterterm
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionScale : framework.pionScaleMomentum momentum)
    (mixed : framework.KSWMixedExpansionAt channel scale momentum)
    (calculation :
      framework.ExplicitPionSubleadingCalculation
        channel scale momentum) :
    framework.potentialPionAtSubleadingOrder channel scale momentum ∧
      framework.radiationPionsAbsentAtSubleadingOrder channel momentum ∧
      framework.logarithmicScaleDependenceAtSubleadingOrder
        channel momentum ∧
      framework.quarkMassCountertermRequired channel momentum ∧
      framework.quarkMassCountertermNotSubdominantToOnePionExchange
        channel scale momentum ∧
      framework.pionInclusiveRGControlledCouplings ∧
      framework.subleadingAmplitudeComplete channel scale momentum :=
  by
    obtain ⟨potential, radiation, logarithm, family, countertermOrder,
      running, complete, _insertion⟩ := calculation pionScale mixed
    have coefficients := framework.pion_coefficient_family_specializes_at_momentum
      channel momentum family pionScale
    exact ⟨potential, radiation, logarithm,
      framework.pion_coefficient_calculation_requires_the_mass_counterterm channel momentum coefficients,
      ⟨potential, countertermOrder,
        framework.pion_coefficient_calculation_exposes_a_nonzero_mass_insertion
          channel momentum coefficients⟩, running, complete⟩

theorem explicit_pions_identify_the_mass_counterterm_insertion
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionScale : framework.pionScaleMomentum momentum)
    (mixed : framework.KSWMixedExpansionAt channel scale momentum)
    (calculation : framework.ExplicitPionSubleadingCalculation channel scale momentum) :
    framework.PionCountertermInsertionAt channel momentum :=
  (calculation pionScale mixed).2.2.2.2.2.2.2

theorem explicit_pions_expose_pion_inclusive_rg_equations
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionScale : framework.pionScaleMomentum momentum)
    (mixed : framework.KSWMixedExpansionAt channel scale momentum)
    (calculation :
      framework.ExplicitPionSubleadingCalculation
        channel scale momentum) :
    framework.pionInclusiveRetainedBetaFunction .c0 ∧
      framework.pionInclusiveRetainedBetaFunction .c2 ∧
      framework.pionInclusiveRetainedBetaFunction .d2 := by
  have result :=
    framework.explicit_pions_complete_subleading_order_only_with_d2_counterterm
      channel scale momentum pionScale mixed calculation
  have rgControl := result.2.2.2.2.2.1
  have sampled (kind : PionInclusiveContact) : framework.pionInclusiveRetainedBetaFunction kind := by
    intro sample positive
    exact framework.controlled_pion_running_retains_actual_weighted_equations
      rgControl sample positive kind
  exact ⟨sampled .c0, sampled .c2, sampled .d2⟩

theorem explicit_pions_link_logarithm_mass_insertion_and_running
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionScale : framework.pionScaleMomentum momentum)
    (mixed : framework.KSWMixedExpansionAt channel scale momentum)
    (calculation : framework.ExplicitPionSubleadingCalculation channel scale momentum)
    (evaluationScale : Scale)
    (domain : framework.pionInclusiveRetainedFlow.PionDiagramDomainAt
      framework.pionMassValue (framework.subtractionScaleValueAt evaluationScale)
        (framework.momentumValue momentum)) :
    let mu := framework.subtractionScaleValueAt evaluationScale
    let p := framework.momentumValue momentum
    let flow := framework.pionInclusiveRetainedFlow
    framework.subleadingPionLoopValueAt channel evaluationScale momentum =
      flow.twoLoopPionAmplitude framework.pionMassValue mu p ∧
    framework.subleadingPionMassInsertionValueAt channel evaluationScale momentum =
      flow.dressedMassInsertion framework.pionMassValue mu p (flow.d2 mu) ∧
    mu * deriv flow.d2 mu =
      flow.mass / (2 * Real.pi) * flow.d2 mu * flow.c0 mu * mu +
        flow.pionLogCountertermSlope mu := by
  have result := framework.explicit_pions_complete_subleading_order_only_with_d2_counterterm
    channel scale momentum pionScale mixed calculation
  refine ⟨result.2.2.1.1 evaluationScale domain,
    framework.explicit_pions_identify_the_mass_counterterm_insertion
      channel scale momentum pionScale mixed calculation evaluationScale domain, ?_⟩
  have weighted := framework.controlled_pion_running_retains_actual_weighted_equations
    result.2.2.2.2.2.1 evaluationScale domain.2.2.1 .d2
  simpa only [PionInclusiveRGFlow.coupling,
    PionInclusiveRGFlow.pion_log_slope_is_the_inhomogeneous_beta] using weighted

theorem explicit_pions_retain_the_actual_computed_order_beta_equations
    (framework : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionScale : framework.pionScaleMomentum momentum)
    (mixed : framework.KSWMixedExpansionAt channel scale momentum)
    (calculation : framework.ExplicitPionSubleadingCalculation channel scale momentum)
    (evaluationScale : Scale) (positive : 0 < framework.subtractionScaleValueAt evaluationScale) :
    let mu := framework.subtractionScaleValueAt evaluationScale
    ∀ kind, mu * deriv (framework.pionInclusiveRetainedFlow.coupling kind) mu =
      framework.pionInclusiveRetainedFlow.beta kind mu := by
  have result := framework.explicit_pions_complete_subleading_order_only_with_d2_counterterm
    channel scale momentum pionScale mixed calculation
  exact framework.controlled_pion_running_retains_actual_weighted_equations
    result.2.2.2.2.2.1 evaluationScale positive

theorem weinberg_counting_fails_for_declared_resummed_system
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (pionScale : framework.pionScaleMomentum momentum)
    (mixed : framework.KSWMixedExpansionAt channel scale momentum)
    (calculation :
      framework.ExplicitPionSubleadingCalculation
        channel scale momentum) :
    framework.WeinbergCountingFailureAt
      channel scale momentum := by
  have result :=
    framework.explicit_pions_complete_subleading_order_only_with_d2_counterterm
      channel scale momentum pionScale mixed calculation
  refine ⟨result.2.2.2.1, result.2.2.2.2.1, ?_⟩
  intro consistent
  obtain ⟨evaluationScale, changed⟩ := result.2.2.2.2.1.2.2
  exact changed (consistent scale mixed result.1 evaluationScale 1 (by omega))

theorem pion_inclusive_rg_control_leaves_physical_amplitude_scale_independent
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (rgControl : framework.pionInclusiveRGControlledCouplings)
    (complete :
      framework.subleadingAmplitudeComplete channel scale momentum)
    (calculation :
      framework.ScaleCancellationCalculation channel scale momentum) :
    framework.fullAmplitudeScaleIndependent channel momentum :=
  calculation rgControl complete

theorem pion_inclusive_rg_control_makes_truncated_amplitude_scale_independent_through_computed_order
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (rgControl : framework.pionInclusiveRGControlledCouplings)
    (complete :
      framework.subleadingAmplitudeComplete channel scale momentum)
    (calculation :
      framework.ScaleCancellationCalculation channel scale momentum) :
    framework.truncatedAmplitudeScaleIndependentThroughSubleading
        channel momentum ∧
      framework.residualScaleDependenceIsHigherOrder channel momentum := by
  have result := calculation rgControl complete
  have coefficients :=
    (framework.pionAmplitudeScaleExpansion channel momentum).completion_and_full_invariance_derive_computed_order_invariance
      (framework.pion_amplitude_scale_expansion_is_complete channel momentum)
      ((framework.subleading_complete_iff_omitted_coefficients_vanish channel scale momentum).mp complete)
      (framework.full_amplitude_invariance_preserves_every_formal_coefficient channel momentum result)
  refine ⟨?_, coefficients⟩
  intro left right
  exact coefficients left right

theorem source_scale_cancellation_retains_the_actual_higher_order_compensation
    (framework : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum)
    (rgControl : framework.pionInclusiveRGControlledCouplings)
    (complete : framework.subleadingAmplitudeComplete channel scale momentum)
    (calculation : framework.ScaleCancellationCalculation channel scale momentum) :
    ∀ left right n,
      (framework.pionAmplitudeScaleExpansion channel momentum).retained left n -
        (framework.pionAmplitudeScaleExpansion channel momentum).retained right n =
      -((framework.pionAmplitudeScaleExpansion channel momentum).omitted left n -
        (framework.pionAmplitudeScaleExpansion channel momentum).omitted right n) := by
  have result := calculation rgControl complete
  exact (framework.pionAmplitudeScaleExpansion channel momentum).omitted_terms_cancel_the_actual_retained_residual
    (framework.pion_amplitude_scale_expansion_is_complete channel momentum)
    (framework.full_amplitude_invariance_preserves_every_formal_coefficient channel momentum result)

theorem expected_fitted_coupling_sizes_support_channel_scoped_validity
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (leading :
      framework.leadingCouplingNearLargeLengthValue fit)
    (derivative :
      framework.derivativeCouplingHasExpectedSize fit)
    (interpretation :
      framework.FitValidityInterpretation fit channel) :
    framework.fitSuggestsExpansionValid fit channel :=
  interpretation leading derivative

theorem singlet_fit_supports_expansion_in_declared_channel
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (scale : Scale) (momentum : Momentum)
    (usesData : framework.fitUsesNijmegenPhaseShifts fit channel)
    (optimized : framework.fitOptimizedThroughTwoHundredMeV fit)
    (complete :
      framework.subleadingAmplitudeComplete channel scale momentum)
    (calculation :
      framework.SingletFitCalculation fit channel scale momentum)
    (interpretation :
      framework.FitValidityInterpretation fit channel) :
    framework.leadingCouplingNearLargeLengthValue fit ∧
      framework.derivativeCouplingHasExpectedSize fit ∧
      framework.phaseShiftAgreementGood fit channel ∧
      framework.fitSuggestsExpansionValid fit channel := by
  have result := calculation complete usesData optimized
  exact
    ⟨result.1, result.2.1, result.2.2.2.1,
      framework.expected_fitted_coupling_sizes_support_channel_scoped_validity
        fit channel result.1 result.2.1 interpretation⟩

/--
The three quoted fit values do not make `C0` and `D2` separately
interpretable at order `p^0`. The same fit calculation retains the
combination-only amplitude statement, and the paper's parenthetical
interpretation consumes that statement before returning the qualification.
-/
theorem singlet_fit_retains_c0_d2_combination_scope
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (scale : Scale) (momentum : Momentum)
    (usesData : framework.fitUsesNijmegenPhaseShifts fit channel)
    (optimized : framework.fitOptimizedThroughTwoHundredMeV fit)
    (complete :
      framework.subleadingAmplitudeComplete channel scale momentum)
    (calculation :
      framework.SingletFitCalculation fit channel scale momentum) :
    framework.amplitudeUsesOnlyPionMassCombinationThrough
        fit framework.c0 framework.d2 channel scale momentum
          framework.subleadingOrder ∧
      framework.individualFitValuesNotSeparatelyMeaningfulThrough
        fit framework.c0 framework.d2 channel scale momentum
          framework.subleadingOrder := by
  have result := calculation complete usesData optimized
  have combination := framework.singlet_fit_readback_derives_the_contact_combination
    fit channel scale momentum result.2.2.1
  exact ⟨combination,
    framework.c0_d2_combination_interpretation_is_derived fit channel scale momentum combination⟩

theorem high_momentum_fit_does_not_control_neglected_terms
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (scale : Scale) (momentum : Momentum)
    (usesData : framework.fitUsesNijmegenPhaseShifts fit channel)
    (optimized : framework.fitOptimizedThroughTwoHundredMeV fit)
    (complete :
      framework.subleadingAmplitudeComplete channel scale momentum)
    (fitCalculation :
      framework.SingletFitCalculation fit channel scale momentum)
    (assessment : framework.HighMomentumTruncationAssessment fit channel) :
    framework.phaseShiftAgreementGood fit channel ∧
      ¬framework.neglectedQuadraticTermsControlledAboveHundredMeV
        fit channel := by
  have result := fitCalculation complete usesData optimized
  exact ⟨result.2.2.2.1, assessment result.2.2.2.2⟩

theorem high_momentum_fit_realizes_shared_uncontrolled_truncation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (scale : Scale) (momentum : Momentum)
    (usesData : framework.fitUsesNijmegenPhaseShifts fit channel)
    (optimized : framework.fitOptimizedThroughTwoHundredMeV fit)
    (complete :
      framework.subleadingAmplitudeComplete channel scale momentum)
    (fitCalculation :
      framework.SingletFitCalculation fit channel scale momentum)
    (assessment : framework.HighMomentumTruncationAssessment fit channel) :
    (framework.highMomentumTruncationContext fit channel scale momentum)
      |>.EmpiricallyAdequateButUncontrolledAt
        framework.subleadingOrder
          (framework.regimeOf channel scale momentum) := by
  have result :=
    framework.high_momentum_fit_does_not_control_neglected_terms
      fit channel scale momentum usesData optimized complete
        fitCalculation assessment
  refine ⟨⟨rfl, rfl, complete⟩, ⟨rfl, rfl, result.1⟩, ?_⟩
  intro remainderControlled
  exact result.2 remainderControlled.2.2

theorem coupled_channel_leading_order_forces_zero_mixing_and_d_wave
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (largeLength : framework.largeScatteringLength channel)
    (analogous : framework.coupledPowerCountingAnalogous channel)
    (calculation : framework.CoupledChannelCalculation fit channel) :
    framework.leadingCoupledAmplitudeOnlySComponent channel ∧
      framework.leadingMixingAngleZero channel ∧
      framework.leadingDWavePhaseZero channel := by
  have result := calculation largeLength analogous
  have phases := framework.coupledSMatrixFormulaReadout.zero_amplitudes_determine_phases_on_branch
    channel framework.leadingOrder result.2.1.1 result.2.1.2
    (fun momentum => ⟨(result.1 momentum).1, (result.1 momentum).2.2⟩)
  exact ⟨result.1, fun momentum => (phases momentum).1,
    fun momentum => (phases momentum).2⟩

/--
The completed coupled-channel route retains KSW's literal displayed
S-matrix relation rather than only its named zero-phase consequence.
-/
theorem coupled_channel_calculation_retains_displayed_s_matrix_formula
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (largeLength : framework.largeScatteringLength channel)
    (analogous : framework.coupledPowerCountingAnalogous channel)
    (calculation : framework.CoupledChannelCalculation fit channel) :
    framework.DisplayedCoupledSMatrixFormulaAt
      channel framework.leadingOrder :=
  (calculation largeLength analogous).2.1.1

theorem coupled_channel_predictions_are_parameter_free_after_s_wave_fit
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (largeLength : framework.largeScatteringLength channel)
    (analogous : framework.coupledPowerCountingAnalogous channel)
    (calculation : framework.CoupledChannelCalculation fit channel) :
    framework.subleadingSPhaseCalculated channel ∧
      framework.mixingAndDWaveOnlyLeadingOrder channel ∧
      framework.analyticSubleadingCoupledFormulaDeferred channel ∧
      framework.coupledSPhaseFitted fit channel ∧
      framework.mixingAndDWaveParameterFreeAtDeclaredOrder fit channel :=
  let result := calculation largeLength analogous
  ⟨result.2.2.1, result.2.2.2.1, result.2.2.2.2.1,
    result.2.2.2.2.2.1, result.2.2.2.2.2.2⟩

/-- The first correction relative to the S-wave background is supplied,
but not the first correction relative to each other observable's leading
term. All three observables can still share common phase degree one. -/
theorem coupled_channel_calculation_has_nonuniform_observable_order
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (largeLength : framework.largeScatteringLength channel)
    (analogous : framework.coupledPowerCountingAnalogous channel)
    (calculation : framework.CoupledChannelCalculation fit channel) :
    framework.coupledObservableCalculatedThrough
        channel .sWave (CoupledObservable.sWave.leadingPhaseDegree + 1) ∧
      ¬∀ observable,
        framework.coupledObservableCalculatedThrough
          channel observable (observable.leadingPhaseDegree + 1) := by
  have predictions :=
    framework.coupled_channel_predictions_are_parameter_free_after_s_wave_fit
      fit channel largeLength analogous calculation
  refine ⟨predictions.1, ?_⟩
  intro uniformlySubleading
  exact predictions.2.1.2.1
    (uniformlySubleading .mixingAngle)

/-- The amplitude through order p^0 supplies common phase degree one.
That is next-to-leading for delta_0 but only leading for epsilon_1 and
delta_2. It must not be confused with the earlier zero-mixing background. -/
theorem coupled_calculation_reaches_common_phase_degree_one
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (largeLength : framework.largeScatteringLength channel)
    (analogous : framework.coupledPowerCountingAnalogous channel)
    (calculation : framework.CoupledChannelCalculation fit channel) :
    ∀ observable, framework.coupledObservableCalculatedThrough channel observable 1 := by
  have predictions := framework.coupled_channel_predictions_are_parameter_free_after_s_wave_fit
    fit channel largeLength analogous calculation
  intro observable
  cases observable with
  | sWave => exact predictions.1
  | mixingAngle => exact predictions.2.1.1
  | dWave => exact predictions.2.1.2.2.1

/-- The missing next-order mixing and D-wave calculations concern degree
two, not the already supplied background or degree-one terms. Missing
calculation is not a statement that either physical coefficient vanishes. -/
theorem coupled_calculation_leaves_second_degree_coefficients_unavailable
    (framework : NuclearScatteringFramework
      Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (largeLength : framework.largeScatteringLength channel)
    (analogous : framework.coupledPowerCountingAnalogous channel)
    (calculation : framework.CoupledChannelCalculation fit channel) :
    ¬framework.coupledPhaseCoefficientAvailable channel .mixingAngle 2 ∧
      ¬framework.coupledPhaseCoefficientAvailable channel .dWave 2 := by
  have predictions := framework.coupled_channel_predictions_are_parameter_free_after_s_wave_fit
    fit channel largeLength analogous calculation
  constructor
  · intro next
    exact predictions.2.1.2.1
      ((framework.coupled_coverage_successor_iff channel .mixingAngle 1).mpr
        ⟨predictions.2.1.1, next⟩)
  · intro next
    exact predictions.2.1.2.2.2
      ((framework.coupled_coverage_successor_iff channel .dWave 1).mpr
        ⟨predictions.2.1.2.2.1, next⟩)

def toPostCalibrationPredictionContext
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel) :
    PhysicsLogic.Framework.PostCalibrationPredictionContext
      Channel Fit CoupledObservable Nat where
  selectedDescription := channel
  selectedCalibration := fit
  selectedTarget := .mixingAngle
  selectedRegime := CoupledObservable.mixingAngle.leadingPhaseDegree
  descriptionValidAt := fun channel order =>
    order = CoupledObservable.mixingAngle.leadingPhaseDegree ∧
      framework.largeScatteringLength channel ∧
        framework.coupledPowerCountingAnalogous channel
  calibrationFixesSelectedInputAt := fun fit channel order =>
    order = CoupledObservable.mixingAngle.leadingPhaseDegree ∧
      framework.coupledSPhaseFitted fit channel
  targetOutsideCalibrationAt := fun fit channel target order =>
    order = CoupledObservable.mixingAngle.leadingPhaseDegree ∧
      target ≠ .sWave ∧
        framework.coupledSPhaseFitted fit channel
  noAdditionalCalibrationRequiredAt := fun fit channel target order =>
    order = CoupledObservable.mixingAngle.leadingPhaseDegree ∧
      ¬framework.requiresAdditionalFitParameterAt
        fit channel target order
  targetPredictedAt := fun channel _fit target order =>
    order = CoupledObservable.mixingAngle.leadingPhaseDegree ∧
      framework.coupledObservableCalculatedThrough channel target order

def postCalibrationPredictionModel
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel) :
    PhysicsLogic.Framework.PostCalibrationPredictionModel
      Channel Fit CoupledObservable Nat :=
  (framework.toPostCalibrationPredictionContext fit channel).selectedModel

theorem post_calibration_prediction_model_retains_paper_semantics
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel) :
    framework.toPostCalibrationPredictionContext fit channel
      |>.SelectedPostCalibrationPredictionSemanticsAt
        (framework.postCalibrationPredictionModel fit channel) :=
  rfl

def toPostCalibrationPredictionInterpretation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel) :
    PhysicsLogic.Framework.PostCalibrationPredictionInterpretation
      PionInclusiveRenormalizationTheory
      PionInclusiveRenormalizationWorld
      Channel Fit CoupledObservable Nat where
  theoryUsesPredictionModel := fun theory model =>
    theory = .pionInclusiveTwoNucleonEFT ∧
      model = framework.postCalibrationPredictionModel fit channel ∧
        (framework.toPostCalibrationPredictionContext fit channel).descriptionValidAt
          model.description model.regime
  predictionModelRepresentsWorld := fun model world =>
    world = .selectedTwoNucleonScatteringProblem ∧
      model = framework.postCalibrationPredictionModel fit channel ∧
        (framework.toPostCalibrationPredictionContext fit channel).descriptionValidAt
          model.description model.regime
  theoryClaim := fun _ model claim =>
    (framework.toPostCalibrationPredictionContext fit channel).ClaimHoldsAt
      model claim
  physicalClaim := fun _ model claim =>
    (framework.toPostCalibrationPredictionContext fit channel).ClaimHoldsAt
      model claim

theorem coupled_inputs_realize_shared_post_calibration_setup
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (largeLength : framework.largeScatteringLength channel)
    (analogous : framework.coupledPowerCountingAnalogous channel)
    (calculation : framework.CoupledChannelCalculation fit channel) :
    framework.toPostCalibrationPredictionContext fit channel
      |>.PredictionSetupAt
        (framework.postCalibrationPredictionModel fit channel) := by
  have predictions :=
    framework.coupled_channel_predictions_are_parameter_free_after_s_wave_fit
      fit channel largeLength analogous calculation
  exact
    ⟨⟨rfl, largeLength, analogous⟩,
      ⟨rfl, predictions.2.2.2.1⟩,
      ⟨rfl, by
        change CoupledObservable.mixingAngle ≠ .sWave
        decide, predictions.2.2.2.1⟩,
      ⟨rfl, predictions.2.2.2.2.1⟩⟩

theorem coupled_calculation_realizes_shared_mixing_prediction
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (largeLength : framework.largeScatteringLength channel)
    (analogous : framework.coupledPowerCountingAnalogous channel)
    (calculation : framework.CoupledChannelCalculation fit channel) :
    framework.toPostCalibrationPredictionContext fit channel
      |>.TargetPredictionCalculationAt
        (framework.postCalibrationPredictionModel fit channel) := by
  intro _setup
  have predictions :=
    framework.coupled_channel_predictions_are_parameter_free_after_s_wave_fit
      fit channel largeLength analogous calculation
  exact ⟨rfl, predictions.2.1.1⟩

theorem coupled_inputs_make_shared_post_calibration_route_applicable
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (largeLength : framework.largeScatteringLength channel)
    (analogous : framework.coupledPowerCountingAnalogous channel)
    (calculation : framework.CoupledChannelCalculation fit channel) :
    framework.toPostCalibrationPredictionContext fit channel
      |>.PostCalibrationPredictionRouteApplicableAt
        (framework.postCalibrationPredictionModel fit channel) :=
  framework.toPostCalibrationPredictionContext fit channel
    |>.setup_and_calculation_make_route_applicable
      (framework
        |>.post_calibration_prediction_model_retains_paper_semantics
          fit channel)
      (framework
        |>.coupled_inputs_realize_shared_post_calibration_setup
          fit channel largeLength analogous calculation)
      (framework
        |>.coupled_calculation_realizes_shared_mixing_prediction
          fit channel largeLength analogous calculation)

theorem coupled_mixing_realizes_shared_post_calibration_prediction
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (largeLength : framework.largeScatteringLength channel)
    (analogous : framework.coupledPowerCountingAnalogous channel)
    (calculation : framework.CoupledChannelCalculation fit channel) :
    framework.toPostCalibrationPredictionContext fit channel
      |>.EstablishedPostCalibrationPredictionAt
        (framework.postCalibrationPredictionModel fit channel) := by
  exact
    framework.toPostCalibrationPredictionContext fit channel
      |>.applicable_route_establishes_post_calibration_prediction
        (framework
          |>.coupled_inputs_make_shared_post_calibration_route_applicable
            fit channel largeLength analogous calculation)

/--
KSW's selected coupled-channel route directly realizes the shared
post-calibration prediction at its named model: the large-length description,
S-wave fit, excluded mixing-angle target, no-additional-fit result, and
declared-order prediction hold together.

Primary-source anchors: arXiv v2 pp. 8-9, especially the coupled
3S1-3D1 discussion, the fit of the three A00 parameters, and the statement
that epsilon-one and delta-two have no free parameters after fitting delta-zero.
-/
theorem coupled_mixing_exhibits_nonvacuous_shared_post_calibration_prediction
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (largeLength : framework.largeScatteringLength channel)
    (analogous : framework.coupledPowerCountingAnalogous channel)
    (calculation : framework.CoupledChannelCalculation fit channel) :
    framework.postCalibrationPredictionModel fit channel
      |>.NonvacuousPostCalibrationPredictionAt :=
  framework.toPostCalibrationPredictionContext fit channel
    |>.established_prediction_exhibits_nonvacuous_post_calibration_route
      (framework
        |>.coupled_mixing_realizes_shared_post_calibration_prediction
          fit channel largeLength analogous calculation)

/--
The raw coupled-channel route structurally explains the selected
post-calibration mixing-angle prediction without consuming the established
shared endpoint.
-/
theorem
    coupled_inputs_realize_structural_post_calibration_prediction_explanation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (largeLength : framework.largeScatteringLength channel)
    (analogous : framework.coupledPowerCountingAnalogous channel)
    (calculation : framework.CoupledChannelCalculation fit channel) :
    framework.toPostCalibrationPredictionContext fit channel
      |>.DirectStructuralPostCalibrationPredictionExplanationAt
        (framework.postCalibrationPredictionModel fit channel) :=
  framework.toPostCalibrationPredictionContext fit channel
    |>.applicable_route_realizes_structural_post_calibration_prediction_explanation
      (framework
        |>.coupled_inputs_make_shared_post_calibration_route_applicable
          fit channel largeLength analogous calculation)

/-!
KSW's source-sensitive relation preserves the route in arXiv v2 pp. 8-9:
large scattering length and analogous coupled-channel counting, the three
parameters fitted in the coupled S-wave amplitude, and the leading-order
mixing-angle/D-wave outputs with no further fit parameters. It stores no
shared established prediction.
-/
def kswPostCalibrationPredictionDerivationObtains
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel) :
    KSWPostCalibrationPredictionDerivation → Prop
  | .coupledSPhaseFitAndParameterFreeMixingPrediction =>
      framework.largeScatteringLength channel ∧
        framework.coupledPowerCountingAnalogous channel ∧
          framework.CoupledChannelCalculation fit channel

/--
KSW's typed source derivation reconstructs the raw shared route rather than
storing an established post-calibration prediction.
-/
theorem
    ksw_post_calibration_source_derivation_makes_shared_route_applicable
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (source :
      framework.kswPostCalibrationPredictionDerivationObtains
        fit channel .coupledSPhaseFitAndParameterFreeMixingPrediction) :
    framework.toPostCalibrationPredictionContext fit channel
      |>.PostCalibrationPredictionRouteApplicableAt
        (framework.postCalibrationPredictionModel fit channel) := by
  rcases source with ⟨largeLength, analogous, calculation⟩
  exact
    framework.coupled_inputs_make_shared_post_calibration_route_applicable
      fit channel largeLength analogous calculation

/--
The original coupled S-wave fit and parameter-free mixing prediction realize
the source-sensitive shared explanation without consuming the established
endpoint or ordinary explanation.
-/
theorem
    coupled_s_phase_fit_and_parameter_free_mixing_prediction_realize_source_structural_post_calibration_prediction_explanation
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (source :
      framework.kswPostCalibrationPredictionDerivationObtains
        fit channel .coupledSPhaseFitAndParameterFreeMixingPrediction) :
    framework.toPostCalibrationPredictionContext fit channel
      |>.DirectSourceStructuralPostCalibrationPredictionExplanationAt
        (framework.postCalibrationPredictionModel fit channel)
        KSWPostCalibrationPredictionDerivation.coupledSPhaseFitAndParameterFreeMixingPrediction
        (framework.kswPostCalibrationPredictionDerivationObtains
          fit channel) :=
  framework.toPostCalibrationPredictionContext fit channel
    |>.source_derivation_and_applicable_route_realize_source_structural_post_calibration_prediction_explanation
      .coupledSPhaseFitAndParameterFreeMixingPrediction
      (framework.kswPostCalibrationPredictionDerivationObtains fit channel)
      source
      (framework
        |>.ksw_post_calibration_source_derivation_makes_shared_route_applicable
          fit channel source)

/-- The selected coupled-channel target forms an active neutral prediction sector. -/
theorem coupled_mixing_realizes_active_prediction_sector
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (largeLength : framework.largeScatteringLength channel)
    (analogous : framework.coupledPowerCountingAnalogous channel)
    (calculation : framework.CoupledChannelCalculation fit channel) :
    framework.postCalibrationPredictionModel fit channel
      |>.DirectActivePostCalibrationPredictionAt :=
  framework.toPostCalibrationPredictionContext fit channel
    |>.established_prediction_realizes_active_prediction_sector
      (framework
        |>.coupled_mixing_realizes_shared_post_calibration_prediction
          fit channel largeLength analogous calculation)

/--
The v2 abstract and coupled-channel discussion select the large scattering
length EFT and analogous power counting before the S-wave fit or mixing-angle
prediction. Those validity facts ground the model independently of the fit and
prediction route.
-/
theorem coupled_model_inputs_establish_theory_model_grounding
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (largeLength : framework.largeScatteringLength channel)
    (analogous : framework.coupledPowerCountingAnalogous channel) :
    framework.toPostCalibrationPredictionContext fit channel
      |>.TheoryModelGroundingAt
        (framework.toPostCalibrationPredictionInterpretation fit channel)
        .pionInclusiveTwoNucleonEFT
        .selectedTwoNucleonScatteringProblem
        (framework.postCalibrationPredictionModel fit channel) := by
  have valid :
      (framework.toPostCalibrationPredictionContext fit channel).descriptionValidAt
        (framework.postCalibrationPredictionModel fit channel).description
        (framework.postCalibrationPredictionModel fit channel).regime :=
    ⟨rfl, largeLength, analogous⟩
  have theoryUse :
      framework.toPostCalibrationPredictionInterpretation fit channel
        |>.theoryUsesPredictionModel
          .pionInclusiveTwoNucleonEFT
          (framework.postCalibrationPredictionModel fit channel) :=
    ⟨rfl, rfl, valid⟩
  have worldRepresentation :
      framework.toPostCalibrationPredictionInterpretation fit channel
        |>.predictionModelRepresentsWorld
          (framework.postCalibrationPredictionModel fit channel)
          .selectedTwoNucleonScatteringProblem :=
    ⟨rfl, rfl, valid⟩
  apply
    framework.toPostCalibrationPredictionContext fit channel
      |>.theory_model_inputs_establish_grounding
  · exact
      ⟨framework
          |>.post_calibration_prediction_model_retains_paper_semantics
            fit channel,
        valid⟩
  · exact theoryUse
  · exact worldRepresentation
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem coupled_mixing_establishes_grounded_shared_prediction
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (largeLength : framework.largeScatteringLength channel)
    (analogous : framework.coupledPowerCountingAnalogous channel)
    (calculation : framework.CoupledChannelCalculation fit channel) :
    framework.toPostCalibrationPredictionContext fit channel
      |>.TheoryModelGroundedPostCalibrationPredictionAt
        (framework.toPostCalibrationPredictionInterpretation fit channel)
        .pionInclusiveTwoNucleonEFT
        .selectedTwoNucleonScatteringProblem
        (framework.postCalibrationPredictionModel fit channel) := by
  have established :=
    framework.coupled_mixing_realizes_shared_post_calibration_prediction
      fit channel largeLength analogous calculation
  exact
    framework.toPostCalibrationPredictionContext fit channel
      |>.established_result_and_grounding_establish_grounded_result
        (framework.toPostCalibrationPredictionInterpretation fit channel)
        established
        (framework
          |>.coupled_model_inputs_establish_theory_model_grounding
            fit channel largeLength analogous)

theorem grounded_coupled_mixing_prediction_transfers_every_shared_claim
    (framework :
      NuclearScatteringFramework
        Channel Scale Momentum Coupling Term Order Regime Fit)
    (fit : Fit) (channel : Channel)
    (grounded :
      framework.toPostCalibrationPredictionContext fit channel
        |>.TheoryModelGroundedPostCalibrationPredictionAt
          (framework.toPostCalibrationPredictionInterpretation fit channel)
          .pionInclusiveTwoNucleonEFT
          .selectedTwoNucleonScatteringProblem
          (framework.postCalibrationPredictionModel fit channel)) :
    ∀ claim,
      (framework.toPostCalibrationPredictionContext fit channel
        |>.toTheoryModelContext
          (framework.toPostCalibrationPredictionInterpretation fit channel)
        |>.theoryEntails
          (PhysicsLogic.Framework.PostCalibrationPredictionContext.predictionTheoryAt
            PionInclusiveRenormalizationTheory.pionInclusiveTwoNucleonEFT
            (framework.postCalibrationPredictionModel fit channel))
          claim ()) ∧
        (framework.toPostCalibrationPredictionContext fit channel
          |>.toTheoryModelContext
            (framework.toPostCalibrationPredictionInterpretation fit channel)
          |>.trueIn
            (PhysicsLogic.Framework.PostCalibrationPredictionContext.predictionWorldAt
              PionInclusiveRenormalizationWorld.selectedTwoNucleonScatteringProblem
              (framework.postCalibrationPredictionModel fit channel))
            claim ()) :=
  framework.toPostCalibrationPredictionContext fit channel
    |>.grounded_prediction_transfers_all_claims_to_theory_and_world grounded

namespace Countermodels

theorem one_momentum_agreement_does_not_supply_effective_range_family :
    ∃ observed expansion : Real → Real,
      observed 0 = expansion 0 ∧
        ¬ ∀ momentum : Real, observed momentum = expansion momentum := by
  refine ⟨id, fun _ => 0, rfl, ?_⟩
  intro family
  have atOne := family 1
  norm_num at atOne

theorem loop_integral_does_not_by_itself_supply_resummed_amplitude :
    PionlessPDSFormulaReadout.EquationFivePDSLoopAt
        PionlessPDSFormulaReadout.Countermodels.wrongNamedPDSOutputs ∧
      ¬PionlessPDSFormulaReadout.EquationSixPDSAmplitudeAt
        PionlessPDSFormulaReadout.Countermodels.wrongNamedPDSOutputs := by
  have named := PionlessPDSFormulaReadout.Countermodels.named_pds_outputs_do_not_supply_equations_five_and_six
  constructor
  · exact ⟨named.1.1, named.1.2.1, named.1.2.2.2.1⟩
  · intro amplitude
    have equation := (amplitude.2.2 () () ()).2
    have imaginaryPart := congrArg Complex.im equation
    norm_num [PionlessPDSFormulaReadout.Countermodels.wrongNamedPDSOutputs,
      PionlessPDSFormulaReadout.bubbleDenominatorValueAt] at imaginaryPart

/-- The same interacting amplitude needs graph V for retained-order RG
cancellation, although that insertion is small relative to the leading
Q^(-1) term as Q tends to zero from above. This compares it with the leading
contact amplitude, not with the other Q^0 pion terms. The reconstructed
retained grades are used, not a claim about the full EFT error. -/
theorem scale_independence_requirement_alone_does_not_fix_relative_power_counting :
    let j := PionAmplitudeJet.Diagnostics.unitaryJet
    (j.AdmissibleOn 1 1 (Set.Ioi 0) ∧
      (∀ mu > 0, j.RunsAt mu) ∧
      (∀ left > 0, ∀ right > 0,
        j.leadingCoefficient 1 left = j.leadingCoefficient 1 right ∧
        j.firstCoefficient 1 1 left = j.firstCoefficient 1 1 right) ∧
      (∃ other > 0, j.withoutMassInsertion.firstCoefficient 1 1 other ≠
        j.withoutMassInsertion.firstCoefficient 1 1 1) ∧
      j.leadingCoefficient 1 2 ≠ 0 ∧
      j.firstCoefficient 1 1 2 ≠ j.withoutMassInsertion.firstCoefficient 1 1 2) ∧
    Filter.Tendsto
      (fun Q : Real => ‖(j.firstCoefficient 1 1 2 - j.withoutMassInsertion.firstCoefficient 1 1 2) /
        (j.leadingCoefficient 1 2 / (Q : Complex))‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  dsimp only
  let j := PionAmplitudeJet.Diagnostics.unitaryJet
  have retained := PionAmplitudeJet.Diagnostics.the_actual_model_needs_the_mass_insertion
    1 1 (by norm_num) (by norm_num)
  have leadingNonzero : j.leadingCoefficient 1 2 ≠ 0 := by
    apply div_ne_zero
    · norm_num [j, PionAmplitudeJet.Diagnostics.unitaryJet,
        PionAmplitudeJetCalculus.Diagnostic.unitaryLeadingFlow]
    · exact j.couplings.real_dressing_cannot_vanish_at_positive_momentum 2 1 (by norm_num)
  have insertion : j.firstCoefficient 1 1 2 - j.withoutMassInsertion.firstCoefficient 1 1 2 =
      j.couplings.dressedMassInsertion 1 2 1 (j.couplings.d2 2) := by
    dsimp [PionAmplitudeJet.firstCoefficient, PionAmplitudeJet.withoutMassInsertion,
      PionAmplitudeJet.graphII, PionAmplitudeJet.graphIII, PionAmplitudeJet.leadingCoefficient,
      PionInclusiveRGFlow.pionDiagramLeadingAmplitude, PionInclusiveRGFlow.pionDiagramDenominator,
      PionInclusiveRGFlow.twoLoopPionAmplitude, PionInclusiveRGFlow.pionLogPrefactor,
      PionInclusiveRGFlow.dressedMassInsertion]
    push_cast
    ring
  have changes : j.firstCoefficient 1 1 2 ≠ j.withoutMassInsertion.firstCoefficient 1 1 2 := by
    rw [← sub_ne_zero, insertion]
    apply div_ne_zero
    · have logPositive : 0 < Real.log 2 := Real.log_pos (by norm_num)
      simp only [ne_eq, neg_eq_zero, Complex.ofReal_eq_zero]
      dsimp [j, PionAmplitudeJet.Diagnostics.unitaryJet,
        PionAmplitudeJetCalculus.Diagnostic.unitaryLeadingFlow]
      positivity
    · exact pow_ne_zero 2
        (j.couplings.real_dressing_cannot_vanish_at_positive_momentum 2 1 (by norm_num))
  refine ⟨⟨PionAmplitudeJet.Diagnostics.unitary_jet_is_admissible 1 1 (by norm_num) (by norm_num),
    PionAmplitudeJet.Diagnostics.unitary_jet_runs, retained.1, retained.2,
    leadingNonzero, changes⟩, ?_⟩
  have linear : ContinuousAt
      (fun Q : Real => (Q : Complex) * ((j.firstCoefficient 1 1 2 -
        j.withoutMassInsertion.firstCoefficient 1 1 2) / j.leadingCoefficient 1 2)) 0 := by
    fun_prop
  have limit : Filter.Tendsto
      (fun Q : Real => ‖(Q : Complex) * ((j.firstCoefficient 1 1 2 -
        j.withoutMassInsertion.firstCoefficient 1 1 2) / j.leadingCoefficient 1 2)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using linear.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa only [div_div_eq_mul_div, ← mul_div_assoc, mul_comm] using limit

inductive TestScale where
  | low
  | high
deriving DecidableEq

def subtractionScaleValue : TestScale → Real
  | .low => 2
  | .high => 3

noncomputable def pionlessNucleonMassValue : Real := 4 * Real.pi

def scatteringLengthValue : Real := 1

def constantCouplingValue (_ : TestScale) : Real := 0

def zeroScaleWeightedDerivative (_ : TestScale) : Real := 0

noncomputable def zeroBetaFormula (scale : TestScale) : Real :=
  (pionlessNucleonMassValue / (4 * Real.pi)) *
    constantCouplingValue scale ^ 2 * subtractionScaleValue scale

def PionlessScaleDomain : Prop :=
  0 < pionlessNucleonMassValue ∧
    scatteringLengthValue ≠ 0 ∧
      ∀ scale,
        0 < subtractionScaleValue scale ∧
          -subtractionScaleValue scale + scatteringLengthValue⁻¹ ≠ 0

def ExactBetaEquation : Prop :=
  ∀ scale,
    zeroScaleWeightedDerivative scale = zeroBetaFormula scale

def NontriviallyRuns : Prop :=
  ∃ leftScale rightScale,
    constantCouplingValue leftScale ≠
      constantCouplingValue rightScale

theorem exact_zero_beta_equation_does_not_imply_nontrivial_running :
    PionlessScaleDomain ∧ ExactBetaEquation ∧ ¬NontriviallyRuns := by
  constructor
  · norm_num [PionlessScaleDomain, pionlessNucleonMassValue,
      scatteringLengthValue, subtractionScaleValue, Real.pi_pos]
    intro scale
    cases scale <;> norm_num [subtractionScaleValue]
  constructor
  · intro scale
    cases scale <;>
      norm_num [ExactBetaEquation, zeroScaleWeightedDerivative,
        zeroBetaFormula, constantCouplingValue]
  · intro running
    rcases running with ⟨leftScale, rightScale, valuesDiffer⟩
    exact valuesDiffer rfl

def nonconstantCouplingValue : TestScale → Real
  | .low => 0
  | .high => 1

def incompatibleScaleWeightedDerivative (_ : TestScale) : Real := 0

noncomputable def incompatibleBetaFormula (scale : TestScale) : Real :=
  (pionlessNucleonMassValue / (4 * Real.pi)) *
    nonconstantCouplingValue scale ^ 2 * subtractionScaleValue scale

noncomputable def candidateRunningSolution (scale : TestScale) : Real :=
  (4 * Real.pi / pionlessNucleonMassValue) *
    (1 / (-subtractionScaleValue scale + scatteringLengthValue⁻¹))

def NonconstantRunning : Prop :=
  ∃ leftScale rightScale,
    nonconstantCouplingValue leftScale ≠
      nonconstantCouplingValue rightScale

def IncompatibleExactBetaEquation : Prop :=
  ∀ scale,
    incompatibleScaleWeightedDerivative scale =
      incompatibleBetaFormula scale

def MatchesCandidateRunningSolution : Prop :=
  ∀ scale,
    nonconstantCouplingValue scale = candidateRunningSolution scale

theorem nonconstant_running_does_not_supply_rg_equation_or_solution :
    PionlessScaleDomain ∧ NonconstantRunning ∧
      ¬IncompatibleExactBetaEquation ∧
      ¬MatchesCandidateRunningSolution := by
  constructor
  · norm_num [PionlessScaleDomain, pionlessNucleonMassValue,
      scatteringLengthValue, subtractionScaleValue, Real.pi_pos]
    intro scale
    cases scale <;> norm_num [subtractionScaleValue]
  constructor
  · exact ⟨.low, .high, by norm_num [nonconstantCouplingValue]⟩
  constructor
  · intro betaEquation
    have impossible := betaEquation .low
    have atHigh := betaEquation .high
    norm_num [IncompatibleExactBetaEquation,
      incompatibleScaleWeightedDerivative, incompatibleBetaFormula,
      pionlessNucleonMassValue, nonconstantCouplingValue,
      subtractionScaleValue, Real.pi_ne_zero] at impossible atHigh
  · intro solutionEquation
    have impossible := solutionEquation .low
    norm_num [MatchesCandidateRunningSolution, candidateRunningSolution,
      pionlessNucleonMassValue, subtractionScaleValue,
      scatteringLengthValue, nonconstantCouplingValue,
      Real.pi_ne_zero] at impossible

/--
A named equation-(11) running-solution output does not itself supply the two
displayed coupling values. This blocks replacing the value-level formulas by
an uninspected label.
-/
structure ReducedEquationElevenRunningModel where
  nucleonMassValue : Real
  subtractionScaleValue : Real
  scatteringLengthValue : Real
  effectiveRangeValue : Real
  c0Value : Real
  c2Value : Real

noncomputable def reducedEquationElevenC0Value
    (model : ReducedEquationElevenRunningModel) : Real :=
  (4 * Real.pi / model.nucleonMassValue) *
    (1 /
      (-model.subtractionScaleValue + model.scatteringLengthValue⁻¹))

noncomputable def reducedEquationElevenC2Value
    (model : ReducedEquationElevenRunningModel) : Real :=
  (2 * Real.pi / model.nucleonMassValue) *
    (1 /
      (-model.subtractionScaleValue + model.scatteringLengthValue⁻¹)) ^ 2 *
      model.effectiveRangeValue

def hasNamedPionlessRunningSolution
    (model : ReducedEquationElevenRunningModel) : Prop :=
  0 < model.nucleonMassValue ∧
    0 < model.subtractionScaleValue ∧
      model.scatteringLengthValue ≠ 0 ∧
        -model.subtractionScaleValue + model.scatteringLengthValue⁻¹ ≠ 0 ∧
          model.c0Value = reducedEquationElevenC0Value model

def retainsEquationElevenRunningValues
    (model : ReducedEquationElevenRunningModel) : Prop :=
  model.c0Value = reducedEquationElevenC0Value model ∧
    model.c2Value = reducedEquationElevenC2Value model

noncomputable def wrongEquationElevenRunningModel :
    ReducedEquationElevenRunningModel :=
  { nucleonMassValue := 4 * Real.pi
    subtractionScaleValue := 2
    scatteringLengthValue := 1
    effectiveRangeValue := 1
    c0Value := -1
    c2Value := 0 }

theorem named_running_solution_does_not_supply_equation_eleven_values :
    hasNamedPionlessRunningSolution wrongEquationElevenRunningModel ∧
      ¬retainsEquationElevenRunningValues wrongEquationElevenRunningModel := by
  constructor
  · norm_num [hasNamedPionlessRunningSolution,
      reducedEquationElevenC0Value, wrongEquationElevenRunningModel,
      Real.pi_pos, Real.pi_ne_zero]
  · intro values
    have c2Value := values.2
    norm_num [retainsEquationElevenRunningValues,
      reducedEquationElevenC2Value, wrongEquationElevenRunningModel,
      Real.pi_ne_zero] at c2Value
    field_simp [Real.pi_ne_zero] at c2Value
    norm_num at c2Value

structure FitControlContext where
  fitResidual : Nat
  admittedResidual : Nat
  estimatedNeglectedTerm : Nat
  admittedNeglectedTerm : Nat

def goodButUncontrolled : FitControlContext where
  fitResidual := 0
  admittedResidual := 1
  estimatedNeglectedTerm := 2
  admittedNeglectedTerm := 1

def FitControlContext.GoodAgreement
    (context : FitControlContext) : Prop :=
  context.fitResidual ≤ context.admittedResidual

def FitControlContext.ControlledTruncation
    (context : FitControlContext) : Prop :=
  context.estimatedNeglectedTerm ≤ context.admittedNeglectedTerm

theorem good_fit_does_not_imply_controlled_truncation :
    goodButUncontrolled.GoodAgreement ∧
      ¬goodButUncontrolled.ControlledTruncation := by
  simp [FitControlContext.GoodAgreement,
    FitControlContext.ControlledTruncation, goodButUncontrolled]

structure FittedCouplingHierarchy where
  leadingDeviationPercent : Nat
  maximumExpectedLeadingDeviationPercent : Nat
  derivativeOrder : Nat
  expectedDerivativeOrder : Nat
  subleadingToLeadingPercent : Nat

def FittedCouplingHierarchy.HasExpectedCouplingSizes
    (hierarchy : FittedCouplingHierarchy) : Prop :=
  hierarchy.leadingDeviationPercent ≤
      hierarchy.maximumExpectedLeadingDeviationPercent ∧
    hierarchy.derivativeOrder = hierarchy.expectedDerivativeOrder

def FittedCouplingHierarchy.HasControlledCorrectionHierarchy
    (hierarchy : FittedCouplingHierarchy) : Prop :=
  hierarchy.subleadingToLeadingPercent < 50

def expectedSizesWithLargeCorrection : FittedCouplingHierarchy where
  leadingDeviationPercent := 10
  maximumExpectedLeadingDeviationPercent := 20
  derivativeOrder := 1
  expectedDerivativeOrder := 1
  subleadingToLeadingPercent := 50

theorem expected_coupling_sizes_do_not_establish_controlled_corrections :
    expectedSizesWithLargeCorrection.HasExpectedCouplingSizes ∧
      ¬expectedSizesWithLargeCorrection.HasControlledCorrectionHierarchy := by
  simp [FittedCouplingHierarchy.HasExpectedCouplingSizes,
    FittedCouplingHierarchy.HasControlledCorrectionHierarchy,
    expectedSizesWithLargeCorrection]

/-- A fixed-scale diagnostic in chosen numerical units, using the complete
retained amplitude. At m=mu=1 the reported (C0,D2)=(-3/2,1) and alternative
(-5/2,2) give the same curve. These replacements are not RG trajectories
or a fit to nuclear data. -/
theorem
    reported_c0_and_d2_values_with_combination_only_amplitude_do_not_supply_separate_meaning :
    let reported := PionAmplitudeJet.Diagnostics.unitaryJet.withSubleadingContacts (-1 / 2) 1
    let alternative := PionAmplitudeJet.Diagnostics.unitaryJet.withSubleadingContacts (-3 / 2) 2
    (reported.couplings.PhysicalAt ∧ alternative.couplings.PhysicalAt ∧
      reported.couplings.axialCoupling ≠ 0 ∧
      reported.couplings.c0 1 + reported.firstC0 1 ≠ 0 ∧ reported.couplings.d2 1 ≠ 0 ∧
      ∀ p > 0, reported.leadingCoefficient p 1 = alternative.leadingCoefficient p 1 ∧
        reported.firstCoefficient 1 p 1 = alternative.firstCoefficient 1 p 1) ∧
    ¬(reported.couplings.c0 1 + reported.firstC0 1 =
        alternative.couplings.c0 1 + alternative.firstC0 1 ∧
      reported.couplings.d2 1 = alternative.couplings.d2 1) := by
  dsimp only
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change 0 < 4 * Real.pi ∧ 0 < (1 : Real)
      constructor <;> positivity
    · change 0 < 4 * Real.pi ∧ 0 < (1 : Real)
      constructor <;> positivity
    · norm_num [PionAmplitudeJet.withSubleadingContacts, PionAmplitudeJet.Diagnostics.unitaryJet,
        PionAmplitudeJetCalculus.Diagnostic.unitaryLeadingFlow]
    · norm_num [PionAmplitudeJet.withSubleadingContacts, PionAmplitudeJet.Diagnostics.unitaryJet,
        PionAmplitudeJetCalculus.Diagnostic.unitaryLeadingFlow]
    · norm_num [PionAmplitudeJet.withSubleadingContacts]
    · intro p positive
      refine ⟨rfl, ?_⟩
      exact (PionAmplitudeJet.Diagnostics.unitaryJet.subleading_contact_prediction_eq_iff_combination_eq
        1 p 1 (-1 / 2) 1 (-3 / 2) 2 positive).mpr (by norm_num)
  · norm_num [PionAmplitudeJet.withSubleadingContacts]

theorem running_couplings_do_not_imply_running_physical_amplitude :
    RenormalizationGroup.ScaleMatchingContext.ParametersRun
        RenormalizationGroup.Countermodels.runningButInvariant ∧
      RenormalizationGroup.ScaleMatchingContext.NonvacuousScaleIndependentPredictionsAt
        RenormalizationGroup.Countermodels.runningButInvariant
          () (fun _ => True) :=
  RenormalizationGroup.Countermodels.running_parameters_do_not_imply_running_predictions

structure CoupledOrderContext where
  selectedMultiplicityAtDeclaredOrder : CoupledObservable → Nat
  additionalFitParameterCount : CoupledObservable → Nat
  calculatedOrder : CoupledObservable → Nat
  requiredSubleadingOrder : Nat

def parameterFreeButMixedOrder : CoupledOrderContext where
  selectedMultiplicityAtDeclaredOrder
    | .mixingAngle | .dWave => 1
    | .sWave => 0
  additionalFitParameterCount := fun _ => 0
  calculatedOrder
    | .sWave => 1
    | .mixingAngle | .dWave => 0
  requiredSubleadingOrder := 1

def CoupledOrderContext.ParameterFreeOnSelectedObservables
    (context : CoupledOrderContext) : Prop :=
  ∀ observable,
    0 < context.selectedMultiplicityAtDeclaredOrder observable →
      context.additionalFitParameterCount observable = 0

def CoupledOrderContext.UniformlySubleadingCompleteOnSelectedObservables
    (context : CoupledOrderContext) : Prop :=
  ∀ observable,
    0 < context.selectedMultiplicityAtDeclaredOrder observable →
      context.requiredSubleadingOrder ≤ context.calculatedOrder observable

theorem parameter_free_prediction_does_not_imply_uniform_subleading_completion :
    parameterFreeButMixedOrder.ParameterFreeOnSelectedObservables ∧
      ¬CoupledOrderContext.UniformlySubleadingCompleteOnSelectedObservables
        parameterFreeButMixedOrder := by
  constructor
  · intro observable selected
    cases observable <;>
      norm_num [parameterFreeButMixedOrder] at *
  · intro complete
    have mixingComplete :=
      complete .mixingAngle (by norm_num [parameterFreeButMixedOrder])
    norm_num [parameterFreeButMixedOrder] at mixingComplete

inductive TestMomentum where
  | belowInverseLength
  | outsideInverseLengthWindow
deriving DecidableEq

def testMomentumValue : TestMomentum → Real
  | .belowInverseLength => 0
  | .outsideInverseLengthWindow => 1

def interactionRangeScaleValue : Real := 3

def inverseScatteringLengthScaleValue : Real := 1

def PionlessMomentumAt (momentum : TestMomentum) : Prop :=
  0 ≤ testMomentumValue momentum ∧
    testMomentumValue momentum < interactionRangeScaleValue

def ordinaryMSValidInLargeLengthRegime (momentum : TestMomentum) : Prop :=
  PionlessMomentumAt momentum ∧
    testMomentumValue momentum < inverseScatteringLengthScaleValue

/--
Low momentum relative to the interaction range does not make ordinary MS
uniformly valid in the large-scattering-length regime. The additional
`p << 1 / |a|` window can still exclude a pionless momentum.
-/
theorem pionless_scope_does_not_remove_large_length_ms_restriction :
    PionlessMomentumAt .belowInverseLength ∧
      ordinaryMSValidInLargeLengthRegime .belowInverseLength ∧
        PionlessMomentumAt .outsideInverseLengthWindow ∧
          ¬ordinaryMSValidInLargeLengthRegime .outsideInverseLengthWindow := by
  norm_num [PionlessMomentumAt, ordinaryMSValidInLargeLengthRegime,
    testMomentumValue, interactionRangeScaleValue,
    inverseScatteringLengthScaleValue]

def kswPostCalibrationPredictionModel :
    PhysicsLogic.Framework.PostCalibrationPredictionModel Unit Unit Unit Unit where
  description := ()
  calibration := ()
  target := ()
  regime := ()
  descriptionValidAt := fun _ _ => True
  calibrationFixesSelectedInputAt := fun _ _ _ => True
  targetOutsideCalibrationAt := fun _ _ _ _ => True
  noAdditionalCalibrationRequiredAt := fun _ _ _ _ => True
  targetPredictedAt := fun _ _ _ _ => True

noncomputable def kswPostCalibrationEmpiricalReadout :
    PhysicsLogic.Framework.PostCalibrationEmpiricalBoundaryReadout
      Unit Unit Unit Unit where
  description := ()
  calibration := ()
  target := ()
  regime := ()
  calibrationResidualValue := 0
  targetCalculationResidualValue := 0
  predictedTargetValue := 1
  observedTargetValue := 0
  observationToleranceValue := 1 / 10
  truncationAllowanceValue := 1 / 10

/--
KSW v2 pp. 8-9: fitting the coupled S-wave leaves the mixing/D-wave target
parameter-free at its lower calculated order. This establishes a prediction,
not agreement with an independently supplied target value or uniform
subleading completion.
-/
theorem ksw_realizes_shared_post_calibration_empirical_boundary :
    kswPostCalibrationPredictionModel.MatchesEmpiricalBoundaryAt
        kswPostCalibrationEmpiricalReadout ∧
      kswPostCalibrationEmpiricalReadout.HasEmpiricalDisagreementAt ∧
        ¬kswPostCalibrationEmpiricalReadout.HasEmpiricalAgreementAt ∧
          parameterFreeButMixedOrder.ParameterFreeOnSelectedObservables ∧
            ¬parameterFreeButMixedOrder.UniformlySubleadingCompleteOnSelectedObservables := by
  refine ⟨?_, ?_, ?_,
    parameter_free_prediction_does_not_imply_uniform_subleading_completion.1,
      parameter_free_prediction_does_not_imply_uniform_subleading_completion.2⟩
  · norm_num [
      PhysicsLogic.Framework.PostCalibrationPredictionModel.MatchesEmpiricalBoundaryAt,
      PhysicsLogic.Framework.PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
      kswPostCalibrationPredictionModel, kswPostCalibrationEmpiricalReadout]
  · norm_num [
      PhysicsLogic.Framework.PostCalibrationEmpiricalBoundaryReadout.HasEmpiricalDisagreementAt,
      PhysicsLogic.Framework.PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
      kswPostCalibrationEmpiricalReadout]
  · norm_num [
      PhysicsLogic.Framework.PostCalibrationEmpiricalBoundaryReadout.HasEmpiricalAgreementAt,
      PhysicsLogic.Framework.PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
      kswPostCalibrationEmpiricalReadout]

end Countermodels

end NuclearScatteringFramework

end PhysicsLogic.Papers.KaplanSavageWise1998
