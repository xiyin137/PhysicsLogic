import PhysicsLogic.Framework.LinearResponseTransport
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Equilibrium Noise from Dissipation

Nyquist 1928 and Callen-Welton 1951 independently earned this narrow
technical inference; Kubo 1957 supplies a third independent realization. A
system is valid in a declared equilibrium regime and has a linear dissipative
response to a selected generalized force. Separate paper-local calculations
identify its dissipative value, its spontaneous equilibrium-noise value, and
the quantitative relation between them over a selected frequency sector. A
separate relation retains the convention under which the selected value is a
noise spectrum or correlation.

The established endpoint is output-led. It retains exact selected semantics,
an inhabited equilibrium linear-dissipative setup, the three completed
paper-local calculations, both represented readouts, the selected noise-value
convention, and the frequency-scoped quantitative relation. The
implication-valued readout and relation bridges remain reconstructible route
contracts. Theory/model/world grounding stops at the exact selected setup and
does not assume any calculation, readout, convention, or quantitative output.

The framework does not identify one-sided, positive-frequency, ordered, or
symmetrized conventions. The thermal-transition core below computes ordered
spectral coefficients from a normalized canonical ensemble and actual complex
matrix elements. The selected transition measure can represent a discrete sum
or a continuous spectral density. Its identification with a physical spectral
resolution or Fourier transform is a separate paper-local input, as are
impedance, quantum perturbation theory, observation, and classical limits.

The unsubtracted term in Kubo (1957), equation (3.11b), and Nakano (1956),
equations (2)-(4), independently use the canonical operator-correlation core.
It evaluates the
actual imaginary-time Gibbs trace in a common Hamiltonian representation.
Trace and interchange domains remain explicit; finite matrices realize them.
The full correlation is not identified with Kubo's invariant-subtracted
relaxation, a commutator kernel, or an ordinary DC conductivity.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

namespace ThermalTransitionSpectrum

open MeasureTheory
open scoped ENNReal

/-- The base measure counts states or supplies their density of states; it is
not the canonical probability law. No normalization or temperature assumption
is stored as a proof field. -/
structure CanonicalEnsemble where
  State : Type
  stateMeasurable : MeasurableSpace State
  stateMeasure : @Measure State stateMeasurable
  energy : State → Real
  inverseTemperature : Real

attribute [instance] CanonicalEnsemble.stateMeasurable

namespace CanonicalEnsemble

noncomputable def boltzmannWeight (ensemble : CanonicalEnsemble)
    (state : ensemble.State) : Real :=
  Real.exp (-ensemble.inverseTemperature * ensemble.energy state)

noncomputable def partition (ensemble : CanonicalEnsemble) : Real :=
  ∫ state, ensemble.boltzmannWeight state ∂ensemble.stateMeasure

noncomputable def density (ensemble : CanonicalEnsemble)
    (state : ensemble.State) : Real :=
  ensemble.boltzmannWeight state / ensemble.partition

noncomputable def law (ensemble : CanonicalEnsemble) : Measure ensemble.State :=
  ensemble.stateMeasure.tilted
    (fun state => -ensemble.inverseTemperature * ensemble.energy state)

noncomputable def operatorMean (ensemble : CanonicalEnsemble)
    (operator : ensemble.State → ensemble.State → Complex) : Complex :=
  ∫ state, (ensemble.density state : Complex) * operator state state ∂ensemble.stateMeasure

/-- Integrability is not inferred from a totalized integral or a named
partition value. A zero or divergent partition does not describe equilibrium. -/
def Normalizable (ensemble : CanonicalEnsemble) : Prop :=
  Integrable ensemble.boltzmannWeight ensemble.stateMeasure ∧
    0 < ensemble.partition

theorem normalized_density_integrates_to_one (ensemble : CanonicalEnsemble)
    (normalizable : ensemble.Normalizable) :
    ∫ state, ensemble.density state ∂ensemble.stateMeasure = 1 := by
  rw [show (fun state => ensemble.density state) =
    (fun state => ensemble.boltzmannWeight state / ensemble.partition) from rfl,
    integral_div]
  exact div_self (ne_of_gt normalizable.2)

theorem canonical_law_is_probability (ensemble : CanonicalEnsemble)
    (normalizable : ensemble.Normalizable) : IsProbabilityMeasure ensemble.law := by
  have nonzero : ensemble.stateMeasure ≠ 0 := by
    intro zero
    have := normalizable.2
    simp [partition, zero] at this
  letI : NeZero ensemble.stateMeasure := ⟨nonzero⟩
  exact isProbabilityMeasure_tilted normalizable.1

theorem canonical_density_positive (ensemble : CanonicalEnsemble)
    (normalizable : ensemble.Normalizable) (state : ensemble.State) :
    0 < ensemble.density state :=
  div_pos (Real.exp_pos _) normalizable.2

/-- The canonical ratio is calculated from the endpoint energies, not supplied
as an independent population-balance predicate. -/
theorem density_at_energy_difference (ensemble : CanonicalEnsemble)
    (initial final : ensemble.State) :
    ensemble.density final =
      Real.exp (-ensemble.inverseTemperature *
        (ensemble.energy final - ensemble.energy initial)) *
          ensemble.density initial := by
  unfold density boltzmannWeight
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Energy-basis matrix elements of exp(iHt/hbar) A exp(-iHt/hbar).
The identification of the energy basis with a physical Hamiltonian is a
separate spectral-representation input, not an inferred spectral theorem. -/
noncomputable def heisenbergMatrix (ensemble : CanonicalEnsemble)
    (hbar time : Real) (operator : ensemble.State → ensemble.State → Complex)
    (initial final : ensemble.State) : Complex :=
  Complex.exp (Complex.I *
    (((ensemble.energy initial - ensemble.energy final) * time / hbar : Real) : Complex)) *
      operator initial final

/-- Matrix elements of [H,A] in the same energy representation. -/
def energyCommutator (ensemble : CanonicalEnsemble)
    (operator : ensemble.State → ensemble.State → Complex)
    (initial final : ensemble.State) : Complex :=
  ((ensemble.energy initial - ensemble.energy final : Real) : Complex) *
    operator initial final

theorem heisenberg_matrix_at_zero (ensemble : CanonicalEnsemble)
    (hbar : Real) (operator : ensemble.State → ensemble.State → Complex) :
    ensemble.heisenbergMatrix hbar 0 operator = operator := by
  funext initial final
  simp [heisenbergMatrix]

theorem heisenberg_matrix_time_composition (ensemble : CanonicalEnsemble)
    (hbar firstTime secondTime : Real)
    (operator : ensemble.State → ensemble.State → Complex) :
    ensemble.heisenbergMatrix hbar (firstTime + secondTime) operator =
      ensemble.heisenbergMatrix hbar firstTime
        (ensemble.heisenbergMatrix hbar secondTime operator) := by
  funext initial final
  simp only [heisenbergMatrix, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [mul_add, add_div, Complex.ofReal_add, mul_add]

end CanonicalEnsemble

/-- A selected spectral slice, not a product measure restricted to a possibly
null energy surface. The source supplies its spectral-resolution meaning.
The two matrix-element functions can describe different observables, so their
ordered cross spectrum need not be real or positive. -/
structure TransitionSlice where
  ensemble : CanonicalEnsemble
  Transition : Type
  transitionMeasurable : MeasurableSpace Transition
  transitionMeasure : @Measure Transition transitionMeasurable
  initial : Transition → ensemble.State
  final : Transition → ensemble.State
  firstOperator : ensemble.State → ensemble.State → Complex
  secondOperator : ensemble.State → ensemble.State → Complex

attribute [instance] TransitionSlice.transitionMeasurable

namespace TransitionSlice

def gapAt (slice : TransitionSlice) (transition : slice.Transition) : Real :=
  slice.ensemble.energy (slice.final transition) -
    slice.ensemble.energy (slice.initial transition)

def matrixProduct (slice : TransitionSlice) (transition : slice.Transition) : Complex :=
  slice.firstOperator (slice.initial transition) (slice.final transition) *
    slice.secondOperator (slice.final transition) (slice.initial transition)

noncomputable def forwardIntegrand (slice : TransitionSlice)
    (transition : slice.Transition) : Complex :=
  (slice.ensemble.density (slice.initial transition) : Complex) *
    slice.matrixProduct transition

noncomputable def backwardIntegrand (slice : TransitionSlice)
    (transition : slice.Transition) : Complex :=
  (slice.ensemble.density (slice.final transition) : Complex) *
    slice.matrixProduct transition

noncomputable def forwardSpectrum (slice : TransitionSlice) : Complex :=
  ∫ transition, slice.forwardIntegrand transition ∂slice.transitionMeasure

noncomputable def backwardSpectrum (slice : TransitionSlice) : Complex :=
  ∫ transition, slice.backwardIntegrand transition ∂slice.transitionMeasure

noncomputable def commutatorSpectrum (slice : TransitionSlice) : Complex :=
  slice.forwardSpectrum - slice.backwardSpectrum

noncomputable def symmetrizedSpectrum (slice : TransitionSlice) : Complex :=
  (slice.forwardSpectrum + slice.backwardSpectrum) / 2

/-- The nonzero-gap canonical relaxation coefficient. This totalized quotient
does not represent an invariant zero-frequency contribution. -/
noncomputable def relaxationSpectrum (slice : TransitionSlice) (gap : Real) : Complex :=
  slice.commutatorSpectrum / (gap : Complex)

def HasGap (slice : TransitionSlice) (gap : Real) : Prop :=
  ∀ᵐ transition ∂slice.transitionMeasure, slice.gapAt transition = gap

def ThermalAt (slice : TransitionSlice) (gap : Real) : Prop :=
  slice.ensemble.Normalizable ∧
    0 < slice.ensemble.inverseTemperature ∧
      slice.HasGap gap ∧
        Integrable slice.forwardIntegrand slice.transitionMeasure

def NonvacuousAt (slice : TransitionSlice) (gap : Real) : Prop :=
  slice.ThermalAt gap ∧ gap ≠ 0 ∧ slice.forwardSpectrum ≠ 0

theorem canonical_transition_balance_ae (slice : TransitionSlice) (gap : Real)
    (selected : slice.HasGap gap) :
    slice.backwardIntegrand =ᵐ[slice.transitionMeasure]
      fun transition =>
        (Real.exp (-slice.ensemble.inverseTemperature * gap) : Complex) *
          slice.forwardIntegrand transition := by
  filter_upwards [selected] with transition hgap
  unfold backwardIntegrand forwardIntegrand
  rw [slice.ensemble.density_at_energy_difference
    (slice.initial transition) (slice.final transition)]
  change ((Real.exp (-slice.ensemble.inverseTemperature * slice.gapAt transition) *
    slice.ensemble.density (slice.initial transition) : Real) : Complex) * _ = _
  rw [hgap, Complex.ofReal_mul, mul_assoc]

theorem backward_spectrum_integrable (slice : TransitionSlice) (gap : Real)
    (thermal : slice.ThermalAt gap) :
    Integrable slice.backwardIntegrand slice.transitionMeasure :=
  (thermal.2.2.2.const_mul
    (Real.exp (-slice.ensemble.inverseTemperature * gap) : Complex)).congr
      (slice.canonical_transition_balance_ae gap thermal.2.2.1).symm

theorem canonical_spectral_detailed_balance (slice : TransitionSlice) (gap : Real)
    (selected : slice.HasGap gap) :
    slice.backwardSpectrum =
      (Real.exp (-slice.ensemble.inverseTemperature * gap) : Complex) *
        slice.forwardSpectrum := by
  rw [backwardSpectrum,
    integral_congr_ae (slice.canonical_transition_balance_ae gap selected)]
  exact MeasureTheory.integral_const_mul
    (Real.exp (-slice.ensemble.inverseTemperature * gap) : Complex)
      slice.forwardIntegrand

theorem relaxation_spectrum_from_ordered_weight (slice : TransitionSlice) (gap : Real)
    (selected : slice.HasGap gap) :
    slice.relaxationSpectrum gap =
      ((1 - (Real.exp (-slice.ensemble.inverseTemperature * gap) : Complex)) /
        (gap : Complex)) * slice.forwardSpectrum := by
  unfold relaxationSpectrum commutatorSpectrum
  rw [slice.canonical_spectral_detailed_balance gap selected]
  ring

end TransitionSlice

/-- The imaginary-time canonical kernel, before the invariant contribution
is subtracted in Kubo (3.11). Its zero-gap value is an actual integral. -/
noncomputable def canonicalThermalKernel (inverseTemperature gap : Real) : Real :=
  ∫ parameter in (0 : Real)..inverseTemperature, Real.exp (-parameter * gap)

theorem canonical_thermal_kernel_at_zero (inverseTemperature : Real) :
    canonicalThermalKernel inverseTemperature 0 = inverseTemperature := by
  simp [canonicalThermalKernel]

theorem canonical_thermal_kernel_at_nonzero_gap (inverseTemperature gap : Real)
    (nonzero : gap ≠ 0) :
    canonicalThermalKernel inverseTemperature gap =
      (1 - Real.exp (-inverseTemperature * gap)) / gap := by
  unfold canonicalThermalKernel
  calc
    _ = ∫ parameter in (0 : Real)..inverseTemperature, Real.exp (parameter * (-gap)) := by
      apply intervalIntegral.integral_congr
      intro parameter _
      dsimp only
      rw [neg_mul, mul_neg]
    _ = (-gap)⁻¹ * (Real.exp (-inverseTemperature * gap) - 1) := by
      rw [intervalIntegral.integral_comp_mul_right Real.exp (neg_ne_zero.mpr nonzero), integral_exp]
      simp [mul_neg, neg_mul]
    _ = _ := by rw [inv_neg]; ring

/-- The static value is only a scalar continuation. Application to a complete
zero-frequency spectral measure needs its own invariant-sector argument. -/
noncomputable def oscillatorEnergy (inverseTemperature gap : Real) : Real :=
  if gap = 0 then 1 / inverseTemperature else
    gap / 2 * (1 + Real.exp (-inverseTemperature * gap)) /
      (1 - Real.exp (-inverseTemperature * gap))

theorem thermal_denominator_nonzero {inverseTemperature gap : Real}
    (temperature : 0 < inverseTemperature) (nonzero : gap ≠ 0) :
    1 - Real.exp (-inverseTemperature * gap) ≠ 0 := by
  intro zero
  have exponent : -inverseTemperature * gap = 0 := by
    apply Real.exp_injective
    rw [Real.exp_zero]
    linarith
  exact (mul_ne_zero (neg_ne_zero.mpr (ne_of_gt temperature)) nonzero) exponent

theorem canonical_thermal_kernel_nonzero {inverseTemperature gap : Real}
    (temperature : 0 < inverseTemperature) : canonicalThermalKernel inverseTemperature gap ≠ 0 := by
  by_cases zero : gap = 0
  · rw [zero, canonical_thermal_kernel_at_zero]
    exact ne_of_gt temperature
  · rw [canonical_thermal_kernel_at_nonzero_gap _ _ zero]
    exact div_ne_zero (thermal_denominator_nonzero temperature zero) zero

theorem oscillator_energy_eq_zero_point_plus_planck
    {inverseTemperature gap : Real} (temperature : 0 < inverseTemperature)
    (nonzero : gap ≠ 0) :
    oscillatorEnergy inverseTemperature gap =
      gap / 2 + gap / (Real.exp (inverseTemperature * gap) - 1) := by
  have expNonzero := ne_of_gt (Real.exp_pos (inverseTemperature * gap))
  have expNotOne : Real.exp (inverseTemperature * gap) ≠ 1 := by
    intro equal
    have exponent : inverseTemperature * gap = 0 :=
      Real.exp_injective (equal.trans Real.exp_zero.symm)
    exact mul_ne_zero (ne_of_gt temperature) nonzero exponent
  have difference : Real.exp (inverseTemperature * gap) - 1 ≠ 0 :=
    sub_ne_zero.mpr expNotOne
  rw [oscillatorEnergy, if_neg nonzero, neg_mul, Real.exp_neg]
  generalize Real.exp (inverseTemperature * gap) = exponential at *
  field_simp
  ring

theorem oscillator_energy_eq_hyperbolic_factor
    {inverseTemperature gap : Real} (temperature : 0 < inverseTemperature)
    (nonzero : gap ≠ 0) :
    oscillatorEnergy inverseTemperature gap =
      gap / 2 * (Real.cosh (inverseTemperature * gap / 2) /
        Real.sinh (inverseTemperature * gap / 2)) := by
  let x := inverseTemperature * gap / 2
  have xNonzero : x ≠ 0 := div_ne_zero (mul_ne_zero (ne_of_gt temperature) nonzero)
    (by norm_num)
  have sinhNonzero : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr xNonzero
  have double : Real.exp (inverseTemperature * gap) = (Real.exp x) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    dsimp [x]
    ring
  have exponentialNonzero : Real.exp x ≠ 0 := ne_of_gt (Real.exp_pos x)
  have squareDifference : (Real.exp x) ^ 2 - 1 ≠ 0 := by
    rw [← double]
    intro zero
    have exponent : inverseTemperature * gap = 0 := by
      apply Real.exp_injective
      rw [Real.exp_zero]
      linarith
    exact mul_ne_zero (ne_of_gt temperature) nonzero exponent
  have difference : Real.exp x - (Real.exp x)⁻¹ ≠ 0 := by
    intro zero
    apply sinhNonzero
    rw [Real.sinh_eq, Real.exp_neg, zero]
    norm_num
  rw [oscillator_energy_eq_zero_point_plus_planck temperature nonzero, double]
  change gap / 2 + gap / ((Real.exp x) ^ 2 - 1) =
    gap / 2 * (Real.cosh x / Real.sinh x)
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  generalize Real.exp x = exponential at *
  field_simp [squareDifference]
  ring

namespace TransitionSlice

/-- Both ordered spectral integrals come from the same canonical ensemble and
matrix product. The factor one-half belongs to the symmetrized convention.
Positive and negative nonzero gaps are both covered. -/
theorem canonical_symmetrized_fluctuation_dissipation
    (slice : TransitionSlice) (gap : Real)
    (thermal : slice.ThermalAt gap) (nonzero : gap ≠ 0) :
    slice.symmetrizedSpectrum =
      (oscillatorEnergy slice.ensemble.inverseTemperature gap : Complex) *
        slice.relaxationSpectrum gap := by
  have denominator := thermal_denominator_nonzero thermal.2.1 nonzero
  have gapComplex : (gap : Complex) ≠ 0 := by exact_mod_cast nonzero
  have denominatorComplex :
      (1 - (Real.exp (-slice.ensemble.inverseTemperature * gap) : Complex)) ≠ 0 := by
    exact_mod_cast denominator
  unfold symmetrizedSpectrum relaxationSpectrum commutatorSpectrum oscillatorEnergy
  rw [if_neg nonzero, slice.canonical_spectral_detailed_balance gap thermal.2.2.1]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
  generalize Real.exp (-slice.ensemble.inverseTemperature * gap) = ratio at *
  field_simp [gapComplex, denominatorComplex]

noncomputable def canonicalResponseIntegrand (slice : TransitionSlice)
    (transition : slice.Transition) : Complex :=
  (canonicalThermalKernel slice.ensemble.inverseTemperature (slice.gapAt transition) : Complex) *
    slice.forwardIntegrand transition

/-- Full imaginary-time canonical response. This includes invariant weight;
it is not automatically the source's invariant-subtracted relaxation. -/
noncomputable def canonicalResponseSpectrum (slice : TransitionSlice) : Complex :=
  ∫ transition, slice.canonicalResponseIntegrand transition ∂slice.transitionMeasure

def NonvacuousCanonicalResponseAt (slice : TransitionSlice) (gap : Real) : Prop :=
  slice.ThermalAt gap ∧ slice.canonicalResponseSpectrum ≠ 0

theorem canonical_response_integrand_at_selected_gap (slice : TransitionSlice) (gap : Real)
    (selected : slice.HasGap gap) :
    slice.canonicalResponseIntegrand =ᵐ[slice.transitionMeasure]
      (fun transition => (canonicalThermalKernel slice.ensemble.inverseTemperature gap : Complex) *
        slice.forwardIntegrand transition) := by
  filter_upwards [selected] with transition selection
  simp only [canonicalResponseIntegrand, selection]

theorem canonical_response_spectrum_at_selected_gap (slice : TransitionSlice) (gap : Real)
    (selected : slice.HasGap gap) :
    slice.canonicalResponseSpectrum =
      (canonicalThermalKernel slice.ensemble.inverseTemperature gap : Complex) * slice.forwardSpectrum := by
  rw [canonicalResponseSpectrum,
    integral_congr_ae (slice.canonical_response_integrand_at_selected_gap gap selected)]
  exact integral_const_mul _ _

theorem thermal_canonical_response_is_integrable (slice : TransitionSlice) (gap : Real)
    (thermal : slice.ThermalAt gap) :
    Integrable slice.canonicalResponseIntegrand slice.transitionMeasure :=
  (thermal.2.2.2.const_mul
    (canonicalThermalKernel slice.ensemble.inverseTemperature gap : Complex)).congr
      (slice.canonical_response_integrand_at_selected_gap gap thermal.2.2.1).symm

theorem actual_ordered_weight_gives_nonvacuous_canonical_response
    (slice : TransitionSlice) (gap : Real) (thermal : slice.ThermalAt gap)
    (active : slice.forwardSpectrum ≠ 0) : slice.NonvacuousCanonicalResponseAt gap := by
  refine ⟨thermal, ?_⟩
  rw [slice.canonical_response_spectrum_at_selected_gap gap thermal.2.2.1]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (canonical_thermal_kernel_nonzero thermal.2.1)) active

theorem canonical_response_equals_relaxation_at_nonzero_gap (slice : TransitionSlice) (gap : Real)
    (selected : slice.HasGap gap) (nonzero : gap ≠ 0) :
    slice.canonicalResponseSpectrum = slice.relaxationSpectrum gap := by
  rw [slice.canonical_response_spectrum_at_selected_gap gap selected,
    canonical_thermal_kernel_at_nonzero_gap _ _ nonzero,
    slice.relaxation_spectrum_from_ordered_weight gap selected]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]

theorem canonical_response_at_zero_retains_invariant_weight (slice : TransitionSlice)
    (selected : slice.HasGap 0) :
    slice.canonicalResponseSpectrum =
        (slice.ensemble.inverseTemperature : Complex) * slice.forwardSpectrum ∧
      slice.symmetrizedSpectrum = slice.forwardSpectrum ∧
      slice.commutatorSpectrum = 0 := by
  have balance : slice.backwardSpectrum = slice.forwardSpectrum := by
    simpa using slice.canonical_spectral_detailed_balance 0 selected
  refine ⟨?_, ?_, ?_⟩
  · rw [slice.canonical_response_spectrum_at_selected_gap 0 selected, canonical_thermal_kernel_at_zero]
  · rw [symmetrizedSpectrum, balance]
    ring
  · rw [commutatorSpectrum, balance, sub_self]

/-- The all-gap identity uses the full canonical response. It does not
replace the distinct invariant-subtracted relaxation by this full response. -/
theorem symmetrized_spectrum_is_weighted_full_canonical_response
    (slice : TransitionSlice) (gap : Real) (thermal : slice.ThermalAt gap) :
    slice.symmetrizedSpectrum =
      (oscillatorEnergy slice.ensemble.inverseTemperature gap : Complex) *
        slice.canonicalResponseSpectrum := by
  by_cases zero : gap = 0
  · subst gap
    have values := slice.canonical_response_at_zero_retains_invariant_weight thermal.2.2.1
    rw [values.1, values.2.1]
    have beta : (slice.ensemble.inverseTemperature : Complex) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt thermal.2.1)
    simp [oscillatorEnergy, beta]
  · rw [slice.canonical_response_equals_relaxation_at_nonzero_gap gap thermal.2.2.1 zero]
    exact slice.canonical_symmetrized_fluctuation_dissipation gap thermal zero

/-- Hermiticity is needed for positive self-noise, not for the algebraic
cross-spectrum relation between distinct observables. -/
def IsSelfAdjointPair (slice : TransitionSlice) : Prop :=
  slice.firstOperator = slice.secondOperator ∧
    ∀ initial final,
      slice.firstOperator final initial = star (slice.firstOperator initial final)

noncomputable def selfSpectralWeight (slice : TransitionSlice) : Real :=
  ∫ transition,
    slice.ensemble.density (slice.initial transition) *
      Complex.normSq (slice.firstOperator (slice.initial transition) (slice.final transition))
      ∂slice.transitionMeasure

theorem self_matrix_product_is_norm_square (slice : TransitionSlice)
    (selfAdjoint : slice.IsSelfAdjointPair) (transition : slice.Transition) :
    slice.matrixProduct transition =
      (Complex.normSq (slice.firstOperator
        (slice.initial transition) (slice.final transition)) : Complex) := by
  unfold matrixProduct
  rw [← selfAdjoint.1, selfAdjoint.2 (slice.initial transition) (slice.final transition)]
  exact Complex.mul_conj _

theorem self_spectrum_is_real (slice : TransitionSlice)
    (selfAdjoint : slice.IsSelfAdjointPair) :
    slice.forwardSpectrum = (slice.selfSpectralWeight : Complex) := by
  unfold forwardSpectrum forwardIntegrand
  simp_rw [slice.self_matrix_product_is_norm_square selfAdjoint, ← Complex.ofReal_mul]
  exact integral_complex_ofReal

theorem self_spectral_weight_nonnegative (slice : TransitionSlice)
    (normalizable : slice.ensemble.Normalizable) : 0 ≤ slice.selfSpectralWeight := by
  apply integral_nonneg
  intro transition
  exact mul_nonneg (le_of_lt (slice.ensemble.canonical_density_positive normalizable _))
    (Complex.normSq_nonneg _)

def NonvacuousSelfAt (slice : TransitionSlice) (gap : Real) : Prop :=
  slice.ThermalAt gap ∧ 0 < gap ∧ slice.IsSelfAdjointPair ∧
    0 < slice.selfSpectralWeight

theorem positive_self_noise_is_nonvacuous (slice : TransitionSlice) (gap : Real)
    (active : slice.NonvacuousSelfAt gap) : slice.NonvacuousAt gap := by
  refine ⟨active.1, ne_of_gt active.2.1, ?_⟩
  rw [slice.self_spectrum_is_real active.2.2.1]
  exact_mod_cast ne_of_gt active.2.2.2

theorem self_spectrum_has_canonical_sum_and_difference (slice : TransitionSlice)
    (gap : Real) (selected : slice.HasGap gap)
    (selfAdjoint : slice.IsSelfAdjointPair) :
    slice.forwardSpectrum.re = slice.selfSpectralWeight ∧
      slice.backwardSpectrum.re =
        Real.exp (-slice.ensemble.inverseTemperature * gap) * slice.selfSpectralWeight ∧
      slice.commutatorSpectrum.re =
        (1 - Real.exp (-slice.ensemble.inverseTemperature * gap)) *
          slice.selfSpectralWeight ∧
      (slice.forwardSpectrum + slice.backwardSpectrum).re =
        (1 + Real.exp (-slice.ensemble.inverseTemperature * gap)) *
          slice.selfSpectralWeight := by
  rw [commutatorSpectrum, slice.canonical_spectral_detailed_balance gap selected,
    slice.self_spectrum_is_real selfAdjoint]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  constructor
  · trivial
  constructor
  · trivial
  constructor <;> ring

theorem active_self_noise_has_positive_dissipation (slice : TransitionSlice)
    (gap : Real) (active : slice.NonvacuousSelfAt gap) :
    0 < slice.backwardSpectrum.re ∧ 0 < slice.commutatorSpectrum.re := by
  have sums := slice.self_spectrum_has_canonical_sum_and_difference
    gap active.1.2.2.1 active.2.2.1
  have ratioLess : Real.exp (-slice.ensemble.inverseTemperature * gap) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr active.1.2.1) active.2.1
  rw [sums.2.1, sums.2.2.1]
  exact ⟨mul_pos (Real.exp_pos _) active.2.2.2,
    mul_pos (sub_pos.mpr ratioLess) active.2.2.2⟩

theorem active_self_noise_has_thermal_sum_difference_ratio (slice : TransitionSlice)
    (gap : Real) (active : slice.NonvacuousSelfAt gap) :
    (slice.forwardSpectrum + slice.backwardSpectrum).re /
        slice.commutatorSpectrum.re =
      (1 + Real.exp (-slice.ensemble.inverseTemperature * gap)) /
        (1 - Real.exp (-slice.ensemble.inverseTemperature * gap)) := by
  have sums := slice.self_spectrum_has_canonical_sum_and_difference
    gap active.1.2.2.1 active.2.2.1
  rw [sums.2.2.1, sums.2.2.2]
  exact mul_div_mul_right _ _ (ne_of_gt active.2.2.2)

/-- Invariant matrix elements include entire degenerate energy blocks, not
only diagonal entries. Subtracting a scalar mean is a different operation. -/
noncomputable def invariantPart (ensemble : CanonicalEnsemble)
    (operator : ensemble.State → ensemble.State → Complex)
    (initial final : ensemble.State) : Complex :=
  if ensemble.energy initial = ensemble.energy final then operator initial final else 0

noncomputable def dynamicPart (ensemble : CanonicalEnsemble)
    (operator : ensemble.State → ensemble.State → Complex)
    (initial final : ensemble.State) : Complex :=
  operator initial final - invariantPart ensemble operator initial final

theorem dynamic_part_vanishes_on_equal_energy (ensemble : CanonicalEnsemble)
    (operator : ensemble.State → ensemble.State → Complex)
    (initial final : ensemble.State)
    (equalEnergy : ensemble.energy initial = ensemble.energy final) :
    dynamicPart ensemble operator initial final = 0 := by
  simp [dynamicPart, invariantPart, equalEnergy]

theorem invariant_part_commutes_with_energy (ensemble : CanonicalEnsemble)
    (operator : ensemble.State → ensemble.State → Complex) :
    ensemble.energyCommutator (invariantPart ensemble operator) = 0 := by
  funext initial final
  by_cases equalEnergy : ensemble.energy initial = ensemble.energy final
  · simp [CanonicalEnsemble.energyCommutator, invariantPart, equalEnergy]
  · simp [CanonicalEnsemble.energyCommutator, invariantPart, equalEnergy]

theorem commuting_with_energy_iff_invariant_part (ensemble : CanonicalEnsemble)
    (operator : ensemble.State → ensemble.State → Complex) :
    ensemble.energyCommutator operator = 0 ↔ invariantPart ensemble operator = operator := by
  constructor
  · intro commutes
    funext initial final
    by_cases equalEnergy : ensemble.energy initial = ensemble.energy final
    · simp [invariantPart, equalEnergy]
    · have element := congrFun (congrFun commutes initial) final
      have nonzero : ((ensemble.energy initial - ensemble.energy final : Real) : Complex) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr equalEnergy
      have zero : operator initial final = 0 :=
        (mul_eq_zero.mp element).resolve_left nonzero
      simp [invariantPart, equalEnergy, zero]
  · intro invariant
    rw [← invariant]
    exact invariant_part_commutes_with_energy ensemble operator

theorem invariant_part_is_time_independent (ensemble : CanonicalEnsemble)
    (hbar time : Real) (operator : ensemble.State → ensemble.State → Complex) :
    ensemble.heisenbergMatrix hbar time (invariantPart ensemble operator) =
      invariantPart ensemble operator := by
  funext initial final
  by_cases equalEnergy : ensemble.energy initial = ensemble.energy final
  · simp [CanonicalEnsemble.heisenbergMatrix, invariantPart, equalEnergy]
  · simp [CanonicalEnsemble.heisenbergMatrix, invariantPart, equalEnergy]

theorem dynamic_part_has_no_invariant_block (ensemble : CanonicalEnsemble)
    (operator : ensemble.State → ensemble.State → Complex) :
    invariantPart ensemble (dynamicPart ensemble operator) = 0 := by
  funext initial final
  by_cases equalEnergy : ensemble.energy initial = ensemble.energy final
  · simp [invariantPart, dynamicPart, equalEnergy]
  · simp [invariantPart, equalEnergy]

/-- Subtracting every invariant energy block, including degenerate blocks,
leaves the actual nonzero-gap spectral integrands unchanged. -/
noncomputable def withoutInvariantParts (slice : TransitionSlice) : TransitionSlice :=
  { slice with
    firstOperator := dynamicPart slice.ensemble slice.firstOperator
    secondOperator := dynamicPart slice.ensemble slice.secondOperator }

theorem nonzero_gap_ignores_invariant_blocks (slice : TransitionSlice) (gap : Real)
    (selected : slice.HasGap gap) (nonzero : gap ≠ 0) :
    slice.withoutInvariantParts.forwardIntegrand =ᵐ[slice.transitionMeasure]
        slice.forwardIntegrand ∧
      slice.withoutInvariantParts.backwardIntegrand =ᵐ[slice.transitionMeasure]
        slice.backwardIntegrand := by
  have product : slice.withoutInvariantParts.matrixProduct =ᵐ[slice.transitionMeasure]
      slice.matrixProduct := by
    filter_upwards [selected] with transition hgap
    have distinct : slice.ensemble.energy (slice.initial transition) ≠
        slice.ensemble.energy (slice.final transition) := by
      intro equalEnergy
      apply nonzero
      rw [← hgap]
      simp [gapAt, equalEnergy]
    simp [withoutInvariantParts, matrixProduct, dynamicPart, invariantPart,
      distinct, Ne.symm distinct]
  constructor
  · filter_upwards [product] with transition equalProduct
    exact congrArg ((slice.ensemble.density (slice.initial transition) : Complex) * ·)
      equalProduct
  · filter_upwards [product] with transition equalProduct
    exact congrArg ((slice.ensemble.density (slice.final transition) : Complex) * ·)
      equalProduct

theorem nonzero_spectra_survive_invariant_subtraction (slice : TransitionSlice) (gap : Real)
    (selected : slice.HasGap gap) (nonzero : gap ≠ 0) :
    slice.withoutInvariantParts.forwardSpectrum = slice.forwardSpectrum ∧
      slice.withoutInvariantParts.backwardSpectrum = slice.backwardSpectrum := by
  have integrands := slice.nonzero_gap_ignores_invariant_blocks gap selected nonzero
  exact ⟨integral_congr_ae integrands.1, integral_congr_ae integrands.2⟩

/-- Reversing the transition and exchanging the observables is the opposite
ordered spectral line of the same system, with the same transition measure. -/
def reversedPair (slice : TransitionSlice) : TransitionSlice :=
  { slice with
    initial := slice.final
    final := slice.initial
    firstOperator := slice.secondOperator
    secondOperator := slice.firstOperator }

theorem reversed_pair_swaps_ordered_spectra (slice : TransitionSlice) :
    slice.reversedPair.forwardSpectrum = slice.backwardSpectrum ∧
      slice.reversedPair.backwardSpectrum = slice.forwardSpectrum := by
  constructor <;> apply integral_congr_ae <;> apply Filter.Eventually.of_forall
  all_goals intro transition; simp [reversedPair, forwardIntegrand, backwardIntegrand,
    matrixProduct, mul_comm]

theorem reversed_pair_has_opposite_gap (slice : TransitionSlice) (gap : Real)
    (selected : slice.HasGap gap) : slice.reversedPair.HasGap (-gap) := by
  filter_upwards [selected] with transition hgap
  change slice.ensemble.energy (slice.initial transition) -
    slice.ensemble.energy (slice.final transition) = -gap
  rw [← hgap]
  unfold gapAt
  ring

theorem reversed_pair_is_thermal (slice : TransitionSlice) (gap : Real)
    (thermal : slice.ThermalAt gap) : slice.reversedPair.ThermalAt (-gap) := by
  refine ⟨thermal.1, thermal.2.1, slice.reversed_pair_has_opposite_gap gap thermal.2.2.1, ?_⟩
  apply (slice.backward_spectrum_integrable gap thermal).congr
  apply Filter.Eventually.of_forall
  intro transition
  simp [reversedPair, forwardIntegrand, backwardIntegrand, matrixProduct, mul_comm]

/-- The contribution p_i A(t_first)_ij B(t_second)_ji uses both
Heisenberg evolutions from the same energy function. -/
noncomputable def orderedTwoTimeIntegrand (slice : TransitionSlice)
    (hbar firstTime secondTime : Real) (transition : slice.Transition) : Complex :=
  (slice.ensemble.density (slice.initial transition) : Complex) *
    slice.ensemble.heisenbergMatrix hbar firstTime slice.firstOperator
      (slice.initial transition) (slice.final transition) *
    slice.ensemble.heisenbergMatrix hbar secondTime slice.secondOperator
      (slice.final transition) (slice.initial transition)

theorem ordered_two_time_integrand_has_energy_phase (slice : TransitionSlice)
    (hbar firstTime secondTime : Real) (transition : slice.Transition) :
    slice.orderedTwoTimeIntegrand hbar firstTime secondTime transition =
      Complex.exp (Complex.I *
        ((slice.gapAt transition * (secondTime - firstTime) / hbar : Real) : Complex)) *
          slice.forwardIntegrand transition := by
  unfold orderedTwoTimeIntegrand CanonicalEnsemble.heisenbergMatrix
  unfold forwardIntegrand matrixProduct gapAt
  calc
    _ = (Complex.exp (Complex.I *
          (((slice.ensemble.energy (slice.initial transition) -
            slice.ensemble.energy (slice.final transition)) * firstTime / hbar : Real) : Complex)) *
        Complex.exp (Complex.I *
          (((slice.ensemble.energy (slice.final transition) -
            slice.ensemble.energy (slice.initial transition)) * secondTime / hbar : Real) : Complex))) *
          ((slice.ensemble.density (slice.initial transition) : Complex) *
            (slice.firstOperator (slice.initial transition) (slice.final transition) *
              slice.secondOperator (slice.final transition) (slice.initial transition))) := by ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 2
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub]
      ring

theorem ordered_two_time_integrand_is_stationary (slice : TransitionSlice)
    (hbar firstTime secondTime shift : Real) :
    slice.orderedTwoTimeIntegrand hbar (firstTime + shift) (secondTime + shift) =
      slice.orderedTwoTimeIntegrand hbar firstTime secondTime := by
  funext transition
  rw [slice.ordered_two_time_integrand_has_energy_phase,
    slice.ordered_two_time_integrand_has_energy_phase]
  rw [show secondTime + shift - (firstTime + shift) = secondTime - firstTime by ring]

theorem ordered_two_time_line_has_constant_norm (slice : TransitionSlice)
    (hbar firstTime secondTime : Real) (transition : slice.Transition) :
    ‖slice.orderedTwoTimeIntegrand hbar firstTime secondTime transition‖ =
      ‖slice.forwardIntegrand transition‖ := by
  rw [slice.ordered_two_time_integrand_has_energy_phase, norm_mul, Complex.norm_exp]
  simp

theorem nonzero_undamped_line_is_not_time_integrable (slice : TransitionSlice)
    (hbar : Real) (transition : slice.Transition)
    (active : slice.forwardIntegrand transition ≠ 0) :
    ¬Integrable (fun time : Real => slice.orderedTwoTimeIntegrand hbar 0 time transition)
      volume := by
  intro integrable
  have normIntegrable := integrable.norm
  simp_rw [slice.ordered_two_time_line_has_constant_norm] at normIntegrable
  have finite : IsFiniteMeasure (volume : Measure Real) :=
    (integrable_const_iff_isFiniteMeasure (norm_ne_zero_iff.mpr active)).mp normIntegrable
  have impossible := finite.measure_univ_lt_top
  simp only [Real.volume_univ, lt_self_iff_false] at impossible

/-- This is cancellation of one selected spectral-line phase, not existence
of an ordinary Fourier integral for undamped finite-dimensional dynamics. -/
theorem negative_fourier_kernel_selects_the_energy_gap (slice : TransitionSlice)
    (hbar frequency time : Real) (hbarNonzero : hbar ≠ 0)
    (selected : slice.HasGap (hbar * frequency)) :
    (fun transition => Complex.exp (-Complex.I * ((frequency * time : Real) : Complex)) *
      slice.orderedTwoTimeIntegrand hbar 0 time transition) =ᵐ[slice.transitionMeasure]
        slice.forwardIntegrand := by
  filter_upwards [selected] with transition hgap
  rw [slice.ordered_two_time_integrand_has_energy_phase, hgap, sub_zero]
  have phase : hbar * frequency * time / hbar = frequency * time := by
    field_simp
  rw [phase, ← mul_assoc, ← Complex.exp_add]
  simp

end TransitionSlice

/-- Frequencies may have different spectral fibres and measures, but not
different Hamiltonians, temperatures, or observables. The measures still need
a physical spectral-resolution interpretation supplied by the paper. -/
structure SpectralFamily (Frequency : Type*) where
  ensemble : CanonicalEnsemble
  firstOperator : ensemble.State → ensemble.State → Complex
  secondOperator : ensemble.State → ensemble.State → Complex
  Transition : Frequency → Type
  transitionMeasurable : (frequency : Frequency) → MeasurableSpace (Transition frequency)
  transitionMeasure : (frequency : Frequency) →
    @Measure (Transition frequency) (transitionMeasurable frequency)
  initial : (frequency : Frequency) → Transition frequency → ensemble.State
  final : (frequency : Frequency) → Transition frequency → ensemble.State

namespace SpectralFamily

def sliceAt {Frequency : Type*} (family : SpectralFamily Frequency)
    (frequency : Frequency) : TransitionSlice where
  ensemble := family.ensemble
  Transition := family.Transition frequency
  transitionMeasurable := family.transitionMeasurable frequency
  transitionMeasure := family.transitionMeasure frequency
  initial := family.initial frequency
  final := family.final frequency
  firstOperator := family.firstOperator
  secondOperator := family.secondOperator

def ThermalOn {Frequency : Type*} (family : SpectralFamily Frequency)
    (sector : Frequency → Prop) (gap : Frequency → Real) : Prop :=
  ∀ frequency, sector frequency → (family.sliceAt frequency).ThermalAt (gap frequency)

def NonvacuousOn {Frequency : Type*} (family : SpectralFamily Frequency)
    (sector : Frequency → Prop) (gap : Frequency → Real) : Prop :=
  family.ThermalOn sector gap ∧
    ∃ frequency, sector frequency ∧ (family.sliceAt frequency).NonvacuousAt (gap frequency)

theorem common_system_has_one_canonical_law {Frequency : Type*}
    (family : SpectralFamily Frequency) (frequency : Frequency) (gap : Real)
    (active : (family.sliceAt frequency).NonvacuousAt gap) :
    IsProbabilityMeasure family.ensemble.law :=
  family.ensemble.canonical_law_is_probability active.1.1

theorem fixed_system_fluctuation_dissipation {Frequency : Type*}
    (family : SpectralFamily Frequency) (sector : Frequency → Prop) (gap : Frequency → Real)
    (thermal : family.ThermalOn sector gap) :
    ∀ frequency, sector frequency → gap frequency ≠ 0 →
      (family.sliceAt frequency).symmetrizedSpectrum =
        (oscillatorEnergy family.ensemble.inverseTemperature (gap frequency) : Complex) *
          (family.sliceAt frequency).relaxationSpectrum (gap frequency) := by
  intro frequency selected nonzero
  exact (family.sliceAt frequency).canonical_symmetrized_fluctuation_dissipation
    (gap frequency) (thermal frequency selected) nonzero

def pairEnergyGap {Frequency : Type*} (family : SpectralFamily Frequency)
    (states : family.ensemble.State × family.ensemble.State) : Real :=
  family.ensemble.energy states.2 - family.ensemble.energy states.1

noncomputable def canonicalPairMeasure {Frequency : Type*} (family : SpectralFamily Frequency) :
    Measure (family.ensemble.State × family.ensemble.State) :=
  family.ensemble.stateMeasure.prod family.ensemble.stateMeasure

noncomputable def canonicalForwardIntegrand {Frequency : Type*} (family : SpectralFamily Frequency)
    (states : family.ensemble.State × family.ensemble.State) : Complex :=
  (family.ensemble.density states.1 : Complex) *
    (family.firstOperator states.1 states.2 * family.secondOperator states.2 states.1)

noncomputable def canonicalBackwardIntegrand {Frequency : Type*} (family : SpectralFamily Frequency)
    (states : family.ensemble.State × family.ensemble.State) : Complex :=
  (family.ensemble.density states.2 : Complex) *
    (family.firstOperator states.1 states.2 * family.secondOperator states.2 states.1)

/-- A band selects state pairs by their energy difference. This is not a
restriction to a potentially null constant-energy surface. The interpretation
of the basis measure and matrix kernels is still a physical source input. -/
noncomputable def canonicalForwardBand {Frequency : Type*} (family : SpectralFamily Frequency)
    (band : Set Real) : Complex :=
  ∫ states in family.pairEnergyGap ⁻¹' band,
    family.canonicalForwardIntegrand states ∂family.canonicalPairMeasure

noncomputable def canonicalBackwardBand {Frequency : Type*} (family : SpectralFamily Frequency)
    (band : Set Real) : Complex :=
  ∫ states in family.pairEnergyGap ⁻¹' band,
    family.canonicalBackwardIntegrand states ∂family.canonicalPairMeasure

noncomputable def canonicalResponsePairIntegrand {Frequency : Type*}
    (family : SpectralFamily Frequency) (states : family.ensemble.State × family.ensemble.State) : Complex :=
  (canonicalThermalKernel family.ensemble.inverseTemperature (family.pairEnergyGap states) : Complex) *
    family.canonicalForwardIntegrand states

noncomputable def canonicalResponseBand {Frequency : Type*} (family : SpectralFamily Frequency)
    (band : Set Real) : Complex :=
  ∫ states in family.pairEnergyGap ⁻¹' band,
    family.canonicalResponsePairIntegrand states ∂family.canonicalPairMeasure

noncomputable def invariantPairIntegrand {Frequency : Type*}
    (family : SpectralFamily Frequency) (states : family.ensemble.State × family.ensemble.State) : Complex :=
  (family.ensemble.density states.1 : Complex) *
    (TransitionSlice.invariantPart family.ensemble family.firstOperator states.1 states.2 *
      TransitionSlice.invariantPart family.ensemble family.secondOperator states.2 states.1)

noncomputable def invariantCorrelationWeight {Frequency : Type*}
    (family : SpectralFamily Frequency) : Complex :=
  ∫ states, family.invariantPairIntegrand states ∂family.canonicalPairMeasure

theorem invariant_pair_integrand_is_zero_gap_indicator {Frequency : Type*}
    (family : SpectralFamily Frequency) :
    (family.pairEnergyGap ⁻¹' {0}).indicator family.canonicalForwardIntegrand =
      family.invariantPairIntegrand := by
  classical
  funext states
  by_cases equalEnergy : family.ensemble.energy states.1 = family.ensemble.energy states.2
  · simp [pairEnergyGap, equalEnergy, canonicalForwardIntegrand,
      invariantPairIntegrand, TransitionSlice.invariantPart]
  · have opposite : family.ensemble.energy states.2 ≠ family.ensemble.energy states.1 :=
      Ne.symm equalEnergy
    simp [pairEnergyGap, sub_ne_zero.mpr opposite, equalEnergy,
      invariantPairIntegrand, TransitionSlice.invariantPart]

theorem invariant_correlation_is_zero_gap_band {Frequency : Type*}
    (family : SpectralFamily Frequency) (measurableEnergy : Measurable family.ensemble.energy) :
    family.invariantCorrelationWeight = family.canonicalForwardBand {0} := by
  have measurableGap : Measurable family.pairEnergyGap :=
    (measurableEnergy.comp measurable_snd).sub (measurableEnergy.comp measurable_fst)
  rw [canonicalForwardBand, ← integral_indicator (measurableGap (measurableSet_singleton 0)),
    family.invariant_pair_integrand_is_zero_gap_indicator]
  rfl

theorem canonical_response_zero_band_is_beta_invariant_weight {Frequency : Type*}
    (family : SpectralFamily Frequency) (measurableEnergy : Measurable family.ensemble.energy) :
    family.canonicalResponseBand {0} =
      (family.ensemble.inverseTemperature : Complex) * family.invariantCorrelationWeight := by
  have measurableGap : Measurable family.pairEnergyGap :=
    (measurableEnergy.comp measurable_snd).sub (measurableEnergy.comp measurable_fst)
  rw [family.invariant_correlation_is_zero_gap_band measurableEnergy]
  unfold canonicalResponseBand canonicalForwardBand
  calc
    _ = ∫ states in family.pairEnergyGap ⁻¹' {0},
        (family.ensemble.inverseTemperature : Complex) * family.canonicalForwardIntegrand states
          ∂family.canonicalPairMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableGap (measurableSet_singleton 0))] with states inBand
      have zeroGap : family.pairEnergyGap states = 0 := inBand
      simp only [canonicalResponsePairIntegrand, zeroGap, canonical_thermal_kernel_at_zero]
    _ = _ := integral_const_mul _ _

theorem canonical_response_splits_zero_and_nonzero_gaps {Frequency : Type*}
    (family : SpectralFamily Frequency) (measurableEnergy : Measurable family.ensemble.energy)
    (integrable : Integrable family.canonicalResponsePairIntegrand family.canonicalPairMeasure) :
    family.canonicalResponseBand {0} + family.canonicalResponseBand ({0}ᶜ) =
      family.canonicalResponseBand Set.univ := by
  have measurableGap : Measurable family.pairEnergyGap :=
    (measurableEnergy.comp measurable_snd).sub (measurableEnergy.comp measurable_fst)
  unfold canonicalResponseBand
  rw [Set.preimage_compl, Set.preimage_univ, Measure.restrict_univ]
  exact integral_add_compl (measurableGap (measurableSet_singleton 0)) integrable

/-- Keep individual state pairs as spectral labels before any regrouping by
frequency. The reference measure will carry the state-pair multiplicities. -/
noncomputable def canonicalPairFamily {Frequency : Type*} (family : SpectralFamily Frequency) :
    SpectralFamily (family.ensemble.State × family.ensemble.State) where
  ensemble := family.ensemble
  firstOperator := family.firstOperator
  secondOperator := family.secondOperator
  Transition := fun _ => Unit
  transitionMeasurable := fun _ => ⊤
  transitionMeasure := fun _ => Measure.dirac ()
  initial := fun states _ => states.1
  final := fun states _ => states.2

theorem canonical_pair_coefficients_are_matrix_products {Frequency : Type*}
    (family : SpectralFamily Frequency) (states : family.ensemble.State × family.ensemble.State) :
    (family.canonicalPairFamily.sliceAt states).forwardSpectrum =
        family.canonicalForwardIntegrand states ∧
      (family.canonicalPairFamily.sliceAt states).backwardSpectrum =
        family.canonicalBackwardIntegrand states := by
  letI : MeasurableSpace Unit := ⊤
  constructor
  · change (∫ _ : Unit, family.canonicalForwardIntegrand states ∂Measure.dirac ()) = _
    rw [integral_dirac]
  · change (∫ _ : Unit, family.canonicalBackwardIntegrand states ∂Measure.dirac ()) = _
    rw [integral_dirac]

theorem canonical_pair_is_thermal {Frequency : Type*} (family : SpectralFamily Frequency)
    (normalizable : family.ensemble.Normalizable)
    (temperature : 0 < family.ensemble.inverseTemperature)
    (states : family.ensemble.State × family.ensemble.State) :
    (family.canonicalPairFamily.sliceAt states).ThermalAt (family.pairEnergyGap states) := by
  refine ⟨normalizable, temperature, ?_, ?_⟩
  · exact Filter.Eventually.of_forall (fun _ => rfl)
  · letI : MeasurableSpace Unit := ⊤
    change Integrable (fun _ : Unit => family.canonicalForwardIntegrand states) (Measure.dirac ())
    exact integrable_const _

end SpectralFamily

namespace CanonicalOperatorCorrelation

set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped BigOperators
noncomputable section

variable {Frequency : Type*}

def phase (family : SpectralFamily Frequency) (hbar time : Real)
    (states : family.ensemble.State × family.ensemble.State) : Complex :=
  Complex.exp (Complex.I * ((family.pairEnergyGap states * time / hbar : Real) : Complex))

def timeIntegrand (family : SpectralFamily Frequency) (hbar time : Real)
    (states : family.ensemble.State × family.ensemble.State) : Complex :=
  phase family hbar time states * family.canonicalResponsePairIntegrand states

def timeCorrelation (family : SpectralFamily Frequency) (hbar time : Real) : Complex :=
  ∫ states, timeIntegrand family hbar time states ∂family.canonicalPairMeasure

def imaginaryPairIntegrand (family : SpectralFamily Frequency) (hbar time lambda : Real)
    (states : family.ensemble.State × family.ensemble.State) : Complex :=
  (Real.exp (-lambda * family.pairEnergyGap states) : Complex) *
    (phase family hbar time states * family.canonicalForwardIntegrand states)

theorem each_imaginary_time_pair_is_integrable
    (family : SpectralFamily Frequency) (hbar time : Real)
    (states : family.ensemble.State × family.ensemble.State) :
    IntervalIntegrable (fun lambda => imaginaryPairIntegrand family hbar time lambda states)
      volume 0 family.ensemble.inverseTemperature := by
  apply Continuous.intervalIntegrable
  exact (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).mul continuous_const

theorem the_imaginary_time_pair_integral_retains_the_zero_gap
    (family : SpectralFamily Frequency) (hbar time : Real)
    (states : family.ensemble.State × family.ensemble.State) :
    (∫ lambda in (0 : Real)..family.ensemble.inverseTemperature,
      imaginaryPairIntegrand family hbar time lambda states) =
        timeIntegrand family hbar time states := by
  simp only [imaginaryPairIntegrand]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  unfold timeIntegrand SpectralFamily.canonicalResponsePairIntegrand canonicalThermalKernel
  ring

def boltzmannDividedDifference (ensemble : CanonicalEnsemble)
    (initial final : ensemble.State) : Real :=
  canonicalThermalKernel ensemble.inverseTemperature
    (ensemble.energy final - ensemble.energy initial) * ensemble.boltzmannWeight initial

theorem the_equal_energy_divided_difference_is_beta_times_population
    (ensemble : CanonicalEnsemble) (initial final : ensemble.State)
    (equalEnergy : ensemble.energy initial = ensemble.energy final) :
    boltzmannDividedDifference ensemble initial final =
      ensemble.inverseTemperature * ensemble.boltzmannWeight initial := by
  simp [boltzmannDividedDifference, equalEnergy, canonical_thermal_kernel_at_zero]

theorem the_nonzero_energy_divided_difference_has_the_printed_quotient
    (ensemble : CanonicalEnsemble) (initial final : ensemble.State)
    (differentEnergy : ensemble.energy initial ≠ ensemble.energy final) :
    boltzmannDividedDifference ensemble initial final =
      (ensemble.boltzmannWeight final - ensemble.boltzmannWeight initial) /
        (ensemble.energy initial - ensemble.energy final) := by
  have nonzero : ensemble.energy final - ensemble.energy initial ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm differentEnergy)
  have weight : ensemble.boltzmannWeight final =
      Real.exp (-ensemble.inverseTemperature * (ensemble.energy final - ensemble.energy initial)) *
        ensemble.boltzmannWeight initial := by
    unfold CanonicalEnsemble.boltzmannWeight
    rw [← Real.exp_add]
    congr 1
    ring
  rw [boltzmannDividedDifference, canonical_thermal_kernel_at_nonzero_gap _ _ nonzero, weight]
  rw [show ensemble.energy initial - ensemble.energy final =
    -(ensemble.energy final - ensemble.energy initial) by ring]
  field_simp
  ring

/-- Exponentials and traces are physical data. Their common Hamiltonian,
energy representation, and analytic domains are separate propositions. -/
structure Operators (Operator : Type*) [Ring Operator] [Algebra Complex Operator]
    (ensemble : CanonicalEnsemble) where
  hbar : Real
  hamiltonian : Operator
  exponential : Complex → Operator
  coefficients : Operator →ₗ[Complex] (ensemble.State → ensemble.State → Complex)
  trace : Operator →ₗ[Complex] Complex

namespace Operators

variable {Operator : Type*} [Ring Operator] [Algebra Complex Operator]
  {ensemble : CanonicalEnsemble}

def gibbsWeight (data : Operators Operator ensemble) : Operator :=
  data.exponential (-ensemble.inverseTemperature)

def normalizedMean (data : Operators Operator ensemble) (observable : Operator) : Complex :=
  data.trace (data.gibbsWeight * observable) / data.trace data.gibbsWeight

def imaginaryConjugate (data : Operators Operator ensemble) (lambda : Real)
    (observable : Operator) : Operator :=
  data.exponential lambda * observable * data.exponential (-lambda)

def heisenberg (data : Operators Operator ensemble) (time : Real)
    (observable : Operator) : Operator :=
  data.exponential (Complex.I * ((time / data.hbar : Real) : Complex)) * observable *
    data.exponential (-Complex.I * ((time / data.hbar : Real) : Complex))

def thermalIntegrand (data : Operators Operator ensemble)
    (first second : Operator) (time lambda : Real) : Complex :=
  data.normalizedMean (data.imaginaryConjugate lambda first * data.heisenberg time second)

def thermalIntegral (data : Operators Operator ensemble) (first second : Operator) (time : Real) : Complex :=
  ∫ lambda in (0 : Real)..ensemble.inverseTemperature, data.thermalIntegrand first second time lambda

def HamiltonianActionAt (data : Operators Operator ensemble) : Prop :=
  ∀ operator initial final,
    data.coefficients (data.hamiltonian * operator) initial final =
      (ensemble.energy initial : Complex) * data.coefficients operator initial final ∧
    data.coefficients (operator * data.hamiltonian) initial final =
      data.coefficients operator initial final * (ensemble.energy final : Complex)

def ExponentialActionAt (data : Operators Operator ensemble) : Prop :=
  ∀ parameter operator initial final,
    data.coefficients (data.exponential parameter * operator) initial final =
      Complex.exp (parameter * (ensemble.energy initial : Complex)) * data.coefficients operator initial final ∧
    data.coefficients (operator * data.exponential parameter) initial final =
      data.coefficients operator initial final * Complex.exp (parameter * (ensemble.energy final : Complex))

def TraceProductAt (data : Operators Operator ensemble) (left right : Operator) : Prop :=
  Integrable (fun states : ensemble.State × ensemble.State =>
    data.coefficients left states.1 states.2 * data.coefficients right states.2 states.1)
      (ensemble.stateMeasure.prod ensemble.stateMeasure) ∧
  data.trace (left * right) = ∫ states : ensemble.State × ensemble.State,
    data.coefficients left states.1 states.2 * data.coefficients right states.2 states.1
      ∂(ensemble.stateMeasure.prod ensemble.stateMeasure)

def RepresentationAt [StarRing Operator] (data : Operators Operator ensemble) : Prop := by
  classical
  exact ensemble.Normalizable ∧ 0 < ensemble.inverseTemperature ∧ 0 < data.hbar ∧
    ensemble.stateMeasure = Measure.count ∧ Function.Injective data.coefficients ∧
    (∀ initial final, data.coefficients 1 initial final = if initial = final then 1 else 0) ∧
    (∀ operator initial final, data.coefficients (star operator) initial final =
      star (data.coefficients operator final initial)) ∧
    star data.hamiltonian = data.hamiltonian ∧ data.HamiltonianActionAt ∧
    data.ExponentialActionAt ∧ data.trace data.gibbsWeight = (ensemble.partition : Complex)

def PairTraceDomainsAt (data : Operators Operator ensemble)
    (first second : Operator) (time : Real) : Prop :=
  ∀ lambda, data.TraceProductAt (data.gibbsWeight * data.imaginaryConjugate lambda first)
    (data.heisenberg time second)

theorem the_common_exponential_fixes_both_time_evolutions
    (data : Operators Operator ensemble) (action : data.ExponentialActionAt)
    (operator : Operator) (time lambda : Real) (initial final : ensemble.State) :
    data.coefficients (data.imaginaryConjugate lambda operator) initial final =
      (Real.exp (-lambda * (ensemble.energy final - ensemble.energy initial)) : Complex) *
        data.coefficients operator initial final ∧
    data.coefficients (data.heisenberg time operator) initial final =
      ensemble.heisenbergMatrix data.hbar time (data.coefficients operator) initial final := by
  constructor
  · rw [imaginaryConjugate, (action _ _ initial final).2, (action _ _ initial final).1]
    rw [mul_right_comm, ← Complex.exp_add, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  · rw [heisenberg, (action _ _ initial final).2, (action _ _ initial final).1]
    rw [mul_right_comm, ← Complex.exp_add]
    unfold CanonicalEnsemble.heisenbergMatrix
    congr 2
    push_cast
    ring

theorem actual_operator_traces_derive_the_imaginary_time_pair_integral
    (family : SpectralFamily Frequency) (data : Operators Operator family.ensemble)
    (first second : Operator)
    (action : data.ExponentialActionAt)
    (partition : data.trace data.gibbsWeight = (family.ensemble.partition : Complex))
    (firstCoefficients : data.coefficients first = family.firstOperator)
    (secondCoefficients : data.coefficients second = family.secondOperator)
    (time lambda : Real) (domain : data.PairTraceDomainsAt first second time) :
    data.thermalIntegrand first second time lambda =
      ∫ states, imaginaryPairIntegrand family data.hbar time lambda states ∂family.canonicalPairMeasure := by
  unfold thermalIntegrand normalizedMean
  rw [← mul_assoc, (domain lambda).2, partition, ← integral_div]
  apply integral_congr_ae
  filter_upwards [] with states
  rw [gibbsWeight, (action _ _ states.1 states.2).1,
    (the_common_exponential_fixes_both_time_evolutions data action first time lambda states.1 states.2).1,
    (the_common_exponential_fixes_both_time_evolutions data action second time lambda states.2 states.1).2,
    firstCoefficients, secondCoefficients]
  unfold imaginaryPairIntegrand phase SpectralFamily.canonicalForwardIntegrand
    SpectralFamily.pairEnergyGap CanonicalEnsemble.heisenbergMatrix CanonicalEnsemble.density
    CanonicalEnsemble.boltzmannWeight
  rw [Complex.ofReal_exp]
  push_cast
  ring

/-- A lower interchange of imaginary-time and state-pair integrals. No
spectral response value occurs in this mathematical obligation. -/
def IntegralInterchangeAt (family : SpectralFamily Frequency) (hbar time : Real) : Prop :=
  IntervalIntegrable (fun lambda =>
    ∫ states, imaginaryPairIntegrand family hbar time lambda states ∂family.canonicalPairMeasure)
      volume 0 family.ensemble.inverseTemperature ∧
  (∫ lambda in (0 : Real)..family.ensemble.inverseTemperature,
    ∫ states, imaginaryPairIntegrand family hbar time lambda states ∂family.canonicalPairMeasure) =
      ∫ states, (∫ lambda in (0 : Real)..family.ensemble.inverseTemperature,
        imaginaryPairIntegrand family hbar time lambda states) ∂family.canonicalPairMeasure

theorem the_actual_thermal_trace_derives_the_full_canonical_correlation
    (family : SpectralFamily Frequency) (data : Operators Operator family.ensemble)
    (first second : Operator)
    (action : data.ExponentialActionAt)
    (partition : data.trace data.gibbsWeight = (family.ensemble.partition : Complex))
    (firstCoefficients : data.coefficients first = family.firstOperator)
    (secondCoefficients : data.coefficients second = family.secondOperator)
    (time : Real) (domain : data.PairTraceDomainsAt first second time)
    (interchange : IntegralInterchangeAt family data.hbar time) :
    IntervalIntegrable (data.thermalIntegrand first second time) volume 0 family.ensemble.inverseTemperature ∧
      data.thermalIntegral first second time = timeCorrelation family data.hbar time := by
  have integrands : data.thermalIntegrand first second time =
      fun lambda => ∫ states, imaginaryPairIntegrand family data.hbar time lambda states ∂family.canonicalPairMeasure := by
    funext lambda
    exact actual_operator_traces_derive_the_imaginary_time_pair_integral
      family data first second action partition firstCoefficients secondCoefficients time lambda domain
  refine ⟨by rw [integrands]; exact interchange.1, ?_⟩
  rw [thermalIntegral, integrands, interchange.2]
  apply integral_congr_ae
  filter_upwards [] with states
  exact the_imaginary_time_pair_integral_retains_the_zero_gap family data.hbar time states

def NonvacuousCanonicalCorrelationAt [StarRing Operator]
    (family : SpectralFamily Frequency) (data : Operators Operator family.ensemble)
    (first second : Operator) (time : Real) : Prop :=
  data.RepresentationAt ∧ star first = first ∧ star second = second ∧
    data.coefficients first = family.firstOperator ∧ data.coefficients second = family.secondOperator ∧
    IntervalIntegrable (data.thermalIntegrand first second time) volume 0 family.ensemble.inverseTemperature ∧
    data.thermalIntegral first second time = timeCorrelation family data.hbar time ∧
    timeCorrelation family data.hbar time ≠ 0

theorem represented_operators_and_trace_domains_derive_a_nonvacuous_correlation
    [StarRing Operator] (family : SpectralFamily Frequency)
    (data : Operators Operator family.ensemble) (first second : Operator)
    (representation : data.RepresentationAt) (firstHermitian : star first = first)
    (secondHermitian : star second = second)
    (firstCoefficients : data.coefficients first = family.firstOperator)
    (secondCoefficients : data.coefficients second = family.secondOperator)
    (time : Real) (domain : data.PairTraceDomainsAt first second time)
    (interchange : IntegralInterchangeAt family data.hbar time)
    (active : timeCorrelation family data.hbar time ≠ 0) :
    NonvacuousCanonicalCorrelationAt family data first second time := by
  have original := representation
  obtain ⟨_normalizable, _beta, _hbar, _count, _faithful, _identity, _adjoint,
    _hamiltonianHermitian, _hamiltonian, exponential, partition⟩ := representation
  exact ⟨original, firstHermitian, secondHermitian, firstCoefficients, secondCoefficients,
    (the_actual_thermal_trace_derives_the_full_canonical_correlation family data first second
      exponential partition firstCoefficients secondCoefficients time domain interchange).1,
    (the_actual_thermal_trace_derives_the_full_canonical_correlation family data first second
      exponential partition firstCoefficients secondCoefficients time domain interchange).2, active⟩

end Operators

namespace Finite

open Operators
variable {State : Type} [Fintype State] [DecidableEq State]
local instance : MeasurableSpace State := ⊤

abbrev ensemble (energy : State → Real) (inverseTemperature : Real) : CanonicalEnsemble where
  State := State
  stateMeasurable := ⊤
  stateMeasure := Measure.count
  energy := energy
  inverseTemperature := inverseTemperature

def operators (energy : State → Real) (inverseTemperature hbar : Real) :
    Operators (Matrix State State Complex) (ensemble energy inverseTemperature) where
  hbar := hbar
  hamiltonian := Matrix.diagonal (fun state => (energy state : Complex))
  exponential := fun parameter => Matrix.diagonal
    (fun state => Complex.exp (parameter * (energy state : Complex)))
  coefficients := LinearMap.id
  trace := Matrix.traceLinearMap State Complex Complex

def family (energy : State → Real) (inverseTemperature : Real)
    (first second : Matrix State State Complex) : SpectralFamily (State × State) where
  ensemble := ensemble energy inverseTemperature
  firstOperator := first
  secondOperator := second
  Transition := fun _ => Unit
  transitionMeasurable := fun _ => ⊤
  transitionMeasure := fun _ => Measure.dirac ()
  initial := fun states _ => states.1
  final := fun states _ => states.2

theorem the_operator_coefficients_are_the_actual_matrix_entries
    (energy : State → Real) (inverseTemperature hbar : Real) (operator : Matrix State State Complex)
    (initial final : State) :
    (operators energy inverseTemperature hbar).coefficients operator initial final = operator initial final := rfl

omit [DecidableEq State] in
theorem the_finite_partition_is_positive [Nonempty State]
    (energy : State → Real) (inverseTemperature : Real) :
    (ensemble energy inverseTemperature).Normalizable := by
  refine ⟨integrable_count_iff.mpr (hasSum_fintype _).summable, ?_⟩
  change 0 < ∫ state : State, Real.exp (-inverseTemperature * energy state) ∂Measure.count
  rw [integral_count]
  exact Finset.sum_pos (fun state _ => Real.exp_pos _) Finset.univ_nonempty

theorem the_matrix_gibbs_trace_is_the_partition
    (energy : State → Real) (inverseTemperature hbar : Real) :
    (operators energy inverseTemperature hbar).trace (operators energy inverseTemperature hbar).gibbsWeight =
      ((ensemble energy inverseTemperature).partition : Complex) := by
  simp only [operators, gibbsWeight, Matrix.traceLinearMap_apply, Matrix.trace_diagonal]
  change (∑ state : State, Complex.exp (-(inverseTemperature : Complex) * (energy state : Complex))) =
    ((∫ state : State, Real.exp (-inverseTemperature * energy state) ∂Measure.count : Real) : Complex)
  rw [integral_count]
  push_cast
  rfl

theorem the_matrix_exponential_has_its_actual_energy_action
    (energy : State → Real) (inverseTemperature hbar : Real) :
    (operators energy inverseTemperature hbar).ExponentialActionAt := by
  intro parameter operator initial final
  exact ⟨Matrix.diagonal_mul _ _ _ _, Matrix.mul_diagonal _ _ _ _⟩

theorem actual_finite_matrices_realize_the_common_hamiltonian_representation [Nonempty State]
    (energy : State → Real) (inverseTemperature hbar : Real)
    (positiveTemperature : 0 < inverseTemperature) (positiveHbar : 0 < hbar) :
    (operators energy inverseTemperature hbar).RepresentationAt := by
  refine ⟨the_finite_partition_is_positive energy inverseTemperature, positiveTemperature, positiveHbar,
    rfl, ?_, ?_, ?_, ?_, ?_, the_matrix_exponential_has_its_actual_energy_action energy inverseTemperature hbar,
    the_matrix_gibbs_trace_is_the_partition energy inverseTemperature hbar⟩
  · intro left right equality
    exact equality
  · intro initial final
    rw [the_operator_coefficients_are_the_actual_matrix_entries energy inverseTemperature hbar
      (1 : Matrix State State Complex) initial final]
    by_cases same : initial = final <;> simp [Matrix.one_apply, same]
  · intro operator initial final
    rfl
  · ext initial final
    by_cases same : initial = final <;> simp [operators, Matrix.star_apply, same, Ne.symm]
  · intro operator initial final
    exact ⟨Matrix.diagonal_mul _ _ _ _, Matrix.mul_diagonal _ _ _ _⟩

theorem actual_finite_matrix_products_have_the_required_trace_sum
    (energy : State → Real) (inverseTemperature hbar : Real) (left right : Matrix State State Complex) :
    (operators energy inverseTemperature hbar).TraceProductAt left right := by
  refine ⟨Integrable.of_finite, ?_⟩
  change Matrix.trace (left * right) = ∫ states : State × State,
    left states.1 states.2 * right states.2 states.1 ∂(Measure.count.prod Measure.count)
  rw [integral_prod _ Integrable.of_finite, integral_count]
  simp_rw [integral_count]
  rfl

omit [DecidableEq State] in
theorem finite_pair_integrals_are_the_actual_double_sums
    (energy : State → Real) (inverseTemperature : Real)
    (first second : Matrix State State Complex) (integrand : State × State → Complex) :
    (∫ states, integrand states ∂(family energy inverseTemperature first second).canonicalPairMeasure) =
      ∑ initial : State, ∑ final : State, integrand (initial, final) := by
  change (∫ states : State × State, integrand states ∂(Measure.count.prod Measure.count)) = _
  rw [integral_prod _ Integrable.of_finite, integral_count]
  simp_rw [integral_count]

omit [DecidableEq State] in
theorem finite_matrices_supply_the_actual_imaginary_time_interchange
    (energy : State → Real) (inverseTemperature hbar time : Real)
    (first second : Matrix State State Complex) :
    IntegralInterchangeAt (family energy inverseTemperature first second) hbar time := by
  let system := family energy inverseTemperature first second
  have term (initial final : State) := each_imaginary_time_pair_is_integrable system hbar time (initial, final)
  have row (initial : State) : IntervalIntegrable
      (fun lambda => ∑ final : State, imaginaryPairIntegrand system hbar time lambda (initial, final))
        volume 0 inverseTemperature := by
    convert IntervalIntegrable.sum Finset.univ (fun final _ => term initial final) using 1
    funext lambda
    exact (Finset.sum_apply lambda (Finset.univ : Finset State)
      (fun final : State => fun parameter : Real => imaginaryPairIntegrand system hbar time parameter (initial, final))).symm
  unfold IntegralInterchangeAt
  simp_rw [finite_pair_integrals_are_the_actual_double_sums]
  constructor
  · convert IntervalIntegrable.sum Finset.univ (fun initial _ => row initial) using 1
    funext lambda
    exact (Finset.sum_apply lambda (Finset.univ : Finset State)
      (fun initial : State => fun parameter : Real => ∑ final : State,
        imaginaryPairIntegrand system hbar time parameter (initial, final))).symm
  · change (∫ lambda in (0 : Real)..inverseTemperature,
      ∑ initial : State, ∑ final : State, imaginaryPairIntegrand system hbar time lambda (initial, final)) =
        ∑ initial : State, ∑ final : State, ∫ lambda in (0 : Real)..inverseTemperature,
          imaginaryPairIntegrand system hbar time lambda (initial, final)
    rw [intervalIntegral.integral_finset_sum (s := Finset.univ) (fun initial _ => row initial)]
    apply Finset.sum_congr rfl
    intro initial _
    exact intervalIntegral.integral_finset_sum (s := Finset.univ) (fun final _ => term initial final)

theorem the_finite_thermal_trace_has_the_actual_full_spectral_kernel
    (energy : State → Real) (inverseTemperature hbar time : Real)
    (first second : Matrix State State Complex) :
    IntervalIntegrable ((operators energy inverseTemperature hbar).thermalIntegrand first second time)
      volume 0 inverseTemperature ∧
    (operators energy inverseTemperature hbar).thermalIntegral first second time =
      timeCorrelation (family energy inverseTemperature first second) hbar time := by
  apply the_actual_thermal_trace_derives_the_full_canonical_correlation
    (family energy inverseTemperature first second) (operators energy inverseTemperature hbar) first second
    (the_matrix_exponential_has_its_actual_energy_action energy inverseTemperature hbar)
    (the_matrix_gibbs_trace_is_the_partition energy inverseTemperature hbar) rfl rfl time
  · intro lambda
    exact actual_finite_matrix_products_have_the_required_trace_sum energy inverseTemperature hbar _ _
  · exact finite_matrices_supply_the_actual_imaginary_time_interchange energy inverseTemperature hbar time first second

def density (energy : State → Real) (inverseTemperature : Real) : Matrix State State Complex :=
  Matrix.diagonal (fun state => ((ensemble energy inverseTemperature).density state : Complex))

theorem the_normalized_operator_trace_uses_the_actual_gibbs_density
    (energy : State → Real) (inverseTemperature hbar : Real) (observable : Matrix State State Complex) :
    (operators energy inverseTemperature hbar).normalizedMean observable =
      Matrix.trace (density energy inverseTemperature * observable) := by
  rw [normalizedMean, the_matrix_gibbs_trace_is_the_partition]
  simp only [operators, gibbsWeight, Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag,
    Matrix.diagonal_mul, density]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro state _
  change Complex.exp (-(inverseTemperature : Complex) * (energy state : Complex)) * observable state state /
    ((ensemble energy inverseTemperature).partition : Complex) =
      (((ensemble energy inverseTemperature).density state : Real) : Complex) * observable state state
  simp only [CanonicalEnsemble.density, CanonicalEnsemble.boltzmannWeight]
  push_cast
  ring

theorem the_actual_density_is_normalized [Nonempty State]
    (energy : State → Real) (inverseTemperature : Real) :
    Matrix.trace (density energy inverseTemperature) = 1 := by
  have normalized := (ensemble energy inverseTemperature).normalized_density_integrates_to_one
    (the_finite_partition_is_positive energy inverseTemperature)
  change (∫ state : State, (ensemble energy inverseTemperature).density state ∂Measure.count) = 1 at normalized
  rw [integral_count] at normalized
  simp only [density, Matrix.trace_diagonal, ← Complex.ofReal_sum, normalized, Complex.ofReal_one]

theorem the_actual_density_has_positive_quadratic_expectations [Nonempty State]
    (energy : State → Real) (inverseTemperature : Real) (test : Matrix State State Complex) :
    0 ≤ (Matrix.trace (density energy inverseTemperature * star test * test)).re ∧
      (Matrix.trace (density energy inverseTemperature * star test * test)).im = 0 := by
  have value : Matrix.trace (density energy inverseTemperature * star test * test) =
      ((∑ initial, ∑ final, (ensemble energy inverseTemperature).density initial *
        Complex.normSq (test final initial) : Real) : Complex) := by
    change (∑ initial, ∑ final, (density energy inverseTemperature * star test) initial final * test final initial) = _
    simp only [density, Matrix.diagonal_mul, Matrix.star_apply, mul_assoc]
    have product (entry : Complex) : star entry * entry = (Complex.normSq entry : Complex) := by
      rw [mul_comm]
      exact Complex.mul_conj entry
    simp_rw [product]
    push_cast
    rfl
  rw [value]
  constructor
  · apply Finset.sum_nonneg
    intro initial _
    apply Finset.sum_nonneg
    intro final _
    exact mul_nonneg ((ensemble energy inverseTemperature).canonical_density_positive
      (the_finite_partition_is_positive energy inverseTemperature) initial).le (Complex.normSq_nonneg _)
  · rfl

end Finite
end
end CanonicalOperatorCorrelation

/-- A density and its reference measure are inseparable. This data can
describe discrete lines, a gap density, or an angular-frequency density;
physical reconstruction, convergence, and coordinate conventions are separate
propositions, with no FDT conclusion stored as a proof field. -/
structure BandResolution {Frequency : Type*} (family : SpectralFamily Frequency) where
  frequencyMeasurable : MeasurableSpace Frequency
  frequencyMeasure : @Measure Frequency frequencyMeasurable
  energyGap : Frequency → Real

private noncomputable def weightedGapMeasure {Sample : Type*} [MeasurableSpace Sample]
    (measure : Measure Sample) (gap : Sample → Real) (weight : Sample → Complex)
    (window : Set Real) : VectorMeasure Real Complex :=
  ((measure.restrict (gap ⁻¹' window)).withDensityᵥ weight).map gap

private theorem weighted_gap_measure_apply {Sample : Type*} [MeasurableSpace Sample]
    (measure : Measure Sample) (gap : Sample → Real) (weight : Sample → Complex)
    (window band : Set Real) (measurableGap : Measurable gap) (measurableBand : MeasurableSet band)
    (integrable : IntegrableOn weight (gap ⁻¹' window) measure) :
    weightedGapMeasure measure gap weight window band =
      ∫ sample in gap ⁻¹' (band ∩ window), weight sample ∂measure := by
  unfold weightedGapMeasure
  rw [VectorMeasure.map_apply _ measurableGap measurableBand,
    withDensityᵥ_apply integrable (measurableGap measurableBand),
    Measure.restrict_restrict (measurableGap measurableBand)]
  rfl

namespace BandResolution

variable {Frequency : Type*} {family : SpectralFamily Frequency}

def frequencyBand (resolution : BandResolution family) (band : Set Real) : Set Frequency :=
  resolution.energyGap ⁻¹' band

noncomputable def forwardBand (resolution : BandResolution family) (band : Set Real) : Complex :=
  letI : MeasurableSpace Frequency := resolution.frequencyMeasurable
  ∫ frequency in resolution.frequencyBand band,
    (family.sliceAt frequency).forwardSpectrum ∂resolution.frequencyMeasure

noncomputable def backwardBand (resolution : BandResolution family) (band : Set Real) : Complex :=
  letI : MeasurableSpace Frequency := resolution.frequencyMeasurable
  ∫ frequency in resolution.frequencyBand band,
    (family.sliceAt frequency).backwardSpectrum ∂resolution.frequencyMeasure

noncomputable def forwardSpectralMeasure (resolution : BandResolution family)
    (window : Set Real) : VectorMeasure Real Complex :=
  letI : MeasurableSpace Frequency := resolution.frequencyMeasurable
  weightedGapMeasure resolution.frequencyMeasure resolution.energyGap
    (fun frequency => (family.sliceAt frequency).forwardSpectrum) window

noncomputable def backwardSpectralMeasure (resolution : BandResolution family)
    (window : Set Real) : VectorMeasure Real Complex :=
  letI : MeasurableSpace Frequency := resolution.frequencyMeasurable
  weightedGapMeasure resolution.frequencyMeasure resolution.energyGap
    (fun frequency => (family.sliceAt frequency).backwardSpectrum) window

noncomputable def symmetrizedBand (resolution : BandResolution family) (band : Set Real) : Complex :=
  (resolution.forwardBand band + resolution.backwardBand band) / 2

noncomputable def relaxationBand (resolution : BandResolution family) (band : Set Real) : Complex :=
  letI : MeasurableSpace Frequency := resolution.frequencyMeasurable
  ∫ frequency in resolution.frequencyBand band,
    (family.sliceAt frequency).relaxationSpectrum (resolution.energyGap frequency)
      ∂resolution.frequencyMeasure

noncomputable def weightedRelaxationBand (resolution : BandResolution family)
    (band : Set Real) : Complex :=
  letI : MeasurableSpace Frequency := resolution.frequencyMeasurable
  ∫ frequency in resolution.frequencyBand band,
    (oscillatorEnergy family.ensemble.inverseTemperature (resolution.energyGap frequency) : Complex) *
      (family.sliceAt frequency).relaxationSpectrum (resolution.energyGap frequency)
        ∂resolution.frequencyMeasure

def BandAdmissible (resolution : BandResolution family) (band : Set Real) : Prop :=
  letI : MeasurableSpace Frequency := resolution.frequencyMeasurable
  Measurable resolution.energyGap ∧ MeasurableSet band ∧
    IntegrableOn (fun frequency => (family.sliceAt frequency).forwardSpectrum)
      (resolution.frequencyBand band) resolution.frequencyMeasure ∧
    IntegrableOn (fun frequency => (family.sliceAt frequency).backwardSpectrum)
      (resolution.frequencyBand band) resolution.frequencyMeasure

def WeightedRelaxationIntegrableOn (resolution : BandResolution family) (band : Set Real) : Prop :=
  letI : MeasurableSpace Frequency := resolution.frequencyMeasurable
  IntegrableOn (fun frequency =>
    (oscillatorEnergy family.ensemble.inverseTemperature (resolution.energyGap frequency) : Complex) *
      (family.sliceAt frequency).relaxationSpectrum (resolution.energyGap frequency))
    (resolution.frequencyBand band) resolution.frequencyMeasure

/-- A physical resolution reconstructs both ordered state-pair integrals on
every measurable sub-band of its declared window. The contract contains no
relaxation spectrum or thermal-factor equality. -/
def ReconstructsCanonicalOn (resolution : BandResolution family) (window : Set Real) : Prop :=
  MeasurableSet window ∧ SigmaFinite family.ensemble.stateMeasure ∧
    Measurable family.ensemble.energy ∧
    ∀ band, MeasurableSet band → band ⊆ window →
      resolution.BandAdmissible band ∧
      IntegrableOn family.canonicalForwardIntegrand (family.pairEnergyGap ⁻¹' band)
        family.canonicalPairMeasure ∧
      IntegrableOn family.canonicalBackwardIntegrand (family.pairEnergyGap ⁻¹' band)
        family.canonicalPairMeasure ∧
      resolution.forwardBand band = family.canonicalForwardBand band ∧
      resolution.backwardBand band = family.canonicalBackwardBand band

def NonvacuousBandAt (resolution : BandResolution family) (window band : Set Real) : Prop :=
  resolution.ReconstructsCanonicalOn window ∧ family.ensemble.Normalizable ∧
    0 < family.ensemble.inverseTemperature ∧ MeasurableSet band ∧ band ⊆ window ∧
    resolution.forwardBand band ≠ 0

/-- This convention is appropriate for an energy-gap density. With gap
hbar*omega it must not be silently replaced by Lebesgue measure in omega. -/
def UsesEnergyGapReferenceOn (resolution : BandResolution family) (window : Set Real) : Prop :=
  letI : MeasurableSpace Frequency := resolution.frequencyMeasurable
  Measurable resolution.energyGap ∧
    Measure.map resolution.energyGap
      (resolution.frequencyMeasure.restrict (resolution.frequencyBand window)) =
        volume.restrict window

def UsesAngularFrequencyReferenceOn (resolution : BandResolution family)
    (angularFrequency : Frequency → Real) (hbar : Real) (window : Set Real) : Prop :=
  letI : MeasurableSpace Frequency := resolution.frequencyMeasurable
  0 < hbar ∧ Measurable angularFrequency ∧
    resolution.energyGap = (fun frequency => hbar * angularFrequency frequency) ∧
    Measure.map angularFrequency
      (resolution.frequencyMeasure.restrict (resolution.frequencyBand window)) =
        volume.restrict ((fun omega : Real => hbar * omega) ⁻¹' window)

theorem resolved_spectral_measures_apply (resolution : BandResolution family)
    (window band : Set Real) (admissible : resolution.BandAdmissible window)
    (measurableBand : MeasurableSet band) :
    resolution.forwardSpectralMeasure window band = resolution.forwardBand (band ∩ window) ∧
      resolution.backwardSpectralMeasure window band = resolution.backwardBand (band ∩ window) := by
  letI : MeasurableSpace Frequency := resolution.frequencyMeasurable
  exact ⟨weighted_gap_measure_apply _ _ _ window band admissible.1 measurableBand admissible.2.2.1,
    weighted_gap_measure_apply _ _ _ window band admissible.1 measurableBand admissible.2.2.2⟩

theorem reconstructed_band_has_the_canonical_symmetrized_weight
    (resolution : BandResolution family) (window band : Set Real)
    (reconstruction : resolution.ReconstructsCanonicalOn window)
    (measurableBand : MeasurableSet band) (included : band ⊆ window) :
    resolution.symmetrizedBand band =
      (family.canonicalForwardBand band + family.canonicalBackwardBand band) / 2 := by
  have bands := reconstruction.2.2.2 band measurableBand included
  rw [symmetrizedBand, bands.2.2.2.1, bands.2.2.2.2]

theorem nonvacuous_band_has_nonzero_canonical_weight
    (resolution : BandResolution family) (window band : Set Real)
    (active : resolution.NonvacuousBandAt window band) :
    family.canonicalForwardBand band ≠ 0 := by
  have bands := active.1.2.2.2 band active.2.2.2.1 active.2.2.2.2.1
  rw [← bands.2.2.2.1]
  exact active.2.2.2.2.2

theorem band_fdt_keeps_the_energy_factor_inside_the_integral
    (resolution : BandResolution family) (band : Set Real)
    (admissible : resolution.BandAdmissible band)
    (thermal : family.ThermalOn (fun frequency => resolution.energyGap frequency ∈ band)
      resolution.energyGap)
    (nonzero : ∀ gap ∈ band, gap ≠ 0) :
    resolution.symmetrizedBand band = resolution.weightedRelaxationBand band := by
  letI : MeasurableSpace Frequency := resolution.frequencyMeasurable
  rcases admissible with ⟨measurableGap, measurableBand, forward, backward⟩
  have selected : ∀ᵐ frequency ∂resolution.frequencyMeasure.restrict
      (resolution.frequencyBand band), resolution.energyGap frequency ∈ band :=
    ae_restrict_mem (measurableGap measurableBand)
  unfold symmetrizedBand forwardBand backwardBand weightedRelaxationBand
  rw [← integral_add forward backward]
  trans ∫ frequency in resolution.frequencyBand band,
    ((family.sliceAt frequency).forwardSpectrum + (family.sliceAt frequency).backwardSpectrum) /
      (2 : Complex) ∂resolution.frequencyMeasure
  · exact (MeasureTheory.integral_div
      (μ := resolution.frequencyMeasure.restrict (resolution.frequencyBand band)) (2 : Complex)
      (fun frequency : Frequency =>
        (family.sliceAt frequency).forwardSpectrum + (family.sliceAt frequency).backwardSpectrum)).symm
  apply integral_congr_ae
  filter_upwards [selected] with frequency inBand
  exact (family.sliceAt frequency).canonical_symmetrized_fluctuation_dissipation
    (resolution.energyGap frequency) (thermal frequency inBand) (nonzero _ inBand)

theorem thermal_band_has_integrable_weighted_relaxation
    (resolution : BandResolution family) (band : Set Real)
    (admissible : resolution.BandAdmissible band)
    (thermal : family.ThermalOn (fun frequency => resolution.energyGap frequency ∈ band)
      resolution.energyGap)
    (nonzero : ∀ gap ∈ band, gap ≠ 0) :
    resolution.WeightedRelaxationIntegrableOn band := by
  letI : MeasurableSpace Frequency := resolution.frequencyMeasurable
  have symmetrized : IntegrableOn
      (fun frequency => (family.sliceAt frequency).symmetrizedSpectrum)
      (resolution.frequencyBand band) resolution.frequencyMeasure :=
    (admissible.2.2.1.add admissible.2.2.2).div_const (2 : Complex)
  apply symmetrized.congr
  filter_upwards [ae_restrict_mem (admissible.1 admissible.2.1)] with frequency selected
  exact (family.sliceAt frequency).canonical_symmetrized_fluctuation_dissipation
    (resolution.energyGap frequency) (thermal frequency selected) (nonzero _ selected)

theorem disjoint_forward_bands_add (resolution : BandResolution family)
    (first second : Set Real) (firstAdmissible : resolution.BandAdmissible first)
    (secondAdmissible : resolution.BandAdmissible second) (disjoint : Disjoint first second) :
    resolution.forwardBand (first ∪ second) =
      resolution.forwardBand first + resolution.forwardBand second := by
  letI : MeasurableSpace Frequency := resolution.frequencyMeasurable
  unfold forwardBand frequencyBand
  rw [Set.preimage_union]
  exact setIntegral_union (disjoint.preimage resolution.energyGap)
    (secondAdmissible.1 secondAdmissible.2.1) firstAdmissible.2.2.1 secondAdmissible.2.2.1

theorem canonical_band_noise_is_weighted_resolved_relaxation
    (resolution : BandResolution family) (window band : Set Real)
    (reconstruction : resolution.ReconstructsCanonicalOn window)
    (measurableBand : MeasurableSet band) (included : band ⊆ window)
    (thermal : family.ThermalOn (fun frequency => resolution.energyGap frequency ∈ band)
      resolution.energyGap)
    (nonzero : ∀ gap ∈ band, gap ≠ 0) :
    (family.canonicalForwardBand band + family.canonicalBackwardBand band) / 2 =
      resolution.weightedRelaxationBand band := by
  rw [← resolution.reconstructed_band_has_the_canonical_symmetrized_weight
    window band reconstruction measurableBand included]
  exact resolution.band_fdt_keeps_the_energy_factor_inside_the_integral band
    (reconstruction.2.2.2 band measurableBand included).1
    thermal nonzero

end BandResolution

namespace SpectralFamily

noncomputable def canonicalForwardSpectralMeasure {Frequency : Type*}
    (family : SpectralFamily Frequency) (window : Set Real) : VectorMeasure Real Complex :=
  weightedGapMeasure family.canonicalPairMeasure family.pairEnergyGap family.canonicalForwardIntegrand
    window

noncomputable def canonicalBackwardSpectralMeasure {Frequency : Type*}
    (family : SpectralFamily Frequency) (window : Set Real) : VectorMeasure Real Complex :=
  weightedGapMeasure family.canonicalPairMeasure family.pairEnergyGap family.canonicalBackwardIntegrand
    window

/-- An ordinary integrable density represents the correlation measure with
respect to energy-gap volume. It cannot represent a nonzero spectral atom. -/
def HasOrdinaryEnergyGapDensityOn {Frequency : Type*} (family : SpectralFamily Frequency)
    (window : Set Real) : Prop :=
  MeasurableSet window ∧ ∃ density : Real → Complex,
    IntegrableOn density window volume ∧
      family.canonicalForwardSpectralMeasure window = (volume.restrict window).withDensityᵥ density

theorem ordinary_energy_gap_density_has_no_atoms {Frequency : Type*}
    (family : SpectralFamily Frequency) (window : Set Real)
    (ordinary : family.HasOrdinaryEnergyGapDensityOn window) (gap : Real) :
    family.canonicalForwardSpectralMeasure window {gap} = 0 := by
  rcases ordinary.2 with ⟨density, integrable, representation⟩
  rw [representation, withDensityᵥ_apply integrable (measurableSet_singleton gap)]
  have null : (volume.restrict window) {gap} = 0 := by
    calc
      _ = (volume : Measure Real) ({gap} ∩ window) :=
        Measure.restrict_apply (measurableSet_singleton gap)
      _ = 0 := measure_mono_null Set.inter_subset_left (measure_singleton gap)
  rw [Measure.restrict_zero_set null, integral_zero_measure]

theorem canonical_spectral_measures_apply {Frequency : Type*} (family : SpectralFamily Frequency)
    (window band : Set Real) (measurableEnergy : Measurable family.ensemble.energy)
    (measurableBand : MeasurableSet band)
    (forward : IntegrableOn family.canonicalForwardIntegrand (family.pairEnergyGap ⁻¹' window)
      family.canonicalPairMeasure)
    (backward : IntegrableOn family.canonicalBackwardIntegrand (family.pairEnergyGap ⁻¹' window)
      family.canonicalPairMeasure) :
    family.canonicalForwardSpectralMeasure window band = family.canonicalForwardBand (band ∩ window) ∧
      family.canonicalBackwardSpectralMeasure window band = family.canonicalBackwardBand (band ∩ window) := by
  have measurableGap : Measurable family.pairEnergyGap :=
    (measurableEnergy.comp measurable_snd).sub (measurableEnergy.comp measurable_fst)
  exact ⟨weighted_gap_measure_apply _ _ _ window band measurableGap measurableBand forward,
    weighted_gap_measure_apply _ _ _ window band measurableGap measurableBand backward⟩

noncomputable def canonicalPairResolution {Frequency : Type*} (family : SpectralFamily Frequency) :
    BandResolution family.canonicalPairFamily where
  frequencyMeasurable := inferInstance
  frequencyMeasure := family.canonicalPairMeasure
  energyGap := family.pairEnergyGap

theorem canonical_pair_resolution_reconstructs {Frequency : Type*}
    (family : SpectralFamily Frequency) (window : Set Real)
    (measurableWindow : MeasurableSet window) (sigmaFinite : SigmaFinite family.ensemble.stateMeasure)
    (measurableEnergy : Measurable family.ensemble.energy)
    (forward : IntegrableOn family.canonicalForwardIntegrand (family.pairEnergyGap ⁻¹' window)
      family.canonicalPairMeasure)
    (backward : IntegrableOn family.canonicalBackwardIntegrand (family.pairEnergyGap ⁻¹' window)
      family.canonicalPairMeasure) :
    family.canonicalPairResolution.ReconstructsCanonicalOn window := by
  refine ⟨measurableWindow, sigmaFinite, measurableEnergy, ?_⟩
  intro band measurableBand included
  have measurableGap : Measurable family.pairEnergyGap :=
    (measurableEnergy.comp measurable_snd).sub (measurableEnergy.comp measurable_fst)
  have forwardBand := forward.mono_set (Set.preimage_mono included)
  have backwardBand := backward.mono_set (Set.preimage_mono included)
  have forwardFunction : (fun states => (family.canonicalPairFamily.sliceAt states).forwardSpectrum) =
      family.canonicalForwardIntegrand :=
    funext (fun states => (family.canonical_pair_coefficients_are_matrix_products states).1)
  have backwardFunction : (fun states => (family.canonicalPairFamily.sliceAt states).backwardSpectrum) =
      family.canonicalBackwardIntegrand :=
    funext (fun states => (family.canonical_pair_coefficients_are_matrix_products states).2)
  refine ⟨?_, forwardBand, backwardBand, ?_, ?_⟩
  · change Measurable family.pairEnergyGap ∧ MeasurableSet band ∧
      IntegrableOn (fun states => (family.canonicalPairFamily.sliceAt states).forwardSpectrum)
        (family.pairEnergyGap ⁻¹' band) family.canonicalPairMeasure ∧
      IntegrableOn (fun states => (family.canonicalPairFamily.sliceAt states).backwardSpectrum)
        (family.pairEnergyGap ⁻¹' band) family.canonicalPairMeasure
    rw [forwardFunction, backwardFunction]
    exact ⟨measurableGap, measurableBand, forwardBand, backwardBand⟩
  · change (∫ states in family.pairEnergyGap ⁻¹' band,
        (family.canonicalPairFamily.sliceAt states).forwardSpectrum ∂family.canonicalPairMeasure) =
      ∫ states in family.pairEnergyGap ⁻¹' band,
        family.canonicalForwardIntegrand states ∂family.canonicalPairMeasure
    rw [forwardFunction]
  · change (∫ states in family.pairEnergyGap ⁻¹' band,
        (family.canonicalPairFamily.sliceAt states).backwardSpectrum ∂family.canonicalPairMeasure) =
      ∫ states in family.pairEnergyGap ⁻¹' band,
        family.canonicalBackwardIntegrand states ∂family.canonicalPairMeasure
    rw [backwardFunction]

/-- The thermal factor varies with the state-pair energy difference. A single
factor evaluated at a nominal band frequency is not substituted for it. -/
noncomputable def canonicalWeightedRelaxationBand {Frequency : Type*}
    (family : SpectralFamily Frequency) (band : Set Real) : Complex :=
  ∫ states in family.pairEnergyGap ⁻¹' band,
    (oscillatorEnergy family.ensemble.inverseTemperature (family.pairEnergyGap states) : Complex) *
      ((family.canonicalForwardIntegrand states - family.canonicalBackwardIntegrand states) /
        (family.pairEnergyGap states : Complex)) ∂family.canonicalPairMeasure

theorem canonical_pair_band_has_the_exact_thermal_relation {Frequency : Type*}
    (family : SpectralFamily Frequency) (band : Set Real)
    (normalizable : family.ensemble.Normalizable)
    (temperature : 0 < family.ensemble.inverseTemperature)
    (measurableBand : MeasurableSet band) (sigmaFinite : SigmaFinite family.ensemble.stateMeasure)
    (measurableEnergy : Measurable family.ensemble.energy)
    (forward : IntegrableOn family.canonicalForwardIntegrand (family.pairEnergyGap ⁻¹' band)
      family.canonicalPairMeasure)
    (backward : IntegrableOn family.canonicalBackwardIntegrand (family.pairEnergyGap ⁻¹' band)
      family.canonicalPairMeasure)
    (nonzero : ∀ gap ∈ band, gap ≠ 0) :
    (family.canonicalForwardBand band + family.canonicalBackwardBand band) / 2 =
      family.canonicalWeightedRelaxationBand band := by
  have reconstruction := family.canonical_pair_resolution_reconstructs band measurableBand
    sigmaFinite measurableEnergy forward backward
  have relation := family.canonicalPairResolution.canonical_band_noise_is_weighted_resolved_relaxation
    band band reconstruction measurableBand (Set.Subset.refl band)
    (fun states _ => family.canonical_pair_is_thermal normalizable temperature states) nonzero
  calc
    _ = family.canonicalPairResolution.weightedRelaxationBand band := relation
    _ = _ := by
      change (∫ states in family.pairEnergyGap ⁻¹' band,
        (oscillatorEnergy family.ensemble.inverseTemperature (family.pairEnergyGap states) : Complex) *
          (family.canonicalPairFamily.sliceAt states).relaxationSpectrum (family.pairEnergyGap states)
            ∂family.canonicalPairMeasure) = _
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro states
      dsimp only
      unfold TransitionSlice.relaxationSpectrum TransitionSlice.commutatorSpectrum
      rw [
        (family.canonical_pair_coefficients_are_matrix_products states).1,
        (family.canonical_pair_coefficients_are_matrix_products states).2]

end SpectralFamily

namespace BandResolution

/-- Reconstruction identifies countably additive complex spectral measures,
not just a list of assigned coefficients. Both measures are restricted to the
declared window; no assertion about the omitted spectrum is inferred. -/
theorem reconstruction_identifies_full_spectral_measures
    {Frequency : Type*} {family : SpectralFamily Frequency}
    (resolution : BandResolution family) (window : Set Real)
    (reconstruction : resolution.ReconstructsCanonicalOn window) :
    resolution.forwardSpectralMeasure window = family.canonicalForwardSpectralMeasure window ∧
      resolution.backwardSpectralMeasure window = family.canonicalBackwardSpectralMeasure window := by
  have entireWindow := reconstruction.2.2.2 window reconstruction.1 (Set.Subset.refl window)
  constructor <;> ext1 band measurableBand
  · rw [(resolution.resolved_spectral_measures_apply window band entireWindow.1 measurableBand).1,
      (family.canonical_spectral_measures_apply window band reconstruction.2.2.1 measurableBand
        entireWindow.2.1 entireWindow.2.2.1).1]
    exact (reconstruction.2.2.2 (band ∩ window) (measurableBand.inter reconstruction.1)
      Set.inter_subset_right).2.2.2.1
  · rw [(resolution.resolved_spectral_measures_apply window band entireWindow.1 measurableBand).2,
      (family.canonical_spectral_measures_apply window band reconstruction.2.2.1 measurableBand
        entireWindow.2.1 entireWindow.2.2.1).2]
    exact (reconstruction.2.2.2 (band ∩ window) (measurableBand.inter reconstruction.1)
      Set.inter_subset_right).2.2.2.2

end BandResolution

namespace Countermodels

open TransitionSlice

/-- A real two-level Gibbs ensemble. The finite realization tests spectral
logic only; it is not a dense-spectrum golden-rule or continuum model. -/
noncomputable abbrev twoLevelEnsemble : CanonicalEnsemble where
  State := Fin 2
  stateMeasurable := ⊤
  stateMeasure := Measure.count
  energy := fun state => if state = 0 then 0 else Real.log 2
  inverseTemperature := 1

def pauliX (initial final : Fin 2) : Complex :=
  if initial = final then 0 else 1

def pauliY (initial final : Fin 2) : Complex :=
  if initial = final then 0 else if initial = 0 then -Complex.I else Complex.I

noncomputable abbrev twoLevelSelfSlice : TransitionSlice where
  ensemble := twoLevelEnsemble
  Transition := Fin 1
  transitionMeasurable := ⊤
  transitionMeasure := Measure.count
  initial := fun _ => 0
  final := fun _ => 1
  firstOperator := pauliX
  secondOperator := pauliX

noncomputable def twoLevelCrossSlice : TransitionSlice :=
  { twoLevelSelfSlice with secondOperator := pauliY }

theorem two_level_boltzmann_weights :
    twoLevelEnsemble.boltzmannWeight 0 = 1 ∧
      twoLevelEnsemble.boltzmannWeight 1 = 1 / 2 := by
  have exponential : Real.exp (-Real.log (2 : Real)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  norm_num [CanonicalEnsemble.boltzmannWeight, twoLevelEnsemble, exponential]

theorem two_level_partition_and_densities :
    twoLevelEnsemble.partition = 3 / 2 ∧
      twoLevelEnsemble.density 0 = 2 / 3 ∧
        twoLevelEnsemble.density 1 = 1 / 3 := by
  have partitionValue : twoLevelEnsemble.partition = 3 / 2 := by
    change (∫ state : Fin 2, twoLevelEnsemble.boltzmannWeight state ∂Measure.count) = _
    rw [integral_count, Fin.sum_univ_two,
      two_level_boltzmann_weights.1, two_level_boltzmann_weights.2]
    norm_num
  refine ⟨partitionValue, ?_, ?_⟩ <;>
    norm_num [CanonicalEnsemble.density, partitionValue,
      two_level_boltzmann_weights.1, two_level_boltzmann_weights.2]

theorem two_level_ensemble_is_normalizable : twoLevelEnsemble.Normalizable := by
  constructor
  · change Integrable (fun state : Fin 2 => twoLevelEnsemble.boltzmannWeight state)
      Measure.count
    exact integrable_count_iff.mpr (hasSum_fintype _).summable
  · rw [two_level_partition_and_densities.1]
    norm_num

theorem two_level_transition_is_thermal : twoLevelSelfSlice.ThermalAt (Real.log 2) := by
  refine ⟨two_level_ensemble_is_normalizable, by norm_num [twoLevelSelfSlice,
    twoLevelEnsemble], ?_, ?_⟩
  · apply Filter.Eventually.of_forall
    intro transition
    norm_num [gapAt, twoLevelSelfSlice, twoLevelEnsemble]
  · change Integrable (fun transition : Fin 1 => twoLevelSelfSlice.forwardIntegrand transition)
      Measure.count
    exact integrable_count_iff.mpr (hasSum_fintype _).summable

theorem two_level_ordered_and_symmetrized_spectra :
    twoLevelSelfSlice.forwardSpectrum = (2 / 3 : Complex) ∧
      twoLevelSelfSlice.backwardSpectrum = (1 / 3 : Complex) ∧
        twoLevelSelfSlice.symmetrizedSpectrum = (1 / 2 : Complex) := by
  have forward : twoLevelSelfSlice.forwardSpectrum = (2 / 3 : Complex) := by
    change (∫ transition : Fin 1,
      (twoLevelEnsemble.density 0 : Complex) *
        (pauliX 0 1 * pauliX 1 0) ∂Measure.count) = _
    rw [MeasureTheory.integral_count]
    norm_num [pauliX, two_level_partition_and_densities.2.1, Complex.ext_iff]
  have backward : twoLevelSelfSlice.backwardSpectrum = (1 / 3 : Complex) := by
    change (∫ transition : Fin 1,
      (twoLevelEnsemble.density 1 : Complex) *
        (pauliX 0 1 * pauliX 1 0) ∂Measure.count) = _
    rw [MeasureTheory.integral_count]
    norm_num [pauliX, two_level_partition_and_densities.2.2, Complex.ext_iff]
  refine ⟨forward, backward, ?_⟩
  apply Complex.ext <;> norm_num [symmetrizedSpectrum, forward, backward]
  all_goals rfl

theorem two_level_self_pair_is_hermitian : twoLevelSelfSlice.IsSelfAdjointPair := by
  refine ⟨rfl, ?_⟩
  intro initial final
  change pauliX final initial = star (pauliX initial final)
  fin_cases initial <;> fin_cases final <;> norm_num [pauliX]

theorem actual_two_level_self_noise_is_nonvacuous :
    twoLevelSelfSlice.NonvacuousSelfAt (Real.log 2) := by
  refine ⟨two_level_transition_is_thermal, Real.log_pos (by norm_num),
    two_level_self_pair_is_hermitian, ?_⟩
  have realSpectrum := congrArg Complex.re
    (twoLevelSelfSlice.self_spectrum_is_real two_level_self_pair_is_hermitian)
  rw [two_level_ordered_and_symmetrized_spectra.1] at realSpectrum
  norm_num at realSpectrum
  linarith

theorem actual_two_level_spectra_obey_quantum_fdt :
    twoLevelSelfSlice.symmetrizedSpectrum =
      (oscillatorEnergy 1 (Real.log 2) : Complex) *
        twoLevelSelfSlice.relaxationSpectrum (Real.log 2) :=
  twoLevelSelfSlice.canonical_symmetrized_fluctuation_dissipation
    (Real.log 2) two_level_transition_is_thermal (ne_of_gt (Real.log_pos (by norm_num)))

/-- An ordered spectrum cannot silently replace the symmetrized one even for
a Hermitian observable in a normalized positive-temperature ensemble. -/
theorem ordered_and_symmetrized_noise_are_distinct :
    twoLevelSelfSlice.NonvacuousSelfAt (Real.log 2) ∧
      twoLevelSelfSlice.forwardSpectrum ≠ twoLevelSelfSlice.symmetrizedSpectrum := by
  refine ⟨actual_two_level_self_noise_is_nonvacuous, ?_⟩
  rw [two_level_ordered_and_symmetrized_spectra.1,
    two_level_ordered_and_symmetrized_spectra.2.2]
  norm_num

theorem full_transition_sum_is_not_the_symmetrized_half_sum :
    twoLevelSelfSlice.NonvacuousSelfAt (Real.log 2) ∧
      twoLevelSelfSlice.forwardSpectrum + twoLevelSelfSlice.backwardSpectrum ≠
        twoLevelSelfSlice.symmetrizedSpectrum := by
  refine ⟨actual_two_level_self_noise_is_nonvacuous, ?_⟩
  rw [two_level_ordered_and_symmetrized_spectra.1,
    two_level_ordered_and_symmetrized_spectra.2.1,
    two_level_ordered_and_symmetrized_spectra.2.2]
  norm_num [Complex.ext_iff]

theorem two_level_cross_transition_is_thermal : twoLevelCrossSlice.ThermalAt (Real.log 2) := by
  refine ⟨two_level_ensemble_is_normalizable, by norm_num [twoLevelCrossSlice], ?_, ?_⟩
  · exact two_level_transition_is_thermal.2.2.1
  · change Integrable (fun transition : Fin 1 => twoLevelCrossSlice.forwardIntegrand transition)
      Measure.count
    exact integrable_count_iff.mpr (hasSum_fintype _).summable

theorem two_level_cross_spectrum_is_pure_imaginary :
    twoLevelCrossSlice.forwardSpectrum = (2 / 3 : Complex) * Complex.I ∧
      twoLevelCrossSlice.backwardSpectrum = (1 / 3 : Complex) * Complex.I ∧
        twoLevelCrossSlice.symmetrizedSpectrum = (1 / 2 : Complex) * Complex.I := by
  have forward : twoLevelCrossSlice.forwardSpectrum = (2 / 3 : Complex) * Complex.I := by
    change (∫ transition : Fin 1,
      (twoLevelEnsemble.density 0 : Complex) *
        (pauliX 0 1 * pauliY 1 0) ∂Measure.count) = _
    rw [MeasureTheory.integral_count]
    norm_num [pauliX, pauliY, two_level_partition_and_densities.2.1, Complex.ext_iff]
  have backward : twoLevelCrossSlice.backwardSpectrum = (1 / 3 : Complex) * Complex.I := by
    change (∫ transition : Fin 1,
      (twoLevelEnsemble.density 1 : Complex) *
        (pauliX 0 1 * pauliY 1 0) ∂Measure.count) = _
    rw [MeasureTheory.integral_count]
    norm_num [pauliX, pauliY, two_level_partition_and_densities.2.2, Complex.ext_iff]
  refine ⟨forward, backward, ?_⟩
  apply Complex.ext <;> norm_num [symmetrizedSpectrum, forward, backward]
  rfl

theorem hermitian_cross_correlations_need_not_have_real_spectra :
    twoLevelCrossSlice.ThermalAt (Real.log 2) ∧
      (∀ initial final : Fin 2, pauliX final initial = star (pauliX initial final)) ∧
      (∀ initial final : Fin 2, pauliY final initial = star (pauliY initial final)) ∧
      twoLevelCrossSlice.symmetrizedSpectrum.im ≠ 0 := by
  refine ⟨two_level_cross_transition_is_thermal,
    two_level_self_pair_is_hermitian.2, ?_, ?_⟩
  · intro initial final
    fin_cases initial <;> fin_cases final <;> norm_num [pauliY]
  · rw [two_level_cross_spectrum_is_pure_imaginary.2.2]
    norm_num

theorem complex_cross_spectrum_still_obeys_quantum_fdt :
    twoLevelCrossSlice.symmetrizedSpectrum =
      (oscillatorEnergy 1 (Real.log 2) : Complex) *
        twoLevelCrossSlice.relaxationSpectrum (Real.log 2) :=
  twoLevelCrossSlice.canonical_symmetrized_fluctuation_dissipation
    (Real.log 2) two_level_cross_transition_is_thermal (ne_of_gt (Real.log_pos (by norm_num)))

noncomputable abbrev degenerateEnsemble : CanonicalEnsemble :=
  { twoLevelEnsemble with energy := fun _ => 0 }

def pauliZ (initial final : Fin 2) : Complex :=
  if initial = final then (if initial = 0 then 1 else -1) else 0

noncomputable abbrev invariantSlice : TransitionSlice where
  ensemble := degenerateEnsemble
  Transition := Fin 2
  transitionMeasurable := ⊤
  transitionMeasure := Measure.count
  initial := id
  final := id
  firstOperator := pauliZ
  secondOperator := pauliZ

theorem degenerate_ensemble_is_normalized :
    degenerateEnsemble.Normalizable ∧
      ∀ state : Fin 2, degenerateEnsemble.density state = 1 / 2 := by
  have partitionValue : degenerateEnsemble.partition = 2 := by
    change (∫ state : Fin 2, degenerateEnsemble.boltzmannWeight state ∂Measure.count) = _
    rw [MeasureTheory.integral_count, Fin.sum_univ_two]
    norm_num [CanonicalEnsemble.boltzmannWeight]
    change Real.exp (0 : Real) + Real.exp (0 : Real) = (2 : Real)
    rw [Real.exp_zero]
    norm_num
  refine ⟨⟨?_, by rw [partitionValue]; norm_num⟩, ?_⟩
  · change Integrable (fun state : Fin 2 => degenerateEnsemble.boltzmannWeight state)
      Measure.count
    exact integrable_count_iff.mpr (hasSum_fintype _).summable
  · intro state
    norm_num [CanonicalEnsemble.density, partitionValue, CanonicalEnsemble.boltzmannWeight]
    rfl

theorem invariant_slice_is_thermal_but_has_zero_gap : invariantSlice.ThermalAt 0 := by
  refine ⟨degenerate_ensemble_is_normalized.1, by norm_num, ?_, ?_⟩
  · apply Filter.Eventually.of_forall
    intro transition
    simp [gapAt]
  · change Integrable (fun transition : Fin 2 => invariantSlice.forwardIntegrand transition)
      Measure.count
    exact integrable_count_iff.mpr (hasSum_fintype _).summable

theorem centered_invariant_operator_has_nonzero_static_fluctuation :
    degenerateEnsemble.operatorMean pauliZ = 0 ∧
      invariantSlice.forwardSpectrum = 1 ∧
      invariantSlice.backwardSpectrum = 1 ∧
      invariantSlice.symmetrizedSpectrum = 1 ∧
      invariantSlice.relaxationSpectrum 0 = 0 := by
  have mean : degenerateEnsemble.operatorMean pauliZ = 0 := by
    change (∫ state : Fin 2,
      (degenerateEnsemble.density state : Complex) * pauliZ state state ∂Measure.count) = _
    rw [MeasureTheory.integral_count, Fin.sum_univ_two]
    norm_num [degenerate_ensemble_is_normalized.2, pauliZ, Complex.ext_iff]
  have forward : invariantSlice.forwardSpectrum = 1 := by
    change (∫ state : Fin 2,
      (degenerateEnsemble.density state : Complex) *
        (pauliZ state state * pauliZ state state) ∂Measure.count) = _
    rw [MeasureTheory.integral_count, Fin.sum_univ_two]
    norm_num [degenerate_ensemble_is_normalized.2, pauliZ, Complex.ext_iff]
    change (1 / 2 : Real) + 1 / 2 * 1 = 1 ∧ (0 : Real) = 0
    norm_num
  have backward : invariantSlice.backwardSpectrum = 1 := forward
  refine ⟨mean, forward, backward, ?_, ?_⟩
  · apply Complex.ext <;> norm_num [symmetrizedSpectrum, forward, backward]
  · simp [relaxationSpectrum]

theorem scalar_static_continuation_does_not_supply_invariant_sector_fdt :
    invariantSlice.ThermalAt 0 ∧
      degenerateEnsemble.operatorMean pauliZ = 0 ∧
      oscillatorEnergy 1 0 = 1 ∧
      invariantSlice.symmetrizedSpectrum ≠
        (oscillatorEnergy 1 0 : Complex) * invariantSlice.relaxationSpectrum 0 := by
  have values := centered_invariant_operator_has_nonzero_static_fluctuation
  refine ⟨invariant_slice_is_thermal_but_has_zero_gap, values.1,
    by norm_num [oscillatorEnergy]; rfl, ?_⟩
  rw [values.2.2.2.1, values.2.2.2.2]
  norm_num

noncomputable abbrev staticInvariantFamily : SpectralFamily Unit where
  ensemble := degenerateEnsemble
  firstOperator := pauliZ
  secondOperator := pauliZ
  Transition := fun _ => Fin 2
  transitionMeasurable := fun _ => ⊤
  transitionMeasure := fun _ => Measure.count
  initial := fun _ => id
  final := fun _ => id

theorem static_invariant_state_pair_integrals_are_computed :
    staticInvariantFamily.canonicalForwardBand Set.univ = 1 ∧
      staticInvariantFamily.invariantCorrelationWeight = 1 ∧
      staticInvariantFamily.canonicalResponseBand Set.univ = 1 := by
  have forward : staticInvariantFamily.canonicalForwardBand Set.univ = 1 := by
    change (∫ states in (Set.univ : Set (Fin 2 × Fin 2)),
      (degenerateEnsemble.density states.1 : Complex) *
        (pauliZ states.1 states.2 * pauliZ states.2 states.1)
          ∂(Measure.count.prod Measure.count)) = 1
    rw [Measure.restrict_univ, integral_prod _ Integrable.of_finite]
    simp only [integral_count, Fin.sum_univ_two]
    norm_num [pauliZ, degenerate_ensemble_is_normalized.2, Complex.ext_iff]
    change (1 / 2 : Real) + 1 / 2 * 1 = 1 ∧ (0 : Real) = 0
    norm_num
  have invariant : staticInvariantFamily.invariantPairIntegrand =
      staticInvariantFamily.canonicalForwardIntegrand := by
    funext states
    simp [SpectralFamily.invariantPairIntegrand, SpectralFamily.canonicalForwardIntegrand,
      invariantPart]
  have response : staticInvariantFamily.canonicalResponsePairIntegrand =
      staticInvariantFamily.canonicalForwardIntegrand := by
    funext states
    simp [SpectralFamily.canonicalResponsePairIntegrand, SpectralFamily.pairEnergyGap,
      canonical_thermal_kernel_at_zero]
  refine ⟨forward, ?_, ?_⟩
  · unfold SpectralFamily.invariantCorrelationWeight
    rw [invariant]
    simpa only [SpectralFamily.canonicalForwardBand, Set.preimage_univ, Measure.restrict_univ]
      using forward
  · unfold SpectralFamily.canonicalResponseBand
    rw [response]
    exact forward

theorem invariant_response_is_nonzero_despite_zero_commutator :
    invariantSlice.NonvacuousCanonicalResponseAt 0 ∧
      invariantSlice.canonicalResponseSpectrum = 1 ∧
      invariantSlice.commutatorSpectrum = 0 := by
  have values := invariantSlice.canonical_response_at_zero_retains_invariant_weight
    invariant_slice_is_thermal_but_has_zero_gap.2.2.1
  refine ⟨invariantSlice.actual_ordered_weight_gives_nonvacuous_canonical_response 0
      invariant_slice_is_thermal_but_has_zero_gap ?_, ?_, values.2.2⟩
  · rw [centered_invariant_operator_has_nonzero_static_fluctuation.2.1]
    norm_num
  · rw [values.1, centered_invariant_operator_has_nonzero_static_fluctuation.2.1]
    norm_num

theorem static_canonical_spectrum_has_an_atom_not_an_ordinary_density :
    staticInvariantFamily.canonicalForwardSpectralMeasure Set.univ {0} = 1 ∧
      ¬staticInvariantFamily.HasOrdinaryEnergyGapDensityOn Set.univ := by
  letI : IsFiniteMeasure staticInvariantFamily.canonicalPairMeasure := by
    change IsFiniteMeasure ((Measure.count.prod Measure.count) : Measure (Fin 2 × Fin 2))
    infer_instance
  have measurableEnergy : Measurable staticInvariantFamily.ensemble.energy := measurable_of_finite _
  have bands := staticInvariantFamily.canonical_spectral_measures_apply Set.univ {0}
    measurableEnergy (measurableSet_singleton 0) Integrable.of_finite Integrable.of_finite
  have atom : staticInvariantFamily.canonicalForwardSpectralMeasure Set.univ {0} = 1 := by
    rw [bands.1, Set.inter_univ,
      ← staticInvariantFamily.invariant_correlation_is_zero_gap_band measurableEnergy,
      static_invariant_state_pair_integrals_are_computed.2.1]
  refine ⟨atom, ?_⟩
  intro ordinary
  have zero := staticInvariantFamily.ordinary_energy_gap_density_has_no_atoms Set.univ ordinary 0
  rw [atom] at zero
  exact one_ne_zero zero

theorem invariant_subtraction_removes_degenerate_off_diagonal_elements :
    invariantPart degenerateEnsemble pauliX 0 1 = 1 ∧
      dynamicPart degenerateEnsemble pauliX 0 1 = 0 ∧
      pauliX 0 1 ≠ 0 := by
  norm_num [invariantPart, dynamicPart, pauliX]

theorem invariant_subtraction_is_stronger_than_mean_centering :
    degenerateEnsemble.operatorMean pauliZ = 0 ∧
      invariantPart degenerateEnsemble pauliZ 0 0 = 1 ∧
      (∀ initial final : Fin 2,
        dynamicPart degenerateEnsemble pauliZ initial final = 0) := by
  refine ⟨centered_invariant_operator_has_nonzero_static_fluctuation.1, ?_, ?_⟩
  · norm_num [invariantPart, pauliZ]
  · intro initial final
    exact dynamic_part_vanishes_on_equal_energy _ _ _ _ rfl

noncomputable abbrev twoFrequencyFamily : SpectralFamily Bool where
  ensemble := twoLevelEnsemble
  firstOperator := pauliX
  secondOperator := pauliX
  Transition := fun _ => Fin 1
  transitionMeasurable := fun _ => ⊤
  transitionMeasure := fun _ => Measure.count
  initial := fun reversed _ => if reversed then 1 else 0
  final := fun reversed _ => if reversed then 0 else 1

noncomputable def twoFrequencyGap (reversed : Bool) : Real :=
  if reversed then -Real.log 2 else Real.log 2

theorem fixed_two_frequency_family_is_nonvacuous :
    twoFrequencyFamily.NonvacuousOn (fun _ => True) twoFrequencyGap := by
  constructor
  · intro reversed _
    cases reversed
    · exact two_level_transition_is_thermal
    · exact twoLevelSelfSlice.reversed_pair_is_thermal _ two_level_transition_is_thermal
  · exact ⟨false, trivial, twoLevelSelfSlice.positive_self_noise_is_nonvacuous _
      actual_two_level_self_noise_is_nonvacuous⟩

theorem a_fixed_observable_has_matched_opposite_lines :
    (twoFrequencyFamily.sliceAt true).forwardSpectrum =
        (twoFrequencyFamily.sliceAt false).backwardSpectrum ∧
      (twoFrequencyFamily.sliceAt true).backwardSpectrum =
        (twoFrequencyFamily.sliceAt false).forwardSpectrum :=
  twoLevelSelfSlice.reversed_pair_swaps_ordered_spectra

theorem two_level_canonical_pair_resolution_reconstructs :
    twoFrequencyFamily.canonicalPairResolution.ReconstructsCanonicalOn Set.univ := by
  apply twoFrequencyFamily.canonical_pair_resolution_reconstructs Set.univ
    MeasurableSet.univ (by infer_instance) (measurable_of_finite _)
  · change Integrable _ ((Measure.count.prod Measure.count).restrict
      (Set.univ : Set (Fin 2 × Fin 2)))
    rw [Measure.restrict_univ]
    exact Integrable.of_finite
  · change Integrable _ ((Measure.count.prod Measure.count).restrict
      (Set.univ : Set (Fin 2 × Fin 2)))
    rw [Measure.restrict_univ]
    exact Integrable.of_finite

theorem two_level_canonical_total_spectral_weights :
    twoFrequencyFamily.canonicalForwardBand Set.univ = 1 ∧
      twoFrequencyFamily.canonicalBackwardBand Set.univ = 1 := by
  constructor
  · change (∫ states in (Set.univ : Set (Fin 2 × Fin 2)),
      (twoLevelEnsemble.density states.1 : Complex) *
        (pauliX states.1 states.2 * pauliX states.2 states.1)
          ∂(Measure.count.prod Measure.count)) = 1
    rw [Measure.restrict_univ, integral_prod _ Integrable.of_finite]
    simp only [integral_count, Fin.sum_univ_two]
    norm_num [pauliX, two_level_partition_and_densities.2.1,
      two_level_partition_and_densities.2.2, Complex.ext_iff]
    exact ⟨rfl, rfl⟩
  · change (∫ states in (Set.univ : Set (Fin 2 × Fin 2)),
      (twoLevelEnsemble.density states.2 : Complex) *
        (pauliX states.1 states.2 * pauliX states.2 states.1)
          ∂(Measure.count.prod Measure.count)) = 1
    rw [Measure.restrict_univ, integral_prod _ Integrable.of_finite]
    simp only [integral_count, Fin.sum_univ_two]
    norm_num [pauliX, two_level_partition_and_densities.2.1,
      two_level_partition_and_densities.2.2, Complex.ext_iff]
    exact ⟨rfl, rfl⟩

theorem two_level_positive_line_has_actual_atomic_weight :
    twoFrequencyFamily.canonicalForwardBand {Real.log 2} = (2 / 3 : Complex) := by
  classical
  have positive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have opposite : -Real.log (2 : Real) ≠ Real.log 2 := by linarith
  change (∫ states in twoFrequencyFamily.pairEnergyGap ⁻¹' {Real.log 2},
    twoFrequencyFamily.canonicalForwardIntegrand states ∂(Measure.count.prod Measure.count)) = _
  rw [← integral_indicator
    ((measurable_of_finite twoFrequencyFamily.pairEnergyGap) (measurableSet_singleton _)),
    integral_prod _ Integrable.of_finite]
  simp only [integral_count, Fin.sum_univ_two]
  norm_num [Set.indicator_apply, SpectralFamily.pairEnergyGap, twoFrequencyFamily,
    SpectralFamily.canonicalForwardIntegrand, pauliX, positive.ne', positive.ne, opposite,
    two_level_partition_and_densities.2.1, two_level_partition_and_densities.2.2, Complex.ext_iff]

theorem active_positive_line_is_not_an_ordinary_energy_density :
    twoLevelSelfSlice.NonvacuousSelfAt (Real.log 2) ∧
      ¬twoFrequencyFamily.HasOrdinaryEnergyGapDensityOn (Set.Ioi 0) := by
  refine ⟨actual_two_level_self_noise_is_nonvacuous, ?_⟩
  letI : IsFiniteMeasure twoFrequencyFamily.canonicalPairMeasure := by
    change IsFiniteMeasure ((Measure.count.prod Measure.count) : Measure (Fin 2 × Fin 2))
    infer_instance
  have measurableEnergy : Measurable twoFrequencyFamily.ensemble.energy := measurable_of_finite _
  have bands := twoFrequencyFamily.canonical_spectral_measures_apply (Set.Ioi 0) {Real.log 2}
    measurableEnergy (measurableSet_singleton _) Integrable.of_finite Integrable.of_finite
  have atom : twoFrequencyFamily.canonicalForwardSpectralMeasure (Set.Ioi 0) {Real.log 2} =
      (2 / 3 : Complex) := by
    have selected : Real.log (2 : Real) ∈ Set.Ioi (0 : Real) := Real.log_pos (by norm_num)
    have intersection : ({Real.log (2 : Real)} : Set Real) ∩ Set.Ioi 0 = {Real.log 2} :=
      Set.singleton_inter_of_mem selected
    rw [bands.1, intersection,
      two_level_positive_line_has_actual_atomic_weight]
  intro ordinary
  have zero := twoFrequencyFamily.ordinary_energy_gap_density_has_no_atoms (Set.Ioi 0) ordinary (Real.log 2)
  rw [atom] at zero
  norm_num at zero

theorem off_diagonal_canonical_static_response_is_not_a_zero_gap_atom :
    twoFrequencyFamily.invariantCorrelationWeight = 0 ∧
      twoFrequencyFamily.canonicalForwardBand {0} = 0 ∧
      twoFrequencyFamily.canonicalResponseBand Set.univ =
        ((2 / (3 * Real.log 2) : Real) : Complex) := by
  have positive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have projected : invariantPart twoLevelEnsemble pauliX = 0 := by
    funext initial final
    fin_cases initial <;> fin_cases final <;>
      norm_num [invariantPart, pauliX, positive.ne', positive.ne]
  have invariant : twoFrequencyFamily.invariantCorrelationWeight = 0 := by
    unfold SpectralFamily.invariantCorrelationWeight SpectralFamily.invariantPairIntegrand
    change (∫ states : Fin 2 × Fin 2, (twoLevelEnsemble.density states.1 : Complex) *
      (invariantPart twoLevelEnsemble pauliX states.1 states.2 *
        invariantPart twoLevelEnsemble pauliX states.2 states.1)
          ∂twoFrequencyFamily.canonicalPairMeasure) = 0
    rw [projected]
    simp
  have suppressed : Real.exp (-Real.log (2 : Real)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have upwardKernel : canonicalThermalKernel 1 (Real.log 2) = 1 / (2 * Real.log 2) := by
    rw [canonical_thermal_kernel_at_nonzero_gap _ _ positive.ne']
    norm_num [suppressed]
    ring
  have downwardKernel : canonicalThermalKernel 1 (-Real.log 2) = 1 / Real.log 2 := by
    rw [canonical_thermal_kernel_at_nonzero_gap _ _ (neg_ne_zero.mpr positive.ne')]
    norm_num [Real.exp_log (show (0 : Real) < 2 by norm_num)]
  refine ⟨invariant, ?_, ?_⟩
  · rw [← twoFrequencyFamily.invariant_correlation_is_zero_gap_band (measurable_of_finite _), invariant]
  · change (∫ states in (Set.univ : Set (Fin 2 × Fin 2)),
      twoFrequencyFamily.canonicalResponsePairIntegrand states ∂(Measure.count.prod Measure.count)) = _
    rw [Measure.restrict_univ, integral_prod _ Integrable.of_finite]
    simp only [integral_count, Fin.sum_univ_two]
    norm_num [SpectralFamily.canonicalResponsePairIntegrand, SpectralFamily.pairEnergyGap,
      SpectralFamily.canonicalForwardIntegrand, pauliX, canonical_thermal_kernel_at_zero,
      upwardKernel, downwardKernel,
      two_level_partition_and_densities.2.1, two_level_partition_and_densities.2.2,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp
    ring

noncomputable abbrev doubledPairResolution : BandResolution twoFrequencyFamily.canonicalPairFamily :=
  { twoFrequencyFamily.canonicalPairResolution with
    frequencyMeasure := (2 : ENNReal) • twoFrequencyFamily.canonicalPairMeasure }

theorem doubled_pair_resolution_has_twice_the_canonical_weight :
    doubledPairResolution.forwardBand Set.univ = 2 := by
  change (∫ states in (Set.univ : Set (Fin 2 × Fin 2)),
    (twoFrequencyFamily.canonicalPairFamily.sliceAt states).forwardSpectrum
      ∂((2 : ENNReal) • twoFrequencyFamily.canonicalPairMeasure)) = 2
  rw [Measure.restrict_univ, integral_smul_measure]
  have coefficients : (fun states =>
      (twoFrequencyFamily.canonicalPairFamily.sliceAt states).forwardSpectrum) =
      twoFrequencyFamily.canonicalForwardIntegrand :=
    funext (fun states => (twoFrequencyFamily.canonical_pair_coefficients_are_matrix_products states).1)
  rw [coefficients]
  have total : (∫ states, twoFrequencyFamily.canonicalForwardIntegrand states
      ∂twoFrequencyFamily.canonicalPairMeasure) = 1 := by
    simpa only [SpectralFamily.canonicalForwardBand, Set.preimage_univ, Measure.restrict_univ]
      using two_level_canonical_total_spectral_weights.1
  rw [total]
  norm_num
  change (2 : Real) • (1 : Complex) = (2 : Complex)
  norm_num [Complex.ext_iff]

/-- Fixed Hamiltonian, canonical state, operators, and every local FDT are
unchanged. Doubling only the frequency measure still corrupts the spectrum. -/
theorem fixed_system_local_fdt_does_not_fix_spectral_multiplicity :
    twoFrequencyFamily.canonicalPairResolution.NonvacuousBandAt Set.univ Set.univ ∧
      doubledPairResolution.forwardBand Set.univ = 2 ∧
      (∀ states : Fin 2 × Fin 2, twoFrequencyFamily.pairEnergyGap states ≠ 0 →
        (twoFrequencyFamily.canonicalPairFamily.sliceAt states).symmetrizedSpectrum =
          (oscillatorEnergy 1 (twoFrequencyFamily.pairEnergyGap states) : Complex) *
            (twoFrequencyFamily.canonicalPairFamily.sliceAt states).relaxationSpectrum
              (twoFrequencyFamily.pairEnergyGap states)) ∧
      ¬doubledPairResolution.ReconstructsCanonicalOn Set.univ := by
  have resolved := two_level_canonical_pair_resolution_reconstructs.2.2.2
    Set.univ MeasurableSet.univ (Set.Subset.refl _)
  refine ⟨⟨two_level_canonical_pair_resolution_reconstructs, two_level_ensemble_is_normalizable,
    by change (0 : Real) < 1; norm_num, MeasurableSet.univ, Set.Subset.refl _, ?_⟩,
    doubled_pair_resolution_has_twice_the_canonical_weight, ?_, ?_⟩
  · rw [resolved.2.2.2.1]
    change twoFrequencyFamily.canonicalForwardBand Set.univ ≠ 0
    rw [two_level_canonical_total_spectral_weights.1]
    norm_num
  · intro states nonzero
    exact (twoFrequencyFamily.canonicalPairFamily.sliceAt states)
      |>.canonical_symmetrized_fluctuation_dissipation _
        (twoFrequencyFamily.canonical_pair_is_thermal two_level_ensemble_is_normalizable
          (by change (0 : Real) < 1; norm_num) states) nonzero
  · intro reconstruction
    have wrong := (reconstruction.2.2.2 Set.univ MeasurableSet.univ
      (Set.Subset.refl _)).2.2.2.1
    change doubledPairResolution.forwardBand Set.univ =
      twoFrequencyFamily.canonicalForwardBand Set.univ at wrong
    rw [doubled_pair_resolution_has_twice_the_canonical_weight,
      two_level_canonical_total_spectral_weights.1] at wrong
    norm_num at wrong

noncomputable abbrev changedObservableReverseSlice : TransitionSlice :=
  { twoLevelSelfSlice.reversedPair with
    firstOperator := fun initial final => 2 * pauliX initial final
    secondOperator := fun initial final => 2 * pauliX initial final }

theorem changed_reverse_observable_still_has_a_thermal_slice :
    changedObservableReverseSlice.ThermalAt (-Real.log 2) := by
  refine ⟨two_level_ensemble_is_normalizable, by change (0 : Real) < 1; norm_num,
    twoLevelSelfSlice.reversed_pair_has_opposite_gap _ two_level_transition_is_thermal.2.2.1, ?_⟩
  change Integrable (fun transition : Fin 1 =>
    changedObservableReverseSlice.forwardIntegrand transition) Measure.count
  exact integrable_count_iff.mpr (hasSum_fintype _).summable

theorem pointwise_thermal_fdt_does_not_fix_opposite_observable_lines :
    changedObservableReverseSlice.NonvacuousAt (-Real.log 2) ∧
      changedObservableReverseSlice.symmetrizedSpectrum =
        (oscillatorEnergy 1 (-Real.log 2) : Complex) *
          changedObservableReverseSlice.relaxationSpectrum (-Real.log 2) ∧
      changedObservableReverseSlice.forwardSpectrum ≠ twoLevelSelfSlice.backwardSpectrum := by
  have forward : changedObservableReverseSlice.forwardSpectrum = (4 / 3 : Complex) := by
    change (∫ transition : Fin 1, changedObservableReverseSlice.forwardIntegrand transition
      ∂Measure.count) = (4 / 3 : Complex)
    rw [integral_count, Fin.sum_univ_one]
    change (twoLevelEnsemble.density (1 : Fin 2) : Complex) *
      ((2 * pauliX 1 0) * (2 * pauliX 0 1)) = (4 / 3 : Complex)
    norm_num [pauliX,
      two_level_partition_and_densities.2.2, Complex.ext_iff]
  have nonzero : -Real.log (2 : Real) ≠ 0 := neg_ne_zero.mpr
    (ne_of_gt (Real.log_pos (by norm_num)))
  refine ⟨⟨changed_reverse_observable_still_has_a_thermal_slice, nonzero, ?_⟩,
    changedObservableReverseSlice.canonical_symmetrized_fluctuation_dissipation _
      changed_reverse_observable_still_has_a_thermal_slice nonzero, ?_⟩
  · rw [forward]
    norm_num
  · rw [forward, two_level_ordered_and_symmetrized_spectra.2.1]
    norm_num [Complex.ext_iff]

theorem thermal_line_coefficients_do_not_give_an_integrable_time_correlation :
    twoLevelSelfSlice.NonvacuousSelfAt (Real.log 2) ∧
      ¬Integrable (fun time : Real => twoLevelSelfSlice.orderedTwoTimeIntegrand 1 0 time 0)
        volume := by
  refine ⟨actual_two_level_self_noise_is_nonvacuous,
    twoLevelSelfSlice.nonzero_undamped_line_is_not_time_integrable 1 0 ?_⟩
  norm_num [forwardIntegrand, matrixProduct, pauliX, two_level_partition_and_densities.2.1]

theorem an_off_diagonal_degenerate_observable_is_time_invariant :
    (∀ time : Real, degenerateEnsemble.heisenbergMatrix 1 time pauliX = pauliX) ∧
      pauliX 0 1 ≠ 0 := by
  refine ⟨?_, by norm_num [pauliX]⟩
  intro time
  have invariant : invariantPart degenerateEnsemble pauliX = pauliX := by
    funext initial final
    simp [invariantPart]
  simpa only [invariant] using invariant_part_is_time_independent degenerateEnsemble 1 time pauliX

end Countermodels
end ThermalTransitionSpectrum

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uSystem uRegime uTemperature uFrequency uForce
  uDissipationValue uNoiseValue uTheory uWorld uDerivation
  uResponseSystem uResponseRegime uResponseTemperature uResponseProtocol
  uResponseForce uResponseFlux uResponseKernelArgument uResponseKernelValue
  uResponseTransportValue

/--
The selected noise-dissipation calculation is proof-free data. It retains its
physical indices and the exact proposition-valued relations and value maps
used by the shared route.
-/
structure EquilibriumNoiseDissipationCalculationModel
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Frequency : Type uFrequency)
    (Force : Type uForce) (DissipationValue : Type uDissipationValue)
    (NoiseValue : Type uNoiseValue) where
  system : System
  regime : Regime
  temperature : Temperature
  force : Force
  selectedFrequencySector : Frequency → Prop
  validAt : System → Regime → Prop
  dissipationValueAt : System → Frequency → DissipationValue
  noiseValueAt : System → Force → Frequency → NoiseValue
  noisePredictedFromDissipationAt :
    Temperature → Frequency → DissipationValue → NoiseValue
  equilibriumAt : System → Temperature → Regime → Prop
  linearDissipativeAt : System → Regime → Prop
  generalizedForceFor : Force → System → Prop
  spontaneousEquilibriumFluctuationAt :
    System → Force → Regime → Prop
  dissipationValueRepresentsAt :
    DissipationValue → System → Frequency → Prop
  noiseValueRepresentsAt :
    NoiseValue → System → Force → Frequency → Prop
  noiseValueConventionAt :
    NoiseValue → System → Force → Frequency → Prop
  dissipationCalculation : System → Prop
  equilibriumNoiseCalculation : System → Prop
  noiseDissipationRelationCalculation : System → Prop

/--
Proof-free source constraint for one paper-local derivation of an equilibrium
noise/dissipation relation. It stores the exact selected calculation, a typed
derivation token, and the proposition-valued interpretation of that token,
but no proof that the derivation obtains and no noise-relation output.
-/
structure EquilibriumNoiseDissipationSourceConstraint
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Frequency : Type uFrequency)
    (Force : Type uForce) (DissipationValue : Type uDissipationValue)
    (NoiseValue : Type uNoiseValue) (Derivation : Type uDerivation) where
  calculation :
    EquilibriumNoiseDissipationCalculationModel
      System Regime Temperature Frequency Force DissipationValue NoiseValue
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
Typed equilibrium and dissipative structure used by the complete shared
calculation. The calculated noise-value map is excluded because it belongs to
the explained phenomenon rather than the constraining setup.
-/
structure EquilibriumDissipativeConstraint
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Frequency : Type uFrequency)
    (Force : Type uForce) (DissipationValue : Type uDissipationValue)
    (NoiseValue : Type uNoiseValue) where
  system : System
  regime : Regime
  temperature : Temperature
  force : Force
  selectedFrequencySector : Frequency → Prop
  dissipationValueAt : System → Frequency → DissipationValue
  noisePredictedFromDissipationAt :
    Temperature → Frequency → DissipationValue → NoiseValue

/--
The represented, convention-indexed, frequency-resolved noise relation. It
does not identify the selected value with an observed record or erase the
paper-local spectrum or correlation convention.
-/
structure FrequencyResolvedNoiseRelationPhenomenon
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Frequency : Type uFrequency)
    (Force : Type uForce) (DissipationValue : Type uDissipationValue)
    (NoiseValue : Type uNoiseValue) where
  system : System
  regime : Regime
  temperature : Temperature
  force : Force
  selectedFrequencySector : Frequency → Prop
  dissipationValueAt : System → Frequency → DissipationValue
  noiseValueAt : System → Force → Frequency → NoiseValue
  noisePredictedFromDissipationAt :
    Temperature → Frequency → DissipationValue → NoiseValue

/-- The containing theory remains distinct from the selected calculation. -/
structure EquilibriumNoiseDissipationTheory
    (Theory : Type uTheory)
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Frequency : Type uFrequency)
    (Force : Type uForce) (DissipationValue : Type uDissipationValue)
    (NoiseValue : Type uNoiseValue) where
  theory : Theory
  calculation :
    EquilibriumNoiseDissipationCalculationModel
      System Regime Temperature Frequency Force DissipationValue NoiseValue

/--
The represented equilibrium system remains distinct from the calculation and
the theory using it.
-/
structure EquilibriumNoiseDissipationWorld
    (World : Type uWorld)
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Frequency : Type uFrequency)
    (Force : Type uForce) (DissipationValue : Type uDissipationValue)
    (NoiseValue : Type uNoiseValue) where
  world : World
  calculation :
    EquilibriumNoiseDissipationCalculationModel
      System Regime Temperature Frequency Force DissipationValue NoiseValue

/--
The exact shared claims established by the Nyquist, Callen-Welton, and Kubo
routes. Circuit elements, quantum operators, correlation functions, and
conductivity tensors remain paper-local.
-/
inductive EquilibriumNoiseDissipationClaim where
  | selectedEquilibriumNoiseDissipationSemantics
  | activeFrequencySector
  | selectedEquilibriumDissipativeSetup
  | dissipationCalculation
  | equilibriumNoiseCalculation
  | noiseDissipationRelationCalculation
  | dissipationReadout
  | equilibriumNoiseReadout
  | selectedNoiseValueConvention
  | frequencyScopedNoiseDissipationRelation
deriving DecidableEq, Repr

/--
Paper-local interpretation of the selected noise-dissipation calculation.
Theory use and representation of a physical equilibrium system are independent
bridges.
-/
structure EquilibriumNoiseDissipationInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Frequency : Type uFrequency)
    (Force : Type uForce) (DissipationValue : Type uDissipationValue)
    (NoiseValue : Type uNoiseValue) where
  theoryUsesNoiseDissipationModel :
    Theory →
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue →
      Prop
  noiseDissipationModelRepresentsWorld :
    EquilibriumNoiseDissipationCalculationModel
      System Regime Temperature Frequency Force
        DissipationValue NoiseValue →
      World → Prop
  theoryClaim :
    Theory →
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue →
      EquilibriumNoiseDissipationClaim → Prop
  physicalClaim :
    World →
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue →
      EquilibriumNoiseDissipationClaim → Prop

def equilibriumNoiseDissipationTheoryAt
    {Theory : Type uTheory}
    {System : Type uSystem} {Regime : Type uRegime}
    {Temperature : Type uTemperature} {Frequency : Type uFrequency}
    {Force : Type uForce} {DissipationValue : Type uDissipationValue}
    {NoiseValue : Type uNoiseValue}
    (theory : Theory)
    (calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) :
    EquilibriumNoiseDissipationTheory
      Theory System Regime Temperature Frequency Force
        DissipationValue NoiseValue :=
  ⟨theory, calculation⟩

def equilibriumNoiseDissipationWorldAt
    {World : Type uWorld}
    {System : Type uSystem} {Regime : Type uRegime}
    {Temperature : Type uTemperature} {Frequency : Type uFrequency}
    {Force : Type uForce} {DissipationValue : Type uDissipationValue}
    {NoiseValue : Type uNoiseValue}
    (world : World)
    (calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) :
    EquilibriumNoiseDissipationWorld
      World System Regime Temperature Frequency Force
        DissipationValue NoiseValue :=
  ⟨world, calculation⟩

structure EquilibriumNoiseDissipationContext
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Frequency : Type uFrequency)
    (Force : Type uForce) (DissipationValue : Type uDissipationValue)
    (NoiseValue : Type uNoiseValue) where
  validity : ValidityContext System Regime
  selectedSystem : System
  selectedRegime : Regime
  selectedTemperature : Temperature
  selectedForce : Force
  selectedFrequencySector : Frequency → Prop
  dissipationValueAt : System → Frequency → DissipationValue
  noiseValueAt : System → Force → Frequency → NoiseValue
  noisePredictedFromDissipationAt :
    Temperature → Frequency → DissipationValue → NoiseValue
  equilibriumAt : System → Temperature → Regime → Prop
  linearDissipativeAt : System → Regime → Prop
  generalizedForceFor : Force → System → Prop
  spontaneousEquilibriumFluctuationAt :
    System → Force → Regime → Prop
  dissipationValueRepresentsAt :
    DissipationValue → System → Frequency → Prop
  noiseValueRepresentsAt :
    NoiseValue → System → Force → Frequency → Prop
  noiseValueConventionAt :
    NoiseValue → System → Force → Frequency → Prop
  dissipationCalculation : System → Prop
  equilibriumNoiseCalculation : System → Prop
  noiseDissipationRelationCalculation : System → Prop

namespace EquilibriumNoiseDissipationCalculationModel

variable
  {System : Type uSystem} {Regime : Type uRegime}
  {Temperature : Type uTemperature} {Frequency : Type uFrequency}
  {Force : Type uForce} {DissipationValue : Type uDissipationValue}
  {NoiseValue : Type uNoiseValue}

/--
The declared frequency sector contains an actual frequency. This keeps all
frequency-scoped readout and equality propositions from becoming vacuous.
-/
def ActiveFrequencySector
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  ∃ frequency, model.selectedFrequencySector frequency

def Setup
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  model.validAt model.system model.regime ∧
    model.equilibriumAt model.system model.temperature model.regime ∧
      model.linearDissipativeAt model.system model.regime ∧
        model.generalizedForceFor model.force model.system ∧
          model.spontaneousEquilibriumFluctuationAt
              model.system model.force model.regime ∧
            model.ActiveFrequencySector

def DissipationReadoutBridge
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  model.dissipationCalculation model.system →
    ∀ frequency,
      model.selectedFrequencySector frequency →
        model.dissipationValueRepresentsAt
          (model.dissipationValueAt model.system frequency)
          model.system frequency

def NoiseReadoutBridge
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  model.equilibriumNoiseCalculation model.system →
    ∀ frequency,
      model.selectedFrequencySector frequency →
        model.noiseValueRepresentsAt
          (model.noiseValueAt model.system model.force frequency)
          model.system model.force frequency

/--
The paper-local noise calculation must retain the convention under which its
selected value is a spectrum or correlation. The generic framework does not
identify one-sided, positive-frequency, ordered, or symmetrized conventions.
-/
def NoiseConventionBridge
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  model.equilibriumNoiseCalculation model.system →
    ∀ frequency,
      model.selectedFrequencySector frequency →
        model.noiseValueConventionAt
          (model.noiseValueAt model.system model.force frequency)
          model.system model.force frequency

def NoiseDissipationRelationBridge
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  model.noiseDissipationRelationCalculation model.system →
    ∀ frequency,
      model.selectedFrequencySector frequency →
        model.noiseValueAt model.system model.force frequency =
          model.noisePredictedFromDissipationAt
            model.temperature frequency
              (model.dissipationValueAt model.system frequency)

def TechnicalRouteApplicable
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  model.Setup ∧
    model.dissipationCalculation model.system ∧
      model.equilibriumNoiseCalculation model.system ∧
        model.noiseDissipationRelationCalculation model.system ∧
          model.DissipationReadoutBridge ∧
            model.NoiseReadoutBridge ∧
              model.NoiseConventionBridge ∧
                model.NoiseDissipationRelationBridge

def DissipationReadout
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  ∀ frequency,
    model.selectedFrequencySector frequency →
      model.dissipationValueRepresentsAt
        (model.dissipationValueAt model.system frequency)
        model.system frequency

def NoiseReadout
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  ∀ frequency,
    model.selectedFrequencySector frequency →
      model.noiseValueRepresentsAt
        (model.noiseValueAt model.system model.force frequency)
        model.system model.force frequency

def NoiseConventionReadout
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  ∀ frequency,
    model.selectedFrequencySector frequency →
      model.noiseValueConventionAt
        (model.noiseValueAt model.system model.force frequency)
        model.system model.force frequency

def FrequencyScopedRelation
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  ∀ frequency,
    model.selectedFrequencySector frequency →
      model.noiseValueAt model.system model.force frequency =
        model.noisePredictedFromDissipationAt
          model.temperature frequency
            (model.dissipationValueAt model.system frequency)

/--
The direct, nonvacuous noise-dissipation result. The setup contains an actual
frequency in the selected sector, while the calculations, represented
readouts, selected convention, and quantitative relation hold directly over
the whole sector. No implication-valued route bridge is stored here.
-/
def NonvacuousEquilibriumNoiseDissipationAt
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  model.Setup ∧
    model.dissipationCalculation model.system ∧
      model.equilibriumNoiseCalculation model.system ∧
        model.noiseDissipationRelationCalculation model.system ∧
          model.DissipationReadout ∧
            model.NoiseReadout ∧
              model.NoiseConventionReadout ∧
                model.FrequencyScopedRelation

/-- The selected equilibrium-dissipative constraint as typed data. -/
def selectedEquilibriumDissipativeConstraint
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) :
    EquilibriumDissipativeConstraint
      System Regime Temperature Frequency Force DissipationValue NoiseValue where
  system := model.system
  regime := model.regime
  temperature := model.temperature
  force := model.force
  selectedFrequencySector := model.selectedFrequencySector
  dissipationValueAt := model.dissipationValueAt
  noisePredictedFromDissipationAt :=
    model.noisePredictedFromDissipationAt

/-- The selected represented noise relation whose structure is explained. -/
def selectedFrequencyResolvedNoiseRelationPhenomenon
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) :
    FrequencyResolvedNoiseRelationPhenomenon
      System Regime Temperature Frequency Force DissipationValue NoiseValue where
  system := model.system
  regime := model.regime
  temperature := model.temperature
  force := model.force
  selectedFrequencySector := model.selectedFrequencySector
  dissipationValueAt := model.dissipationValueAt
  noiseValueAt := model.noiseValueAt
  noisePredictedFromDissipationAt :=
    model.noisePredictedFromDissipationAt

/-- Exact proof-free source constraint selected by a model and derivation. -/
def selectedEquilibriumNoiseDissipationSourceConstraint
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    EquilibriumNoiseDissipationSourceConstraint
      System Regime Temperature Frequency Force DissipationValue NoiseValue
        Derivation where
  calculation := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

end EquilibriumNoiseDissipationCalculationModel

namespace EquilibriumNoiseDissipationContext

variable
  {System : Type uSystem} {Regime : Type uRegime}
  {Temperature : Type uTemperature} {Frequency : Type uFrequency}
  {Force : Type uForce} {DissipationValue : Type uDissipationValue}
  {NoiseValue : Type uNoiseValue}

def calculationModel
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) :
    EquilibriumNoiseDissipationCalculationModel
      System Regime Temperature Frequency Force
        DissipationValue NoiseValue where
  system := context.selectedSystem
  regime := context.selectedRegime
  temperature := context.selectedTemperature
  force := context.selectedForce
  selectedFrequencySector := context.selectedFrequencySector
  validAt := context.validity.validAt
  dissipationValueAt := context.dissipationValueAt
  noiseValueAt := context.noiseValueAt
  noisePredictedFromDissipationAt :=
    context.noisePredictedFromDissipationAt
  equilibriumAt := context.equilibriumAt
  linearDissipativeAt := context.linearDissipativeAt
  generalizedForceFor := context.generalizedForceFor
  spontaneousEquilibriumFluctuationAt :=
    context.spontaneousEquilibriumFluctuationAt
  dissipationValueRepresentsAt :=
    context.dissipationValueRepresentsAt
  noiseValueRepresentsAt := context.noiseValueRepresentsAt
  noiseValueConventionAt := context.noiseValueConventionAt
  dissipationCalculation := context.dissipationCalculation
  equilibriumNoiseCalculation := context.equilibriumNoiseCalculation
  noiseDissipationRelationCalculation :=
    context.noiseDissipationRelationCalculation

/--
The selected model is exactly the proof-free calculation data declared by the
paper-local adapter.
-/
def SelectedEquilibriumNoiseDissipationSemanticsAt
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  model = context.calculationModel

/--
The complete exact pre-output boundary used for theory/model/world grounding.
It fixes the context-owned calculation and requires the inhabited equilibrium
linear-dissipative setup, but no calculation, readout, convention, or
noise-dissipation relation.
-/
def SelectedEquilibriumNoiseDissipationSetupAt
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  context.SelectedEquilibriumNoiseDissipationSemanticsAt model ∧
    model.Setup

def RouteApplicableAt
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  context.SelectedEquilibriumNoiseDissipationSemanticsAt model ∧
    model.TechnicalRouteApplicable

def EstablishedEquilibriumNoiseDissipationAt
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  context.SelectedEquilibriumNoiseDissipationSemanticsAt model ∧
    model.NonvacuousEquilibriumNoiseDissipationAt

/--
Structural-explanation semantics for the complete equilibrium
noise-dissipation route. A candidate satisfies the typed constraint only when
the exact selected setup, all three calculations, the physical readouts, the
noise-value convention, and the frequency-scoped relation bridge are
applicable. Numerical equality or a dissipative label alone is insufficient.
-/
def toStructuralExplanationContext
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) :
    StructuralExplanationContext
      (EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
      (EquilibriumDissipativeConstraint
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
      (FrequencyResolvedNoiseRelationPhenomenon
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = calculation ∧
      constraint = candidate.selectedEquilibriumDissipativeConstraint ∧
        regime = candidate.regime ∧
          context.RouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = calculation ∧
      phenomenon =
          candidate.selectedFrequencyResolvedNoiseRelationPhenomenon ∧
        regime = candidate.regime ∧
          (∃ frequency,
            phenomenon.selectedFrequencySector frequency) ∧
          (∀ frequency,
              phenomenon.selectedFrequencySector frequency →
                candidate.dissipationValueRepresentsAt
                  (phenomenon.dissipationValueAt
                    phenomenon.system frequency)
                  phenomenon.system frequency) ∧
          (∀ frequency,
            phenomenon.selectedFrequencySector frequency →
              candidate.noiseValueRepresentsAt
                (phenomenon.noiseValueAt
                  phenomenon.system phenomenon.force frequency)
                phenomenon.system phenomenon.force frequency) ∧
          (∀ frequency,
            phenomenon.selectedFrequencySector frequency →
              candidate.noiseValueConventionAt
                (phenomenon.noiseValueAt
                  phenomenon.system phenomenon.force frequency)
                phenomenon.system phenomenon.force frequency) ∧
          (∀ frequency,
            phenomenon.selectedFrequencySector frequency →
              phenomenon.noiseValueAt
                  phenomenon.system phenomenon.force frequency =
                phenomenon.noisePredictedFromDissipationAt
                  phenomenon.temperature frequency
                    (phenomenon.dissipationValueAt
                      phenomenon.system frequency))

/--
Source-sensitive structural semantics for one typed paper derivation. The
source constraint must carry the exact selected calculation and realized
derivation token; the physical constraint and explained phenomenon remain the
ones fixed by the existing shared route.
-/
def toSourceStructuralExplanationContext
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
      (EquilibriumNoiseDissipationSourceConstraint
        System Regime Temperature Frequency Force DissipationValue NoiseValue
          Derivation)
      (FrequencyResolvedNoiseRelationPhenomenon
        System Regime Temperature Frequency Force DissipationValue NoiseValue)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = calculation ∧
      constraint =
          calculation.selectedEquilibriumNoiseDissipationSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = calculation.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext calculation).satisfies
              candidate calculation.selectedEquilibriumDissipativeConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext calculation).phenomenonObtains

/-- The complete selected route structurally explains its noise relation. -/
def DirectStructuralNoiseDissipationExplanationAt
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  (context.toStructuralExplanationContext calculation).StructurallyExplains
    calculation calculation.selectedFrequencyResolvedNoiseRelationPhenomenon
      calculation.regime

/-- Source-sensitive structural explanation by one typed paper derivation. -/
def DirectSourceStructuralNoiseDissipationExplanationAt
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceStructuralExplanationContext calculation
      sourceDerivation derivationObtains)
    |>.StructurallyExplains calculation
      calculation.selectedFrequencyResolvedNoiseRelationPhenomenon
        calculation.regime

theorem established_relation_iff_selected_and_nonvacuous
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue} :
    context.EstablishedEquilibriumNoiseDissipationAt model ↔
      context.SelectedEquilibriumNoiseDissipationSemanticsAt model ∧
        model.NonvacuousEquilibriumNoiseDissipationAt := by
  rfl

/--
Interpret a declared shared claim directly at the selected calculation. This
model-level semantics is independent of any later theory or world bridge.
-/
def ClaimHoldsAt
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (model :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (claim : EquilibriumNoiseDissipationClaim) : Prop :=
  match claim with
  | .selectedEquilibriumNoiseDissipationSemantics =>
      context.SelectedEquilibriumNoiseDissipationSemanticsAt model
  | .activeFrequencySector => model.ActiveFrequencySector
  | .selectedEquilibriumDissipativeSetup => model.Setup
  | .dissipationCalculation =>
      model.dissipationCalculation model.system
  | .equilibriumNoiseCalculation =>
      model.equilibriumNoiseCalculation model.system
  | .noiseDissipationRelationCalculation =>
      model.noiseDissipationRelationCalculation model.system
  | .dissipationReadout => model.DissipationReadout
  | .equilibriumNoiseReadout => model.NoiseReadout
  | .selectedNoiseValueConvention => model.NoiseConventionReadout
  | .frequencyScopedNoiseDissipationRelation =>
      model.FrequencyScopedRelation

/--
Interpret the selected spectral calculation without identifying it with its
containing theory or represented physical equilibrium system.
-/
def toTheoryModelContext
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EquilibriumNoiseDissipationInterpretation
        Theory World System Regime Temperature Frequency Force
          DissipationValue NoiseValue) :
    TheoryModelContext
      (EquilibriumNoiseDissipationWorld
        World System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
      (EquilibriumNoiseDissipationTheory
        Theory System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
      (EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
      EquilibriumNoiseDissipationClaim
      Unit where
  modelOf calculation theory :=
    calculation = theory.calculation ∧
      context.SelectedEquilibriumNoiseDissipationSetupAt calculation ∧
        interpretation.theoryUsesNoiseDissipationModel
          theory.theory calculation
  represents calculation world _scope :=
    calculation = world.calculation ∧
      context.SelectedEquilibriumNoiseDissipationSetupAt calculation ∧
        interpretation.noiseDissipationModelRepresentsWorld
          calculation world.world
  modelEntails calculation claim _scope :=
    context.SelectedEquilibriumNoiseDissipationSemanticsAt calculation ∧
      context.ClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesNoiseDissipationModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim
        theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.noiseDissipationModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim
        world.world world.calculation claim

def TheoryModelGroundingAt
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EquilibriumNoiseDissipationInterpretation
        Theory World System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (theory : Theory)
    (world : World)
    (calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      calculation
      (equilibriumNoiseDissipationTheoryAt theory calculation)
      ()) ∧
    (context.toTheoryModelContext interpretation
    |>.ModelConclusionsAreWorldSound
      calculation
      (equilibriumNoiseDissipationWorldAt world calculation)
      ())

def TheoryModelGroundedEquilibriumNoiseDissipationAt
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EquilibriumNoiseDissipationInterpretation
        Theory World System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (theory : Theory)
    (world : World)
    (calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) : Prop :=
  context.EstablishedEquilibriumNoiseDissipationAt calculation ∧
    context.TheoryModelGroundingAt
      interpretation theory world calculation

theorem setup_calculations_and_bridges_make_route_applicable
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (selected :
      context.SelectedEquilibriumNoiseDissipationSemanticsAt calculation)
    (setup : calculation.Setup)
    (dissipation :
      calculation.dissipationCalculation calculation.system)
    (noise :
      calculation.equilibriumNoiseCalculation calculation.system)
    (relation :
      calculation.noiseDissipationRelationCalculation calculation.system)
    (dissipationBridge : calculation.DissipationReadoutBridge)
    (noiseBridge : calculation.NoiseReadoutBridge)
    (conventionBridge : calculation.NoiseConventionBridge)
    (relationBridge : calculation.NoiseDissipationRelationBridge) :
    context.RouteApplicableAt calculation :=
  ⟨selected, setup, dissipation, noise, relation,
    dissipationBridge, noiseBridge, conventionBridge, relationBridge⟩

theorem applicable_route_establishes_equilibrium_noise_dissipation
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (applicable : context.RouteApplicableAt calculation) :
    context.EstablishedEquilibriumNoiseDissipationAt calculation := by
  rcases applicable with
    ⟨selected, setup, dissipation, noise, relation,
      dissipationBridge, noiseBridge, conventionBridge, relationBridge⟩
  exact
    ⟨selected, setup, dissipation, noise, relation,
      dissipationBridge dissipation,
      noiseBridge noise,
      conventionBridge noise,
      relationBridge relation⟩

/--
The selected equilibrium-dissipative constraint necessitates the represented
frequency-resolved noise relation. This theorem isolates the shared logical
bridge used by both route-only and source-sensitive explanations.
-/
theorem selected_equilibrium_dissipative_constraint_necessitates_noise_relation
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue) :
    (context.toStructuralExplanationContext calculation)
      |>.ConstraintNecessitates
        calculation.selectedEquilibriumDissipativeConstraint
          calculation.selectedFrequencyResolvedNoiseRelationPhenomenon
            calculation.regime := by
  intro candidate satisfies
  rcases satisfies with ⟨rfl, _constraint, _regime, candidateRoute⟩
  have established :=
    context.applicable_route_establishes_equilibrium_noise_dissipation
      candidateRoute
  exact
    ⟨rfl, rfl, rfl,
      established.2.1.2.2.2.2.2,
      established.2.2.2.2.2.1,
      established.2.2.2.2.2.2.1,
      established.2.2.2.2.2.2.2.1,
      established.2.2.2.2.2.2.2.2⟩

/--
The complete applicable route is a satisfied structural constraint that
necessitates the represented frequency-resolved noise relation. This theorem
does not turn the relation into a causal mechanism or an observed record.
-/
theorem applicable_route_realizes_structural_noise_dissipation_explanation
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (applicable : context.RouteApplicableAt calculation) :
    context.DirectStructuralNoiseDissipationExplanationAt calculation := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext calculation) calculation
      calculation.selectedEquilibriumDissipativeConstraint
        calculation.selectedFrequencyResolvedNoiseRelationPhenomenon
          calculation.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · exact
      context
        |>.selected_equilibrium_dissipative_constraint_necessitates_noise_relation
          calculation

/--
A realized paper derivation and the raw applicable route explain the selected
noise relation without consuming an established or nonvacuous endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_structural_noise_dissipation_explanation
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.RouteApplicableAt calculation) :
    context.DirectSourceStructuralNoiseDissipationExplanationAt calculation
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext calculation
      sourceDerivation derivationObtains)
    calculation
    (calculation.selectedEquilibriumNoiseDissipationSourceConstraint
      sourceDerivation derivationObtains)
    calculation.selectedFrequencyResolvedNoiseRelationPhenomenon
    calculation.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfied
    exact
      context
        |>.selected_equilibrium_dissipative_constraint_necessitates_noise_relation
          calculation candidate satisfied.2.2.2.2

theorem
    source_structural_noise_dissipation_explanation_entails_frequency_scoped_relation
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralNoiseDissipationExplanationAt calculation
        sourceDerivation derivationObtains) :
    calculation.FrequencyScopedRelation := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext calculation
        sourceDerivation derivationObtains)
      calculation calculation.selectedFrequencyResolvedNoiseRelationPhenomenon
        calculation.regime explanation
  rcases obtains with
    ⟨_candidateEq, _phenomenonEq, _regimeEq, _active,
      _dissipationReadout, _noiseReadout, _convention, relation⟩
  exact relation

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_noise_dissipation_explanation_exposes_derivation
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralNoiseDissipationExplanationAt calculation
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary
noise-dissipation explanation. The selected dissipative constraint, complete
route, and frequency-scoped relation remain fixed; only the independently
realized source derivation is discarded.
-/
theorem
    source_structural_noise_dissipation_explanation_entails_ordinary_explanation
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralNoiseDissipationExplanationAt calculation
        sourceDerivation derivationObtains) :
    context.DirectStructuralNoiseDissipationExplanationAt calculation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies :
      (context.toStructuralExplanationContext calculation).satisfies
        calculation calculation.selectedEquilibriumDissipativeConstraint
          calculation.regime :=
    satisfied.2.2.2.2
  exact
    context.applicable_route_realizes_structural_noise_dissipation_explanation
      ordinarySatisfies.2.2.2

theorem established_relation_exhibits_nonvacuous_frequency_resolved_route
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (established :
      context.EstablishedEquilibriumNoiseDissipationAt calculation) :
    calculation.NonvacuousEquilibriumNoiseDissipationAt :=
  established.2

theorem established_relation_realizes_every_shared_claim
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (established :
      context.EstablishedEquilibriumNoiseDissipationAt calculation) :
    ∀ claim, context.ClaimHoldsAt calculation claim := by
  intro claim
  cases claim with
  | selectedEquilibriumNoiseDissipationSemantics => exact established.1
  | activeFrequencySector => exact established.2.1.2.2.2.2.2
  | selectedEquilibriumDissipativeSetup => exact established.2.1
  | dissipationCalculation => exact established.2.2.1
  | equilibriumNoiseCalculation => exact established.2.2.2.1
  | noiseDissipationRelationCalculation => exact established.2.2.2.2.1
  | dissipationReadout => exact established.2.2.2.2.2.1
  | equilibriumNoiseReadout => exact established.2.2.2.2.2.2.1
  | selectedNoiseValueConvention => exact established.2.2.2.2.2.2.2.1
  | frequencyScopedNoiseDissipationRelation =>
      exact established.2.2.2.2.2.2.2.2

/--
Exact selected semantics and the inhabited equilibrium linear-dissipative
setup ground the selected calculation independently of its three calculations,
readouts, convention, and noise-dissipation conclusion.
-/
theorem theory_model_inputs_establish_grounding
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EquilibriumNoiseDissipationInterpretation
        Theory World System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (theory : Theory)
    (world : World)
    (calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    (setup :
      context.SelectedEquilibriumNoiseDissipationSetupAt calculation)
    (theoryUses :
      interpretation.theoryUsesNoiseDissipationModel theory calculation)
    (represents :
      interpretation.noiseDissipationModelRepresentsWorld calculation world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt calculation claim →
          interpretation.theoryClaim theory calculation claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt calculation claim →
          interpretation.physicalClaim world calculation claim) :
    context.TheoryModelGroundingAt
      interpretation theory world calculation := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        calculation
        (equilibriumNoiseDissipationTheoryAt theory calculation) () ∧
      semantics.ModelConclusionsAreWorldSound
        calculation
        (equilibriumNoiseDissipationWorldAt world calculation) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem established_relation_and_grounding_establish_theory_model_grounded_relation
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EquilibriumNoiseDissipationInterpretation
        Theory World System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {theory : Theory}
    {world : World}
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (established :
      context.EstablishedEquilibriumNoiseDissipationAt calculation)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world calculation) :
    context.TheoryModelGroundedEquilibriumNoiseDissipationAt
      interpretation theory world calculation :=
  ⟨established, grounding⟩

theorem grounded_relation_exposes_complete_technical_route
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EquilibriumNoiseDissipationInterpretation
        Theory World System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    {theory : Theory}
    {world : World}
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (grounded :
      context.TheoryModelGroundedEquilibriumNoiseDissipationAt
        interpretation theory world calculation) :
    context.RouteApplicableAt calculation := by
  rcases grounded.1 with
    ⟨selected, setup, dissipation, noise, relation,
      dissipationReadout, noiseReadout, conventionReadout,
      frequencyRelation⟩
  exact
    ⟨selected, setup, dissipation, noise, relation,
      fun _supplied => dissipationReadout,
      fun _supplied => noiseReadout,
      fun _supplied => conventionReadout,
      fun _supplied => frequencyRelation⟩

theorem grounded_relation_exposes_theory_and_world_bridges
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EquilibriumNoiseDissipationInterpretation
        Theory World System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    {theory : Theory}
    {world : World}
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (grounded :
      context.TheoryModelGroundedEquilibriumNoiseDissipationAt
        interpretation theory world calculation) :
    context.TheoryModelGroundingAt
      interpretation theory world calculation :=
  grounded.2

theorem grounded_relation_transfers_all_claims_to_theory_and_world
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EquilibriumNoiseDissipationInterpretation
        Theory World System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    {theory : Theory}
    {world : World}
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (grounded :
      context.TheoryModelGroundedEquilibriumNoiseDissipationAt
        interpretation theory world calculation) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (equilibriumNoiseDissipationTheoryAt theory calculation)
          claim ()) ∧
        (context.toTheoryModelContext interpretation
        |>.trueIn
          (equilibriumNoiseDissipationWorldAt world calculation)
          claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails calculation claim () :=
    ⟨grounded.1.1,
      context.established_relation_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        calculation
        (equilibriumNoiseDissipationTheoryAt theory calculation)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        calculation
        (equilibriumNoiseDissipationWorldAt world calculation)
        claim () modelConclusion grounded.2.2⟩

theorem established_relation_exposes_selected_semantics
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (established :
      context.EstablishedEquilibriumNoiseDissipationAt calculation) :
    context.SelectedEquilibriumNoiseDissipationSemanticsAt calculation :=
  established.1

theorem established_relation_exposes_frequency_scoped_value_equality
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (established :
      context.EstablishedEquilibriumNoiseDissipationAt calculation) :
    ∀ frequency,
      calculation.selectedFrequencySector frequency →
        calculation.noiseValueAt
            calculation.system calculation.force frequency =
          calculation.noisePredictedFromDissipationAt
            calculation.temperature frequency
              (calculation.dissipationValueAt
                calculation.system frequency) :=
  established.2.2.2.2.2.2.2.2

/--
An established frequency-scoped relation contains a real frequency in its
declared sector; the quantified equality is therefore not vacuous.
-/
theorem established_relation_exposes_active_frequency_sector
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (established :
      context.EstablishedEquilibriumNoiseDissipationAt calculation) :
    calculation.ActiveFrequencySector :=
  established.2.1.2.2.2.2.2

theorem established_relation_exposes_setup_and_calculations
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (established :
      context.EstablishedEquilibriumNoiseDissipationAt calculation) :
    calculation.Setup ∧
      calculation.dissipationCalculation calculation.system ∧
        calculation.equilibriumNoiseCalculation calculation.system ∧
          calculation.noiseDissipationRelationCalculation
            calculation.system :=
  ⟨established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1⟩

theorem established_relation_exposes_physical_readouts
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (established :
      context.EstablishedEquilibriumNoiseDissipationAt calculation) :
    (∀ frequency,
      calculation.selectedFrequencySector frequency →
        calculation.dissipationValueRepresentsAt
          (calculation.dissipationValueAt calculation.system frequency)
          calculation.system frequency) ∧
      ∀ frequency,
        calculation.selectedFrequencySector frequency →
          calculation.noiseValueRepresentsAt
            (calculation.noiseValueAt
              calculation.system calculation.force frequency)
            calculation.system calculation.force frequency :=
  ⟨established.2.2.2.2.2.1, established.2.2.2.2.2.2.1⟩

/--
An established shared relation retains the paper-selected meaning of the
noise value rather than only its numerical equality to a prediction.
-/
theorem established_relation_exposes_selected_noise_value_convention
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (established :
      context.EstablishedEquilibriumNoiseDissipationAt calculation) :
    ∀ frequency,
      calculation.selectedFrequencySector frequency →
        calculation.noiseValueConventionAt
          (calculation.noiseValueAt
            calculation.system calculation.force frequency)
          calculation.system calculation.force frequency :=
  established.2.2.2.2.2.2.2.1

theorem established_relation_exposes_interpretation_bridges
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (established :
      context.EstablishedEquilibriumNoiseDissipationAt calculation) :
    calculation.DissipationReadoutBridge ∧
      calculation.NoiseReadoutBridge ∧
        calculation.NoiseConventionBridge ∧
          calculation.NoiseDissipationRelationBridge := by
  exact
    ⟨fun _supplied => established.2.2.2.2.2.1,
      fun _supplied => established.2.2.2.2.2.2.1,
      fun _supplied => established.2.2.2.2.2.2.2.1,
      fun _supplied => established.2.2.2.2.2.2.2.2⟩

theorem established_relation_exposes_complete_route
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (established :
      context.EstablishedEquilibriumNoiseDissipationAt calculation) :
    context.RouteApplicableAt calculation := by
  rcases established with
    ⟨selected, setup, dissipation, noise, relation,
      dissipationReadout, noiseReadout, conventionReadout,
      frequencyRelation⟩
  exact
    ⟨selected, setup, dissipation, noise, relation,
      fun _supplied => dissipationReadout,
      fun _supplied => noiseReadout,
      fun _supplied => conventionReadout,
      fun _supplied => frequencyRelation⟩

/-- An established represented relation reconstructs its explanation route. -/
theorem established_relation_realizes_structural_noise_dissipation_explanation
    (context :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {calculation :
      EquilibriumNoiseDissipationCalculationModel
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue}
    (established :
      context.EstablishedEquilibriumNoiseDissipationAt calculation) :
    context.DirectStructuralNoiseDissipationExplanationAt calculation :=
  context
    |>.applicable_route_realizes_structural_noise_dissipation_explanation
      (context.established_relation_exposes_complete_route established)

namespace Countermodels

inductive NoiseSystem where
  | target
  | control
  | excluded
deriving DecidableEq

inductive NoiseRegime where
  | equilibrium
  | control
deriving DecidableEq

inductive NoiseTemperature where
  | selected
  | control
deriving DecidableEq

inductive NoiseFrequency where
  | low
  | high
  | control
deriving DecidableEq

inductive NoiseForce where
  | drive
  | control
deriving DecidableEq

inductive NoiseDissipationValue where
  | low
  | high
  | control
deriving DecidableEq

inductive NoisePower where
  | quiet
  | high
  | control
deriving DecidableEq

def representedNoiseSystem : NoiseSystem → NoiseRegime → Prop
  | .target, .equilibrium => True
  | .control, .control => True
  | _, _ => False

/--
All three calculation flags can be true while the declared frequency sector
is empty. The strengthened shared route rejects this vacuous case.
-/
def emptyFrequencySectorContext :
    EquilibriumNoiseDissipationContext
      NoiseSystem NoiseRegime NoiseTemperature NoiseFrequency
        NoiseForce NoiseDissipationValue NoisePower where
  validity := { validAt := representedNoiseSystem }
  selectedSystem := .target
  selectedRegime := .equilibrium
  selectedTemperature := .selected
  selectedForce := .drive
  selectedFrequencySector := fun _ => False
  dissipationValueAt
    | .target, .low => .low
    | .target, .high => .high
    | .control, .control => .control
    | _, _ => .low
  noiseValueAt
    | .control, .control, .control => .control
    | _, _, _ => .quiet
  noisePredictedFromDissipationAt
    | .selected, .high, .high => .high
    | .control, .control, .control => .control
    | _, _, _ => .quiet
  equilibriumAt
    | .target, .selected, .equilibrium => True
    | .control, .control, .control => True
    | _, _, _ => False
  linearDissipativeAt := representedNoiseSystem
  generalizedForceFor
    | .drive, .target => True
    | .control, .control => True
    | _, _ => False
  spontaneousEquilibriumFluctuationAt
    | .target, .drive, .equilibrium => True
    | .control, .control, .control => True
    | _, _, _ => False
  dissipationValueRepresentsAt
    | .low, .target, .low => True
    | .high, .target, .high => True
    | .control, .control, .control => True
    | _, _, _ => False
  noiseValueRepresentsAt
    | .quiet, .target, .drive, .low => True
    | .quiet, .target, .drive, .high => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  noiseValueConventionAt
    | .quiet, .target, .drive, .low => True
    | .quiet, .target, .drive, .high => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  dissipationCalculation
    | .target => True
    | .control => True
    | .excluded => False
  equilibriumNoiseCalculation
    | .target => True
    | .control => True
    | .excluded => False
  noiseDissipationRelationCalculation
    | .target => True
    | .control => True
    | .excluded => False

def emptyFrequencySectorModel :=
  emptyFrequencySectorContext.calculationModel

theorem empty_frequency_sector_blocks_vacuous_establishment :
    emptyFrequencySectorModel.dissipationCalculation
        emptyFrequencySectorModel.system ∧
      emptyFrequencySectorModel.equilibriumNoiseCalculation
          emptyFrequencySectorModel.system ∧
        emptyFrequencySectorModel.noiseDissipationRelationCalculation
            emptyFrequencySectorModel.system ∧
          ¬emptyFrequencySectorModel.ActiveFrequencySector ∧
            ¬(emptyFrequencySectorContext
              |>.EstablishedEquilibriumNoiseDissipationAt
                emptyFrequencySectorModel) := by
  have notActive : ¬emptyFrequencySectorModel.ActiveFrequencySector := by
    rintro ⟨frequency, inSector⟩
    exact inSector
  refine ⟨trivial, trivial, trivial, notActive, ?_⟩
  intro established
  exact
    notActive
      (emptyFrequencySectorContext
        |>.established_relation_exposes_active_frequency_sector established)

structure ReducedEquilibriumNoiseReadout where
  calculatedNoisePower : Nat
  requiredEquilibriumNoisePower : Nat

def missingEquilibriumNoiseCalculation : ReducedEquilibriumNoiseReadout where
  calculatedNoisePower := 0
  requiredEquilibriumNoisePower := 1

def setupWithoutNoiseCalculation :
    EquilibriumNoiseDissipationContext
      Unit Unit Unit Unit Unit Unit Unit where
  validity := { validAt := fun _ _ => True }
  selectedSystem := ()
  selectedRegime := ()
  selectedTemperature := ()
  selectedForce := ()
  selectedFrequencySector := fun _ => True
  dissipationValueAt := fun _ _ => ()
  noiseValueAt := fun _ _ _ => ()
  noisePredictedFromDissipationAt := fun _ _ _ => ()
  equilibriumAt := fun _ _ _ => True
  linearDissipativeAt := fun _ _ => True
  generalizedForceFor := fun _ _ => True
  spontaneousEquilibriumFluctuationAt := fun _ _ _ => True
  dissipationValueRepresentsAt := fun _ _ _ => True
  noiseValueRepresentsAt := fun _ _ _ _ => True
  noiseValueConventionAt := fun _ _ _ _ => True
  dissipationCalculation := fun _ => True
  equilibriumNoiseCalculation := fun _ =>
    missingEquilibriumNoiseCalculation.calculatedNoisePower =
      missingEquilibriumNoiseCalculation.requiredEquilibriumNoisePower
  noiseDissipationRelationCalculation := fun _ => True

def setupWithoutNoiseCalculationModel :=
  setupWithoutNoiseCalculation.calculationModel

theorem equilibrium_dissipative_setup_does_not_supply_noise_calculation :
    setupWithoutNoiseCalculationModel.Setup ∧
      ¬setupWithoutNoiseCalculationModel.equilibriumNoiseCalculation
        setupWithoutNoiseCalculationModel.system := by
  exact
    ⟨⟨trivial, trivial, trivial, trivial, trivial, ⟨(), trivial⟩⟩,
      by
        intro calculation
        have impossible : (0 : Nat) = 1 := calculation
        exact Nat.noConfusion impossible⟩

def calculationsWithoutRelation :
    EquilibriumNoiseDissipationContext
      Unit Unit Unit Unit Unit Bool Bool where
  validity := { validAt := fun _ _ => True }
  selectedSystem := ()
  selectedRegime := ()
  selectedTemperature := ()
  selectedForce := ()
  selectedFrequencySector := fun _ => True
  dissipationValueAt := fun _ _ => false
  noiseValueAt := fun _ _ _ => true
  noisePredictedFromDissipationAt := fun _ _ value => value
  equilibriumAt := fun _ _ _ => True
  linearDissipativeAt := fun _ _ => True
  generalizedForceFor := fun _ _ => True
  spontaneousEquilibriumFluctuationAt := fun _ _ _ => True
  dissipationValueRepresentsAt := fun _ _ _ => True
  noiseValueRepresentsAt := fun _ _ _ _ => True
  noiseValueConventionAt := fun _ _ _ _ => True
  dissipationCalculation := fun _ => True
  equilibriumNoiseCalculation := fun _ => True
  noiseDissipationRelationCalculation := fun _ => True

def calculationsWithoutRelationModel :=
  calculationsWithoutRelation.calculationModel

theorem dissipation_and_noise_calculations_do_not_supply_relation_bridge :
    calculationsWithoutRelationModel.dissipationCalculation () ∧
      calculationsWithoutRelationModel.equilibriumNoiseCalculation () ∧
        calculationsWithoutRelationModel.noiseDissipationRelationCalculation () ∧
          ¬calculationsWithoutRelationModel.NoiseDissipationRelationBridge := by
  refine ⟨trivial, trivial, trivial, ?_⟩
  intro bridge
  have equality := bridge trivial () trivial
  exact Bool.noConfusion equality

def oneFrequencyOnly :
    EquilibriumNoiseDissipationContext
      NoiseSystem NoiseRegime NoiseTemperature NoiseFrequency
        NoiseForce NoiseDissipationValue NoisePower :=
  { emptyFrequencySectorContext with
    selectedFrequencySector
      | .low => True
      | .high => True
      | .control => False }

def oneFrequencyOnlyModel :=
  oneFrequencyOnly.calculationModel

theorem one_frequency_relation_does_not_establish_sector_relation :
    oneFrequencyOnlyModel.noiseValueAt .target .drive .low =
        oneFrequencyOnlyModel.noisePredictedFromDissipationAt
          .selected .low
            (oneFrequencyOnlyModel.dissipationValueAt .target .low) ∧
      ¬oneFrequencyOnlyModel.NoiseDissipationRelationBridge := by
  constructor
  · rfl
  · intro bridge
    have atHigh := bridge trivial .high trivial
    exact NoisePower.noConfusion atHigh

def equalValuesWithoutPhysicalReadout :
    EquilibriumNoiseDissipationContext
      NoiseSystem NoiseRegime NoiseTemperature NoiseFrequency
        NoiseForce NoiseDissipationValue NoisePower :=
  { oneFrequencyOnly with
    selectedFrequencySector
      | .low => True
      | _ => False
    dissipationValueRepresentsAt
      | .control, .control, .control => True
      | _, _, _ => False
    noiseValueRepresentsAt
      | .control, .control, .control, .control => True
      | _, _, _, _ => False
    noiseValueConventionAt
      | .control, .control, .control, .control => True
      | _, _, _, _ => False }

def equalValuesWithoutPhysicalReadoutModel :=
  equalValuesWithoutPhysicalReadout.calculationModel

theorem numerical_equality_does_not_supply_physical_readout :
    equalValuesWithoutPhysicalReadoutModel.NoiseDissipationRelationBridge ∧
      ¬equalValuesWithoutPhysicalReadoutModel.DissipationReadoutBridge ∧
        ¬equalValuesWithoutPhysicalReadoutModel.NoiseReadoutBridge := by
  refine ⟨?_, ?_, ?_⟩
  · intro relation frequency inSector
    cases frequency
    · rfl
    · exact False.elim inSector
    · exact False.elim inSector
  · intro bridge
    exact bridge trivial .low trivial
  · intro bridge
    exact bridge trivial .low trivial

def controlledFrequencyNoise :
    EquilibriumNoiseDissipationContext
      NoiseSystem NoiseRegime NoiseTemperature NoiseFrequency
        NoiseForce NoiseDissipationValue NoisePower :=
  { oneFrequencyOnly with
    selectedSystem := .control
    selectedRegime := .control
    selectedTemperature := .control
    selectedForce := .control
    selectedFrequencySector
      | .control => True
      | _ => False }

def controlledFrequencyNoiseModel :=
  controlledFrequencyNoise.calculationModel

theorem frequency_noise_roles_distinguish_systems_temperatures_frequencies_values_and_controls :
    oneFrequencyOnlyModel.system = .target ∧
      oneFrequencyOnlyModel.temperature = .selected ∧
        oneFrequencyOnlyModel.selectedFrequencySector .low ∧
          oneFrequencyOnlyModel.selectedFrequencySector .high ∧
            ¬oneFrequencyOnlyModel.selectedFrequencySector .control ∧
              oneFrequencyOnlyModel.dissipationValueAt .target .low = .low ∧
                oneFrequencyOnlyModel.dissipationValueAt
                    .target .high = .high ∧
                  oneFrequencyOnlyModel.noiseValueAt
                      .target .drive .high = .quiet ∧
                    oneFrequencyOnlyModel.noisePredictedFromDissipationAt
                        .selected .high .high = .high ∧
                      controlledFrequencyNoise.EstablishedEquilibriumNoiseDissipationAt
                            controlledFrequencyNoiseModel := by
  simp [oneFrequencyOnlyModel, oneFrequencyOnly,
    emptyFrequencySectorContext, controlledFrequencyNoise,
    controlledFrequencyNoiseModel,
    EstablishedEquilibriumNoiseDissipationAt,
    EquilibriumNoiseDissipationCalculationModel.NonvacuousEquilibriumNoiseDissipationAt,
    EquilibriumNoiseDissipationCalculationModel.Setup,
    EquilibriumNoiseDissipationCalculationModel.ActiveFrequencySector,
    EquilibriumNoiseDissipationCalculationModel.DissipationReadout,
    EquilibriumNoiseDissipationCalculationModel.NoiseReadout,
    EquilibriumNoiseDissipationCalculationModel.NoiseConventionReadout,
    EquilibriumNoiseDissipationCalculationModel.FrequencyScopedRelation,
    SelectedEquilibriumNoiseDissipationSemanticsAt,
    representedNoiseSystem, calculationModel]
  refine ⟨⟨.control, trivial⟩, ?_, ?_, ?_⟩
  all_goals
    intro frequency inSector
    cases frequency <;> simp_all

/--
A correct numerical relation with all three calculation flags does not
structurally explain equilibrium noise when the dissipation and noise values
lack physical readouts. This blocks an equation-only interpretation of the
shared theorem.
-/
theorem
    numerical_relation_without_physical_readout_does_not_structurally_explain_noise_dissipation :
    equalValuesWithoutPhysicalReadoutModel.Setup ∧
      equalValuesWithoutPhysicalReadoutModel.dissipationCalculation
          equalValuesWithoutPhysicalReadoutModel.system ∧
        equalValuesWithoutPhysicalReadoutModel.equilibriumNoiseCalculation
            equalValuesWithoutPhysicalReadoutModel.system ∧
          equalValuesWithoutPhysicalReadoutModel.noiseDissipationRelationCalculation
            equalValuesWithoutPhysicalReadoutModel.system ∧
            equalValuesWithoutPhysicalReadoutModel.NoiseDissipationRelationBridge ∧
              ¬equalValuesWithoutPhysicalReadoutModel.DissipationReadoutBridge ∧
                ¬equalValuesWithoutPhysicalReadoutModel.NoiseReadoutBridge ∧
                  ¬(equalValuesWithoutPhysicalReadout
                    |>.DirectStructuralNoiseDissipationExplanationAt
                      equalValuesWithoutPhysicalReadoutModel) := by
  have readoutAudit := numerical_equality_does_not_supply_physical_readout
  refine
    ⟨⟨trivial, trivial, trivial, trivial, trivial, ⟨.low, trivial⟩⟩,
      trivial, trivial, trivial, readoutAudit.1, readoutAudit.2.1,
      readoutAudit.2.2, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have route := satisfies.2.2.2
  exact readoutAudit.2.1 route.2.2.2.2.2.1

/--
A represented noise value can satisfy the numerical fluctuation-dissipation
equality while failing the paper-selected spectral convention. Representation
and numerical agreement therefore do not reconstruct the missing convention.
-/
def representedNoiseWithoutSelectedConvention :
    EquilibriumNoiseDissipationContext
      Unit Unit Unit Unit Unit Unit Unit where
  validity := { validAt := fun _ _ => True }
  selectedSystem := ()
  selectedRegime := ()
  selectedTemperature := ()
  selectedForce := ()
  selectedFrequencySector := fun _ => True
  dissipationValueAt := fun _ _ => ()
  noiseValueAt := fun _ _ _ => ()
  noisePredictedFromDissipationAt := fun _ _ _ => ()
  equilibriumAt := fun _ _ _ => True
  linearDissipativeAt := fun _ _ => True
  generalizedForceFor := fun _ _ => True
  spontaneousEquilibriumFluctuationAt := fun _ _ _ => True
  dissipationValueRepresentsAt := fun _ _ _ => True
  noiseValueRepresentsAt := fun _ _ _ _ => True
  noiseValueConventionAt := fun _ _ _ _ => False
  dissipationCalculation := fun _ => True
  equilibriumNoiseCalculation := fun _ => True
  noiseDissipationRelationCalculation := fun _ => True

def representedNoiseWithoutSelectedConventionModel :=
  representedNoiseWithoutSelectedConvention.calculationModel

theorem represented_noise_and_numerical_equality_do_not_supply_selected_convention :
    representedNoiseWithoutSelectedConventionModel.NoiseReadoutBridge ∧
      representedNoiseWithoutSelectedConventionModel.NoiseDissipationRelationBridge ∧
        ¬representedNoiseWithoutSelectedConventionModel.NoiseConventionBridge ∧
          ¬representedNoiseWithoutSelectedConvention.RouteApplicableAt
            representedNoiseWithoutSelectedConventionModel := by
  have noConvention :
      ¬representedNoiseWithoutSelectedConventionModel.NoiseConventionBridge := by
    intro bridge
    exact bridge trivial () trivial
  refine ⟨?_, ?_, noConvention, ?_⟩
  · intro _calculation _frequency _inSector
    trivial
  · intro _calculation _frequency _inSector
    rfl
  · intro applicable
    exact noConvention applicable.2.2.2.2.2.2.2.1

def vacuousBridgesWithoutSetupOrCalculations :
    EquilibriumNoiseDissipationContext
      Unit Unit Unit Unit Unit Unit Unit where
  validity := { validAt := fun _ _ => False }
  selectedSystem := ()
  selectedRegime := ()
  selectedTemperature := ()
  selectedForce := ()
  selectedFrequencySector := fun _ => True
  dissipationValueAt := fun _ _ => ()
  noiseValueAt := fun _ _ _ => ()
  noisePredictedFromDissipationAt := fun _ _ _ => ()
  equilibriumAt := fun _ _ _ => False
  linearDissipativeAt := fun _ _ => False
  generalizedForceFor := fun _ _ => False
  spontaneousEquilibriumFluctuationAt := fun _ _ _ => False
  dissipationValueRepresentsAt := fun _ _ _ => False
  noiseValueRepresentsAt := fun _ _ _ _ => False
  noiseValueConventionAt := fun _ _ _ _ => False
  dissipationCalculation := fun _ => False
  equilibriumNoiseCalculation := fun _ => False
  noiseDissipationRelationCalculation := fun _ => False

def vacuousBridgesWithoutSetupOrCalculationsModel :=
  vacuousBridgesWithoutSetupOrCalculations.calculationModel

theorem implication_valued_bridges_without_setup_or_calculations_are_not_applicable :
    vacuousBridgesWithoutSetupOrCalculationsModel.DissipationReadoutBridge ∧
      vacuousBridgesWithoutSetupOrCalculationsModel.NoiseReadoutBridge ∧
        vacuousBridgesWithoutSetupOrCalculationsModel.NoiseDissipationRelationBridge ∧
          ¬vacuousBridgesWithoutSetupOrCalculationsModel.Setup ∧
            ¬vacuousBridgesWithoutSetupOrCalculationsModel.dissipationCalculation
                vacuousBridgesWithoutSetupOrCalculationsModel.system ∧
              ¬vacuousBridgesWithoutSetupOrCalculationsModel.equilibriumNoiseCalculation
                  vacuousBridgesWithoutSetupOrCalculationsModel.system ∧
                ¬vacuousBridgesWithoutSetupOrCalculationsModel.noiseDissipationRelationCalculation
                    vacuousBridgesWithoutSetupOrCalculationsModel.system ∧
                  ¬vacuousBridgesWithoutSetupOrCalculations.RouteApplicableAt
                    vacuousBridgesWithoutSetupOrCalculationsModel ∧
                    ¬vacuousBridgesWithoutSetupOrCalculations.EstablishedEquilibriumNoiseDissipationAt
                        vacuousBridgesWithoutSetupOrCalculationsModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro calculation
    exact False.elim calculation
  · intro calculation
    exact False.elim calculation
  · intro calculation
    exact False.elim calculation
  · intro setup
    exact setup.1
  · exact id
  · exact id
  · exact id
  · intro applicable
    exact applicable.2.1.1
  · intro established
    exact established.2.1.1

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def completedTechnicalContext :
    EquilibriumNoiseDissipationContext
      Unit Unit Unit Unit Unit Unit Unit where
  validity := { validAt := fun _ _ => True }
  selectedSystem := ()
  selectedRegime := ()
  selectedTemperature := ()
  selectedForce := ()
  selectedFrequencySector := fun _ => True
  dissipationValueAt := fun _ _ => ()
  noiseValueAt := fun _ _ _ => ()
  noisePredictedFromDissipationAt := fun _ _ _ => ()
  equilibriumAt := fun _ _ _ => True
  linearDissipativeAt := fun _ _ => True
  generalizedForceFor := fun _ _ => True
  spontaneousEquilibriumFluctuationAt := fun _ _ _ => True
  dissipationValueRepresentsAt := fun _ _ _ => True
  noiseValueRepresentsAt := fun _ _ _ _ => True
  noiseValueConventionAt := fun _ _ _ _ => True
  dissipationCalculation := fun _ => True
  equilibriumNoiseCalculation := fun _ => True
  noiseDissipationRelationCalculation := fun _ => True

def completedTechnicalModel :=
  completedTechnicalContext.calculationModel

def completedTechnicalRoute :
    completedTechnicalContext.RouteApplicableAt completedTechnicalModel :=
  completedTechnicalContext
    |>.setup_calculations_and_bridges_make_route_applicable
      rfl
      ⟨trivial, trivial, trivial, trivial, trivial, ⟨(), trivial⟩⟩
      trivial
      trivial
      trivial
      (fun _ _ _ => trivial)
      (fun _ _ _ => trivial)
      (fun _ _ _ => trivial)
      (fun _ _ _ => rfl)

def completedTechnicalResult :
    completedTechnicalContext.EstablishedEquilibriumNoiseDissipationAt
      completedTechnicalModel :=
  completedTechnicalContext
    |>.applicable_route_establishes_equilibrium_noise_dissipation
      completedTechnicalRoute

/--
The completed route and represented frequency-resolved relation do not
manufacture a paper-local derivation. Thus output-equivalent noise laws can
remain derivationally distinct.
-/
theorem
    completed_relation_and_route_without_source_derivation_have_no_source_structural_explanation :
    completedTechnicalContext.EstablishedEquilibriumNoiseDissipationAt
        completedTechnicalModel ∧
      completedTechnicalContext.RouteApplicableAt completedTechnicalModel ∧
        ((completedTechnicalContext.toSourceStructuralExplanationContext
            completedTechnicalModel () (fun _ : Unit => False))
          |>.phenomenonObtains completedTechnicalModel
            completedTechnicalModel.selectedFrequencyResolvedNoiseRelationPhenomenon
              completedTechnicalModel.regime) ∧
          ¬(completedTechnicalContext
            |>.DirectSourceStructuralNoiseDissipationExplanationAt
              completedTechnicalModel () (fun _ : Unit => False)) := by
  have result := completedTechnicalResult.2
  have phenomenon :
      (completedTechnicalContext.toSourceStructuralExplanationContext
          completedTechnicalModel () (fun _ : Unit => False))
        |>.phenomenonObtains completedTechnicalModel
          completedTechnicalModel.selectedFrequencyResolvedNoiseRelationPhenomenon
            completedTechnicalModel.regime :=
    ⟨rfl, rfl, rfl,
      result.1.2.2.2.2.2,
      result.2.2.2.2.1,
      result.2.2.2.2.2.1,
      result.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2⟩
  refine ⟨completedTechnicalResult, completedTechnicalRoute, phenomenon, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

def theoryRejectsFrequencyScopedRelation :
    EquilibriumNoiseDissipationInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesNoiseDissipationModel := fun _ _ => True
  noiseDissipationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .frequencyScopedNoiseDissipationRelation
  physicalClaim := fun _ _ _ => True

theorem completed_noise_dissipation_relation_does_not_supply_theory_model_grounding :
    completedTechnicalContext.EstablishedEquilibriumNoiseDissipationAt
        completedTechnicalModel ∧
      ¬completedTechnicalContext.TheoryModelGroundingAt
        theoryRejectsFrequencyScopedRelation
        .selected .selected completedTechnicalModel := by
  refine ⟨completedTechnicalResult, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      EquilibriumNoiseDissipationClaim.frequencyScopedNoiseDissipationRelation
      ⟨completedTechnicalResult.1,
        completedTechnicalResult.2.2.2.2.2.2.2.2⟩
  exact transferred.2 rfl

def allNoiseDissipationClaimsDeclaredTrue :
    EquilibriumNoiseDissipationInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesNoiseDissipationModel := fun _ _ => True
  noiseDissipationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredClaimsGroundingWithoutTechnicalRoute :
    setupWithoutNoiseCalculation.TheoryModelGroundingAt
      allNoiseDissipationClaimsDeclaredTrue
      .selected .selected
      setupWithoutNoiseCalculationModel := by
  apply
    setupWithoutNoiseCalculation.theory_model_inputs_establish_grounding
      allNoiseDissipationClaimsDeclaredTrue
      .selected .selected setupWithoutNoiseCalculationModel
  · exact
      ⟨rfl,
        equilibrium_dissipative_setup_does_not_supply_noise_calculation.1⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_technical_route :
    setupWithoutNoiseCalculation.TheoryModelGroundingAt
        allNoiseDissipationClaimsDeclaredTrue
        .selected .selected
        setupWithoutNoiseCalculationModel ∧
      ¬setupWithoutNoiseCalculation.RouteApplicableAt
        setupWithoutNoiseCalculationModel := by
  refine ⟨declaredClaimsGroundingWithoutTechnicalRoute, ?_⟩
  intro applicable
  exact
    equilibrium_dissipative_setup_does_not_supply_noise_calculation.2
      applicable.2.2.2.1

theorem setup_bounded_grounding_does_not_supply_direct_noise_dissipation :
    setupWithoutNoiseCalculation.TheoryModelGroundingAt
        allNoiseDissipationClaimsDeclaredTrue
        .selected .selected
        setupWithoutNoiseCalculationModel ∧
      ¬(setupWithoutNoiseCalculationModel
        |>.NonvacuousEquilibriumNoiseDissipationAt) ∧
        ¬setupWithoutNoiseCalculation.EstablishedEquilibriumNoiseDissipationAt
          setupWithoutNoiseCalculationModel := by
  refine ⟨declaredClaimsGroundingWithoutTechnicalRoute, ?_, ?_⟩
  · intro direct
    exact
      equilibrium_dissipative_setup_does_not_supply_noise_calculation.2
        direct.2.2.1
  · intro established
    exact
      equilibrium_dissipative_setup_does_not_supply_noise_calculation.2
        established.2.2.2.1

theorem theory_and_world_claims_do_not_reconstruct_the_technical_route :
    let calculation :=
      vacuousBridgesWithoutSetupOrCalculationsModel
    let semantic :=
      vacuousBridgesWithoutSetupOrCalculations.toTheoryModelContext
        allNoiseDissipationClaimsDeclaredTrue
    (∀ claim,
      semantic.theoryEntails
        (equilibriumNoiseDissipationTheoryAt TestTheory.selected calculation)
        claim ()) ∧
      (∀ claim,
        semantic.trueIn
          (equilibriumNoiseDissipationWorldAt
            TestWorld.selected calculation)
          claim ()) ∧
        ¬vacuousBridgesWithoutSetupOrCalculations.EstablishedEquilibriumNoiseDissipationAt
          calculation := by
  dsimp
  exact
    ⟨(fun _claim => ⟨trivial, trivial⟩),
      (fun _claim => ⟨trivial, trivial⟩),
      fun established => established.2.1.1⟩

def selectedDataContext :
    EquilibriumNoiseDissipationContext
      Bool Bool Bool Bool Bool Bool Bool where
  validity :=
    { validAt := fun system regime =>
        system = true ∧ regime = true }
  selectedSystem := true
  selectedRegime := true
  selectedTemperature := true
  selectedForce := true
  selectedFrequencySector := fun frequency => frequency = true
  dissipationValueAt := fun system frequency => system && frequency
  noiseValueAt := fun system force frequency =>
    system && force && frequency
  noisePredictedFromDissipationAt :=
    fun temperature frequency dissipation =>
      temperature && frequency && dissipation
  equilibriumAt := fun system temperature regime =>
    system = true ∧ temperature = true ∧ regime = true
  linearDissipativeAt := fun system regime =>
    system = true ∧ regime = true
  generalizedForceFor := fun force system =>
    force = true ∧ system = true
  spontaneousEquilibriumFluctuationAt := fun system force regime =>
    system = true ∧ force = true ∧ regime = true
  dissipationValueRepresentsAt := fun value system frequency =>
    value = true ∧ system = true ∧ frequency = true
  noiseValueRepresentsAt := fun value system force frequency =>
    value = true ∧ system = true ∧ force = true ∧ frequency = true
  noiseValueConventionAt := fun value system force frequency =>
    value = true ∧ system = true ∧ force = true ∧ frequency = true
  dissipationCalculation := fun system => system = true
  equilibriumNoiseCalculation := fun system => system = true
  noiseDissipationRelationCalculation := fun system => system = true

def selectedDataCalculation :=
  selectedDataContext.calculationModel

def changedSystemCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with system := false }

def changedRegimeCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with regime := false }

def changedTemperatureCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with temperature := false }

def changedForceCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with force := false }

def changedFrequencySectorCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with
      selectedFrequencySector := fun _ => False }

def changedValidityCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with validAt := fun _ _ => False }

def changedDissipationValueCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with
      dissipationValueAt := fun _ _ => false }

def changedNoiseValueCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with
      noiseValueAt := fun _ _ _ => false }

def changedNoisePredictionCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with
      noisePredictedFromDissipationAt := fun _ _ _ => false }

def changedEquilibriumCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with equilibriumAt := fun _ _ _ => False }

def changedLinearDissipationCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with
      linearDissipativeAt := fun _ _ => False }

def changedGeneralizedForceCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with
      generalizedForceFor := fun _ _ => False }

def changedSpontaneousFluctuationCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with
      spontaneousEquilibriumFluctuationAt := fun _ _ _ => False }

def changedDissipationReadoutCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with
      dissipationValueRepresentsAt := fun _ _ _ => False }

def changedNoiseReadoutCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with
      noiseValueRepresentsAt := fun _ _ _ _ => False }

def changedNoiseConventionCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with
      noiseValueConventionAt := fun _ _ _ _ => False }

def changedDissipationCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with
      dissipationCalculation := fun _ => False }

def changedEquilibriumNoiseCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with
      equilibriumNoiseCalculation := fun _ => False }

def changedRelationCalculation :
    EquilibriumNoiseDissipationCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with
      noiseDissipationRelationCalculation := fun _ => False }

inductive SelectedNoiseDissipationDataComponent where
  | system
  | regime
  | temperature
  | force
deriving DecidableEq, Repr

def mutateSelectedNoiseDissipationData :
    SelectedNoiseDissipationDataComponent →
      EquilibriumNoiseDissipationCalculationModel
        Bool Bool Bool Bool Bool Bool Bool
  | .system => changedSystemCalculation
  | .regime => changedRegimeCalculation
  | .temperature => changedTemperatureCalculation
  | .force => changedForceCalculation

inductive NoiseDissipationSemanticComponent where
  | frequencySector
  | validity
  | dissipationValueMap
  | noiseValueMap
  | noisePredictionMap
  | equilibrium
  | linearDissipation
  | generalizedForce
  | spontaneousFluctuation
  | dissipationReadout
  | noiseReadout
  | noiseConvention
  | dissipationCalculation
  | equilibriumNoiseCalculation
  | relationCalculation
deriving DecidableEq, Repr

def mutateNoiseDissipationSemanticComponent :
    NoiseDissipationSemanticComponent →
      EquilibriumNoiseDissipationCalculationModel
        Bool Bool Bool Bool Bool Bool Bool
  | .frequencySector => changedFrequencySectorCalculation
  | .validity => changedValidityCalculation
  | .dissipationValueMap => changedDissipationValueCalculation
  | .noiseValueMap => changedNoiseValueCalculation
  | .noisePredictionMap => changedNoisePredictionCalculation
  | .equilibrium => changedEquilibriumCalculation
  | .linearDissipation => changedLinearDissipationCalculation
  | .generalizedForce => changedGeneralizedForceCalculation
  | .spontaneousFluctuation => changedSpontaneousFluctuationCalculation
  | .dissipationReadout => changedDissipationReadoutCalculation
  | .noiseReadout => changedNoiseReadoutCalculation
  | .noiseConvention => changedNoiseConventionCalculation
  | .dissipationCalculation => changedDissipationCalculation
  | .equilibriumNoiseCalculation => changedEquilibriumNoiseCalculation
  | .relationCalculation => changedRelationCalculation

theorem selected_noise_dissipation_indices_are_not_semantically_inert :
    selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        selectedDataCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedSystemCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedRegimeCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedTemperatureCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedForceCalculation := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg EquilibriumNoiseDissipationCalculationModel.system selected
    cases changed
  · intro selected
    have changed :=
      congrArg EquilibriumNoiseDissipationCalculationModel.regime selected
    cases changed
  · intro selected
    have changed :=
      congrArg EquilibriumNoiseDissipationCalculationModel.temperature
        selected
    cases changed
  · intro selected
    have changed :=
      congrArg EquilibriumNoiseDissipationCalculationModel.force selected
    cases changed

theorem selected_noise_dissipation_relations_are_not_semantically_inert :
    selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        selectedDataCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedFrequencySectorCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedValidityCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedDissipationValueCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedNoiseValueCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedNoisePredictionCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedEquilibriumCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedLinearDissipationCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedGeneralizedForceCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedSpontaneousFluctuationCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedDissipationReadoutCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedNoiseReadoutCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedNoiseConventionCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedDissipationCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedEquilibriumNoiseCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedRelationCalculation := by
  refine
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrFun
        (congrArg
          (fun model => model.selectedFrequencySector)
          selected)
        true
    simp [changedFrequencySectorCalculation, selectedDataCalculation,
      selectedDataContext, calculationModel] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrArg (fun model => model.validAt) selected)
          true)
        true
    simp [changedValidityCalculation, selectedDataCalculation,
      selectedDataContext, calculationModel] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrArg (fun model => model.dissipationValueAt) selected)
          true)
        true
    simp [changedDissipationValueCalculation, selectedDataCalculation,
      selectedDataContext, calculationModel] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg (fun model => model.noiseValueAt) selected)
            true)
          true)
        true
    simp [changedNoiseValueCalculation, selectedDataCalculation,
      selectedDataContext, calculationModel] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg
              (fun model => model.noisePredictedFromDissipationAt)
              selected)
            true)
          true)
        true
    simp [changedNoisePredictionCalculation, selectedDataCalculation,
      selectedDataContext, calculationModel] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg (fun model => model.equilibriumAt) selected)
            true)
          true)
        true
    simp [changedEquilibriumCalculation, selectedDataCalculation,
      selectedDataContext, calculationModel] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrArg (fun model => model.linearDissipativeAt) selected)
          true)
        true
    simp [changedLinearDissipationCalculation, selectedDataCalculation,
      selectedDataContext, calculationModel] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrArg (fun model => model.generalizedForceFor) selected)
          true)
        true
    simp [changedGeneralizedForceCalculation, selectedDataCalculation,
      selectedDataContext, calculationModel] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg
              (fun model => model.spontaneousEquilibriumFluctuationAt)
              selected)
            true)
          true)
        true
    simp [changedSpontaneousFluctuationCalculation,
      selectedDataCalculation, selectedDataContext, calculationModel]
      at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg
              (fun model => model.dissipationValueRepresentsAt)
              selected)
            true)
          true)
        true
    simp [changedDissipationReadoutCalculation, selectedDataCalculation,
      selectedDataContext, calculationModel] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrArg
                (fun model => model.noiseValueRepresentsAt)
                selected)
              true)
            true)
          true)
        true
    simp [changedNoiseReadoutCalculation, selectedDataCalculation,
      selectedDataContext, calculationModel] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrArg
                (fun model => model.noiseValueConventionAt)
                selected)
              true)
            true)
          true)
        true
    simp [changedNoiseConventionCalculation, selectedDataCalculation,
      selectedDataContext, calculationModel] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrArg (fun model => model.dissipationCalculation) selected)
        true
    simp [changedDissipationCalculation, selectedDataCalculation,
      selectedDataContext, calculationModel] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrArg
          (fun model => model.equilibriumNoiseCalculation)
          selected)
        true
    simp [changedEquilibriumNoiseCalculation, selectedDataCalculation,
      selectedDataContext, calculationModel] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrArg
          (fun model => model.noiseDissipationRelationCalculation)
          selected)
        true
    simp [changedRelationCalculation, selectedDataCalculation,
      selectedDataContext, calculationModel] at atFalse

theorem all_nineteen_model_components_are_observable :
    (selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        selectedDataCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedSystemCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedRegimeCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedTemperatureCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedForceCalculation) ∧
    (selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        selectedDataCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedFrequencySectorCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedValidityCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedDissipationValueCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedNoiseValueCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedNoisePredictionCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedEquilibriumCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedLinearDissipationCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedGeneralizedForceCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedSpontaneousFluctuationCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedDissipationReadoutCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedNoiseReadoutCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedNoiseConventionCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedDissipationCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedEquilibriumNoiseCalculation ∧
      ¬selectedDataContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        changedRelationCalculation) :=
  ⟨selected_noise_dissipation_indices_are_not_semantically_inert,
    selected_noise_dissipation_relations_are_not_semantically_inert⟩

theorem selected_noise_dissipation_model_realizes_nonvacuous_frequency_route :
    selectedDataContext.EstablishedEquilibriumNoiseDissipationAt
        selectedDataCalculation ∧
      selectedDataCalculation.NonvacuousEquilibriumNoiseDissipationAt := by
  have established :
      selectedDataContext.EstablishedEquilibriumNoiseDissipationAt
        selectedDataCalculation := by
    simp [EstablishedEquilibriumNoiseDissipationAt,
      SelectedEquilibriumNoiseDissipationSemanticsAt,
      EquilibriumNoiseDissipationCalculationModel.NonvacuousEquilibriumNoiseDissipationAt,
      EquilibriumNoiseDissipationCalculationModel.Setup,
      EquilibriumNoiseDissipationCalculationModel.ActiveFrequencySector,
      EquilibriumNoiseDissipationCalculationModel.DissipationReadout,
      EquilibriumNoiseDissipationCalculationModel.NoiseReadout,
      EquilibriumNoiseDissipationCalculationModel.NoiseConventionReadout,
      EquilibriumNoiseDissipationCalculationModel.FrequencyScopedRelation,
      selectedDataCalculation, selectedDataContext, calculationModel]
  exact
    ⟨established,
      selectedDataContext
        |>.established_relation_exhibits_nonvacuous_frequency_resolved_route
          established⟩

theorem all_four_selected_noise_dissipation_data_change_route_used_semantics
    (component : SelectedNoiseDissipationDataComponent) :
    selectedDataCalculation.NonvacuousEquilibriumNoiseDissipationAt ∧
      ¬(mutateSelectedNoiseDissipationData component
        |>.NonvacuousEquilibriumNoiseDissipationAt) := by
  refine
    ⟨selected_noise_dissipation_model_realizes_nonvacuous_frequency_route.2,
      ?_⟩
  cases component <;>
    simp [EquilibriumNoiseDissipationCalculationModel.NonvacuousEquilibriumNoiseDissipationAt,
      EquilibriumNoiseDissipationCalculationModel.Setup,
      EquilibriumNoiseDissipationCalculationModel.ActiveFrequencySector,
      EquilibriumNoiseDissipationCalculationModel.DissipationReadout,
      EquilibriumNoiseDissipationCalculationModel.NoiseReadout,
      EquilibriumNoiseDissipationCalculationModel.NoiseConventionReadout,
      EquilibriumNoiseDissipationCalculationModel.FrequencyScopedRelation,
      mutateSelectedNoiseDissipationData, changedSystemCalculation,
      changedRegimeCalculation, changedTemperatureCalculation,
      changedForceCalculation, selectedDataCalculation, selectedDataContext,
      calculationModel]

theorem all_fifteen_noise_dissipation_semantic_components_change_route_used_semantics
    (component : NoiseDissipationSemanticComponent) :
    selectedDataCalculation.NonvacuousEquilibriumNoiseDissipationAt ∧
      ¬(mutateNoiseDissipationSemanticComponent component
        |>.NonvacuousEquilibriumNoiseDissipationAt) := by
  refine
    ⟨selected_noise_dissipation_model_realizes_nonvacuous_frequency_route.2,
      ?_⟩
  cases component <;>
    simp [EquilibriumNoiseDissipationCalculationModel.NonvacuousEquilibriumNoiseDissipationAt,
      EquilibriumNoiseDissipationCalculationModel.Setup,
      EquilibriumNoiseDissipationCalculationModel.ActiveFrequencySector,
      EquilibriumNoiseDissipationCalculationModel.DissipationReadout,
      EquilibriumNoiseDissipationCalculationModel.NoiseReadout,
      EquilibriumNoiseDissipationCalculationModel.NoiseConventionReadout,
      EquilibriumNoiseDissipationCalculationModel.FrequencyScopedRelation,
      mutateNoiseDissipationSemanticComponent,
      changedFrequencySectorCalculation, changedValidityCalculation,
      changedDissipationValueCalculation, changedNoiseValueCalculation,
      changedNoisePredictionCalculation, changedEquilibriumCalculation,
      changedLinearDissipationCalculation,
      changedGeneralizedForceCalculation,
      changedSpontaneousFluctuationCalculation,
      changedDissipationReadoutCalculation, changedNoiseReadoutCalculation,
      changedNoiseConventionCalculation, changedDissipationCalculation,
      changedEquilibriumNoiseCalculation, changedRelationCalculation,
      selectedDataCalculation, selectedDataContext, calculationModel]

/-- The three original sources realizing the neutral noise/dissipation route. -/
inductive PhysicalNoiseSource where
  | nyquist1928
  | callenWelton1951
  | kubo1957
deriving DecidableEq, Repr

/-- Source derivations are kept distinct from their shared output shape. -/
inductive PhysicalNoiseDerivation where
  | secondLawFilterAndMatchedTransmissionLine
  | transitionAndEquilibriumSpectralSums
  | responseCorrelationConductivityTheorem
deriving DecidableEq, Repr

inductive PhysicalNoiseBranch where
  | nyquistClassicalOneSidedVoltage
  | nyquistPlanckReplacementWithoutZeroPoint
  | nyquistCurrentTransferAndCarrierScope
  | callenWeltonGeneralizedQuantumForce
  | callenWeltonClassicalLimitAndApplications
  | callenWeltonCoherenceInterpretation
  | kuboSymmetrizedCurrentCorrelation
  | kuboClassicalLimitAndNyquistSpecialization
  | kuboResponseScopeAndObservationBoundary
deriving DecidableEq, Repr

inductive PhysicalNoiseScopeClaim where
  | sourceQualifiedEquilibriumNoiseDissipation
  | nyquistPlanckReplacementIncludesHalfQuantum
  | nyquistMicroscopicCarrierDataEnterExplicitly
  | nyquistGasReceiverKineticTheoryCalculationCompleted
  | callenWeltonClassicalLimitExactAtAllFrequencies
  | callenWeltonVacuumTermIsThermalOnly
  | callenWeltonGeneralIrreversibilityTheoryCompleted
  | kuboSymmetrizedCorrelationIsJointObservedCorrelation
  | kuboIsolatedStaticEqualsIsothermalUnconditionally
  | kuboProjectedBandInheritsFullSumRule
  | kuboSimpleEinsteinRelationDeterminesInteractingRelation
deriving DecidableEq, Repr

/--
Value-level source physics that the generic framework intentionally forgets.
The numerical slots are witnesses for formula structure and scope, not proofs
of spectral integrals or quantum dynamics.
-/
structure PhysicalNoiseSourceReadout where
  source : PhysicalNoiseSource
  derivation : PhysicalNoiseDerivation
  branch : PhysicalNoiseBranch
  planckConstantValue : Real
  reducedPlanckConstantValue : Real
  boltzmannConstantValue : Real
  temperatureValue : Real
  ordinaryFrequencyValue : Real
  angularFrequencyValue : Real
  frequencyIntervalWidthValue : Real
  resistanceValue : Real
  dissipativeImpedanceRealPartValue : Real
  transferAdmittanceMagnitudeSquaredValue : Real
  transferBandwidthValue : Real
  classicalVoltageNoiseSpectrumValue : Real
  measuredCurrentNoiseIntegralValue : Real
  thermalOscillatorEnergyValue : Real
  zeroPointEnergyValue : Real
  oscillatorMeanEnergyValue : Real
  positiveFrequencyNoiseSpectrumValue : Real
  generalizedMeanSquareForceValue : Real
  classicalGeneralizedMeanSquareForceValue : Real
  dissipationValue : Real
  symmetrizedCurrentCorrelationValue : Real
  orderedCurrentCorrelationValue : Real
  symmetricConductivityRealPartValue : Real
  antisymmetricConductivityImaginaryPartValue : Real
  classicalCorrelationKernelValue : Real
  wallPressureVarianceValue : Real
  volumePressureVarianceValue : Real
  equalTemperatureConductors : Bool
  secondLawBalanceRetained : Bool
  nondissipativeFilterSelectsFrequency : Bool
  frequencyLocalBalanceRetained : Bool
  matchedTransmissionLineRetained : Bool
  noReflectionAtLineEnds : Bool
  transmissionLineModeCountRetained : Bool
  equipartitionEnergyPerModeRetained : Bool
  oneSidedPositiveFrequencyConvention : Bool
  microscopicCarrierDataEnterOnlyThroughResistance : Bool
  gasReceiverKineticTheoryCalculationCompleted : Bool
  zeroPointContributionAbsent : Bool
  planckReplacementExperimentallyIndistinguishableInRange : Bool
  generalizedForceConjugateToExtensiveCoordinate : Bool
  zeroAppliedForceEquilibrium : Bool
  spontaneousGeneralizedForceFluctuation : Bool
  perturbativeTransitionSumRetained : Bool
  equilibriumSpectralSumRetained : Bool
  boltzmannWeightingRetained : Bool
  upwardDownwardBalanceRetained : Bool
  dissipatedPowerQuadraticInPerturbation : Bool
  positiveFrequencyMeanSquareConvention : Bool
  zeroPointContributionIncluded : Bool
  highTemperatureOrLowFrequencyQualified : Bool
  classicalLimitApproximateNotExact : Bool
  brownianHighFrequencyQualificationRetained : Bool
  vacuumRadiationApplicationRetained : Bool
  acousticWallVolumeFactorTwoRetained : Bool
  sourceSystemInitiallyCoherent : Bool
  fluctuationsDestroySourceCoherence : Bool
  broadIrreversibilityTheoryCompleted : Bool
  broadIrreversibilityTheoryFutureWork : Bool
  symmetrizedCurrentCorrelationConvention : Bool
  orderedAndSymmetrizedCorrelationsIdentified : Bool
  actualJointObservationClaimed : Bool
  observationBridgeQualified : Bool
  exactConductivityCorrelationTheoremRetained : Bool
  quantumOscillatorKernelRetained : Bool
  classicalKernelLimitRecovered : Bool
  isolatedStaticEqualsIsothermalUnconditionally : Bool
  reciprocityRequiresTimeReversalSigns : Bool
  fullFrequencySumRuleRetained : Bool
  projectedBandInheritsFullSumRule : Bool
  simpleEinsteinRelationRetained : Bool
  interactingEinsteinRelationIndependent : Bool

/-- Nyquist's classical circuit derivation and one-sided voltage convention. -/
def PhysicalNyquistClassicalVoltageAt
    (readout : PhysicalNoiseSourceReadout) : Prop :=
  readout.source = .nyquist1928 ∧
    readout.derivation = .secondLawFilterAndMatchedTransmissionLine ∧
      (readout.branch = .nyquistClassicalOneSidedVoltage ∨
        readout.branch = .nyquistPlanckReplacementWithoutZeroPoint ∨
          readout.branch = .nyquistCurrentTransferAndCarrierScope) ∧
        0 < readout.boltzmannConstantValue ∧
          0 < readout.temperatureValue ∧
            0 < readout.ordinaryFrequencyValue ∧
              0 < readout.frequencyIntervalWidthValue ∧
                0 ≤ readout.resistanceValue ∧
                  readout.angularFrequencyValue =
                      2 * Real.pi * readout.ordinaryFrequencyValue ∧
                    readout.classicalVoltageNoiseSpectrumValue *
                        readout.frequencyIntervalWidthValue =
                      4 * readout.resistanceValue *
                        readout.boltzmannConstantValue *
                          readout.temperatureValue *
                            readout.frequencyIntervalWidthValue ∧
                      readout.equalTemperatureConductors = true ∧
                        readout.secondLawBalanceRetained = true ∧
                          readout.nondissipativeFilterSelectsFrequency = true ∧
                            readout.frequencyLocalBalanceRetained = true ∧
                              readout.matchedTransmissionLineRetained = true ∧
                                readout.noReflectionAtLineEnds = true ∧
                                  readout.transmissionLineModeCountRetained =
                                      true ∧
                                    readout.equipartitionEnergyPerModeRetained =
                                        true ∧
                                      readout.oneSidedPositiveFrequencyConvention =
                                          true

/-- Nyquist's p. 113 replacement is thermal and explicitly zero-point-free. -/
def PhysicalNyquistPlanckReplacementAt
    (readout : PhysicalNoiseSourceReadout) : Prop :=
  PhysicalNyquistClassicalVoltageAt readout ∧
    readout.branch = .nyquistPlanckReplacementWithoutZeroPoint ∧
      0 < readout.planckConstantValue ∧
        readout.thermalOscillatorEnergyValue =
            (readout.planckConstantValue * readout.ordinaryFrequencyValue) /
              (Real.exp
                  (readout.planckConstantValue *
                      readout.ordinaryFrequencyValue /
                    (readout.boltzmannConstantValue *
                      readout.temperatureValue)) - 1) ∧
          readout.zeroPointEnergyValue = 0 ∧
            readout.zeroPointContributionAbsent = true ∧
              readout.planckReplacementExperimentallyIndistinguishableInRange =
                true

/-- Nyquist's current-transfer and carrier-scope statements remain separate. -/
def PhysicalNyquistCurrentTransferAndCarrierScopeAt
    (readout : PhysicalNoiseSourceReadout) : Prop :=
  PhysicalNyquistClassicalVoltageAt readout ∧
    readout.branch = .nyquistCurrentTransferAndCarrierScope ∧
      0 ≤ readout.transferAdmittanceMagnitudeSquaredValue ∧
        0 < readout.transferBandwidthValue ∧
          readout.measuredCurrentNoiseIntegralValue =
              (2 / Real.pi) * readout.boltzmannConstantValue *
                readout.temperatureValue * readout.resistanceValue *
                  readout.transferAdmittanceMagnitudeSquaredValue *
                    readout.transferBandwidthValue ∧
            readout.microscopicCarrierDataEnterOnlyThroughResistance = true ∧
              readout.gasReceiverKineticTheoryCalculationCompleted = false

/-- Callen-Welton's quantum generalized-force relation and half quantum. -/
def PhysicalCallenWeltonGeneralizedQuantumNoiseAt
    (readout : PhysicalNoiseSourceReadout) : Prop :=
  readout.source = .callenWelton1951 ∧
    readout.derivation = .transitionAndEquilibriumSpectralSums ∧
      (readout.branch = .callenWeltonGeneralizedQuantumForce ∨
        readout.branch = .callenWeltonClassicalLimitAndApplications ∨
          readout.branch = .callenWeltonCoherenceInterpretation) ∧
        0 < readout.reducedPlanckConstantValue ∧
          0 < readout.boltzmannConstantValue ∧
            0 < readout.temperatureValue ∧
              0 < readout.angularFrequencyValue ∧
                0 ≤ readout.dissipationValue ∧
                  readout.oscillatorMeanEnergyValue =
                      readout.reducedPlanckConstantValue *
                          readout.angularFrequencyValue / 2 +
                        (readout.reducedPlanckConstantValue *
                            readout.angularFrequencyValue) /
                          (Real.exp
                              (readout.reducedPlanckConstantValue *
                                  readout.angularFrequencyValue /
                                (readout.boltzmannConstantValue *
                                  readout.temperatureValue)) - 1) ∧
                    readout.zeroPointEnergyValue =
                        readout.reducedPlanckConstantValue *
                          readout.angularFrequencyValue / 2 ∧
                      readout.positiveFrequencyNoiseSpectrumValue =
                          (2 / Real.pi) * readout.dissipationValue *
                            readout.oscillatorMeanEnergyValue ∧
                        readout.generalizedForceConjugateToExtensiveCoordinate =
                            true ∧
                          readout.zeroAppliedForceEquilibrium = true ∧
                            readout.spontaneousGeneralizedForceFluctuation =
                                true ∧
                              readout.perturbativeTransitionSumRetained = true ∧
                                readout.equilibriumSpectralSumRetained = true ∧
                                  readout.boltzmannWeightingRetained = true ∧
                                    readout.upwardDownwardBalanceRetained = true ∧
                                      readout.dissipatedPowerQuadraticInPerturbation =
                                          true ∧
                                        readout.positiveFrequencyMeanSquareConvention =
                                            true ∧
                                          readout.zeroPointContributionIncluded = true

/-- The classical limit and applications keep their source qualifications. -/
def PhysicalCallenWeltonClassicalLimitAndApplicationsAt
    (readout : PhysicalNoiseSourceReadout) : Prop :=
  PhysicalCallenWeltonGeneralizedQuantumNoiseAt readout ∧
    readout.branch = .callenWeltonClassicalLimitAndApplications ∧
      readout.classicalGeneralizedMeanSquareForceValue =
          (2 / Real.pi) * readout.boltzmannConstantValue *
            readout.temperatureValue * readout.dissipationValue ∧
        readout.highTemperatureOrLowFrequencyQualified = true ∧
          readout.classicalLimitApproximateNotExact = true ∧
            readout.brownianHighFrequencyQualificationRetained = true ∧
              readout.vacuumRadiationApplicationRetained = true ∧
                readout.wallPressureVarianceValue =
                    2 * readout.volumePressureVarianceValue ∧
                  readout.acousticWallVolumeFactorTwoRetained = true

/-- Callen-Welton's concluding irreversibility picture is interpretive scope. -/
def PhysicalCallenWeltonCoherenceInterpretationAt
    (readout : PhysicalNoiseSourceReadout) : Prop :=
  PhysicalCallenWeltonGeneralizedQuantumNoiseAt readout ∧
    readout.branch = .callenWeltonCoherenceInterpretation ∧
      readout.sourceSystemInitiallyCoherent = true ∧
        readout.fluctuationsDestroySourceCoherence = true ∧
          readout.broadIrreversibilityTheoryCompleted = false ∧
            readout.broadIrreversibilityTheoryFutureWork = true

/-- Kubo's convention is a symmetrized current correlation, not Nyquist's voltage spectrum. -/
def PhysicalKuboSymmetrizedConductivityNoiseAt
    (readout : PhysicalNoiseSourceReadout) : Prop :=
  readout.source = .kubo1957 ∧
    readout.derivation = .responseCorrelationConductivityTheorem ∧
      (readout.branch = .kuboSymmetrizedCurrentCorrelation ∨
        readout.branch = .kuboClassicalLimitAndNyquistSpecialization ∨
          readout.branch = .kuboResponseScopeAndObservationBoundary) ∧
        0 < readout.reducedPlanckConstantValue ∧
          0 < readout.angularFrequencyValue ∧
            readout.symmetricConductivityRealPartValue =
                Real.pi * readout.symmetrizedCurrentCorrelationValue ∧
              readout.symmetrizedCurrentCorrelationConvention = true ∧
                readout.orderedAndSymmetrizedCorrelationsIdentified = false ∧
                  readout.actualJointObservationClaimed = false ∧
                    readout.observationBridgeQualified = true ∧
                      readout.exactConductivityCorrelationTheoremRetained = true ∧
                        readout.quantumOscillatorKernelRetained = true

/-- Kubo's classical, static, sum-rule, and Einstein boundaries stay scoped. -/
def PhysicalKuboClassicalLimitAndScopeAt
    (readout : PhysicalNoiseSourceReadout) : Prop :=
  PhysicalKuboSymmetrizedConductivityNoiseAt readout ∧
    (readout.branch = .kuboClassicalLimitAndNyquistSpecialization ∨
      readout.branch = .kuboResponseScopeAndObservationBoundary) ∧
      readout.classicalCorrelationKernelValue =
          readout.symmetrizedCurrentCorrelationValue ∧
        readout.classicalKernelLimitRecovered = true ∧
          readout.isolatedStaticEqualsIsothermalUnconditionally = false ∧
            readout.reciprocityRequiresTimeReversalSigns = true ∧
              readout.fullFrequencySumRuleRetained = true ∧
                readout.projectedBandInheritsFullSumRule = false ∧
                  readout.simpleEinsteinRelationRetained = true ∧
                    readout.interactingEinsteinRelationIndependent = true

noncomputable def physicalNyquist1928ClassicalVoltageReadout :
    PhysicalNoiseSourceReadout where
  source := .nyquist1928
  derivation := .secondLawFilterAndMatchedTransmissionLine
  branch := .nyquistClassicalOneSidedVoltage
  planckConstantValue := 1
  reducedPlanckConstantValue := 1
  boltzmannConstantValue := 1
  temperatureValue := 1
  ordinaryFrequencyValue := 1
  angularFrequencyValue := 2 * Real.pi
  frequencyIntervalWidthValue := 1
  resistanceValue := 1
  dissipativeImpedanceRealPartValue := 1
  transferAdmittanceMagnitudeSquaredValue := 1
  transferBandwidthValue := 1
  classicalVoltageNoiseSpectrumValue := 4
  measuredCurrentNoiseIntegralValue := 2 / Real.pi
  thermalOscillatorEnergyValue := 0
  zeroPointEnergyValue := 0
  oscillatorMeanEnergyValue := 0
  positiveFrequencyNoiseSpectrumValue := 0
  generalizedMeanSquareForceValue := 0
  classicalGeneralizedMeanSquareForceValue := 0
  dissipationValue := 1
  symmetrizedCurrentCorrelationValue := 1
  orderedCurrentCorrelationValue := 0
  symmetricConductivityRealPartValue := Real.pi
  antisymmetricConductivityImaginaryPartValue := 0
  classicalCorrelationKernelValue := 1
  wallPressureVarianceValue := 2
  volumePressureVarianceValue := 1
  equalTemperatureConductors := true
  secondLawBalanceRetained := true
  nondissipativeFilterSelectsFrequency := true
  frequencyLocalBalanceRetained := true
  matchedTransmissionLineRetained := true
  noReflectionAtLineEnds := true
  transmissionLineModeCountRetained := true
  equipartitionEnergyPerModeRetained := true
  oneSidedPositiveFrequencyConvention := true
  microscopicCarrierDataEnterOnlyThroughResistance := true
  gasReceiverKineticTheoryCalculationCompleted := false
  zeroPointContributionAbsent := true
  planckReplacementExperimentallyIndistinguishableInRange := true
  generalizedForceConjugateToExtensiveCoordinate := false
  zeroAppliedForceEquilibrium := false
  spontaneousGeneralizedForceFluctuation := false
  perturbativeTransitionSumRetained := false
  equilibriumSpectralSumRetained := false
  boltzmannWeightingRetained := false
  upwardDownwardBalanceRetained := false
  dissipatedPowerQuadraticInPerturbation := false
  positiveFrequencyMeanSquareConvention := false
  zeroPointContributionIncluded := false
  highTemperatureOrLowFrequencyQualified := false
  classicalLimitApproximateNotExact := false
  brownianHighFrequencyQualificationRetained := false
  vacuumRadiationApplicationRetained := false
  acousticWallVolumeFactorTwoRetained := false
  sourceSystemInitiallyCoherent := false
  fluctuationsDestroySourceCoherence := false
  broadIrreversibilityTheoryCompleted := false
  broadIrreversibilityTheoryFutureWork := false
  symmetrizedCurrentCorrelationConvention := false
  orderedAndSymmetrizedCorrelationsIdentified := false
  actualJointObservationClaimed := false
  observationBridgeQualified := false
  exactConductivityCorrelationTheoremRetained := false
  quantumOscillatorKernelRetained := false
  classicalKernelLimitRecovered := false
  isolatedStaticEqualsIsothermalUnconditionally := false
  reciprocityRequiresTimeReversalSigns := false
  fullFrequencySumRuleRetained := false
  projectedBandInheritsFullSumRule := false
  simpleEinsteinRelationRetained := false
  interactingEinsteinRelationIndependent := false

noncomputable def physicalNyquist1928PlanckReplacementReadout :=
  { physicalNyquist1928ClassicalVoltageReadout with
    branch := .nyquistPlanckReplacementWithoutZeroPoint
    thermalOscillatorEnergyValue := 1 / (Real.exp 1 - 1) }

noncomputable def physicalNyquist1928CurrentTransferReadout :=
  { physicalNyquist1928ClassicalVoltageReadout with
    branch := .nyquistCurrentTransferAndCarrierScope }

noncomputable def physicalCallenWelton1951QuantumNoiseReadout :=
  { physicalNyquist1928ClassicalVoltageReadout with
    source := .callenWelton1951
    derivation := .transitionAndEquilibriumSpectralSums
    branch := .callenWeltonGeneralizedQuantumForce
    angularFrequencyValue := 1
    oscillatorMeanEnergyValue := 1 / 2 + 1 / (Real.exp 1 - 1)
    zeroPointEnergyValue := 1 / 2
    positiveFrequencyNoiseSpectrumValue :=
      (2 / Real.pi) * (1 / 2 + 1 / (Real.exp 1 - 1))
    generalizedMeanSquareForceValue :=
      (2 / Real.pi) * (1 / 2 + 1 / (Real.exp 1 - 1))
    generalizedForceConjugateToExtensiveCoordinate := true
    zeroAppliedForceEquilibrium := true
    spontaneousGeneralizedForceFluctuation := true
    perturbativeTransitionSumRetained := true
    equilibriumSpectralSumRetained := true
    boltzmannWeightingRetained := true
    upwardDownwardBalanceRetained := true
    dissipatedPowerQuadraticInPerturbation := true
    positiveFrequencyMeanSquareConvention := true
    zeroPointContributionIncluded := true }

noncomputable def physicalCallenWelton1951ClassicalApplicationsReadout :=
  { physicalCallenWelton1951QuantumNoiseReadout with
    branch := .callenWeltonClassicalLimitAndApplications
    classicalGeneralizedMeanSquareForceValue := 2 / Real.pi
    highTemperatureOrLowFrequencyQualified := true
    classicalLimitApproximateNotExact := true
    brownianHighFrequencyQualificationRetained := true
    vacuumRadiationApplicationRetained := true
    acousticWallVolumeFactorTwoRetained := true }

noncomputable def physicalCallenWelton1951CoherenceReadout :=
  { physicalCallenWelton1951QuantumNoiseReadout with
    branch := .callenWeltonCoherenceInterpretation
    sourceSystemInitiallyCoherent := true
    fluctuationsDestroySourceCoherence := true
    broadIrreversibilityTheoryFutureWork := true }

noncomputable def physicalKubo1957SymmetrizedConductivityReadout :=
  { physicalNyquist1928ClassicalVoltageReadout with
    source := .kubo1957
    derivation := .responseCorrelationConductivityTheorem
    branch := .kuboSymmetrizedCurrentCorrelation
    angularFrequencyValue := 1
    symmetrizedCurrentCorrelationConvention := true
    observationBridgeQualified := true
    exactConductivityCorrelationTheoremRetained := true
    quantumOscillatorKernelRetained := true }

noncomputable def physicalKubo1957ClassicalScopeReadout :=
  { physicalKubo1957SymmetrizedConductivityReadout with
    branch := .kuboClassicalLimitAndNyquistSpecialization
    classicalKernelLimitRecovered := true
    reciprocityRequiresTimeReversalSigns := true
    fullFrequencySumRuleRetained := true
    simpleEinsteinRelationRetained := true
    interactingEinsteinRelationIndependent := true }

noncomputable def physicalKubo1957ObservationScopeReadout :=
  { physicalKubo1957ClassicalScopeReadout with
    branch := .kuboResponseScopeAndObservationBoundary }

theorem physical_nyquist_classical_one_sided_voltage_law_is_nonvacuous :
    PhysicalNyquistClassicalVoltageAt
      physicalNyquist1928ClassicalVoltageReadout := by
  norm_num [PhysicalNyquistClassicalVoltageAt,
    physicalNyquist1928ClassicalVoltageReadout]

theorem physical_nyquist_planck_replacement_is_zero_point_free :
    PhysicalNyquistPlanckReplacementAt
      physicalNyquist1928PlanckReplacementReadout := by
  norm_num [PhysicalNyquistPlanckReplacementAt,
    PhysicalNyquistClassicalVoltageAt,
    physicalNyquist1928PlanckReplacementReadout,
    physicalNyquist1928ClassicalVoltageReadout]

theorem physical_nyquist_current_transfer_and_carrier_scope_are_nonvacuous :
    PhysicalNyquistCurrentTransferAndCarrierScopeAt
      physicalNyquist1928CurrentTransferReadout := by
  norm_num [PhysicalNyquistCurrentTransferAndCarrierScopeAt,
    PhysicalNyquistClassicalVoltageAt,
    physicalNyquist1928CurrentTransferReadout,
    physicalNyquist1928ClassicalVoltageReadout]

theorem physical_callen_welton_quantum_force_noise_and_half_quantum_are_nonvacuous :
    PhysicalCallenWeltonGeneralizedQuantumNoiseAt
      physicalCallenWelton1951QuantumNoiseReadout := by
  norm_num [PhysicalCallenWeltonGeneralizedQuantumNoiseAt,
    physicalCallenWelton1951QuantumNoiseReadout,
    physicalNyquist1928ClassicalVoltageReadout]

theorem physical_callen_welton_classical_limit_and_applications_are_scoped :
    PhysicalCallenWeltonClassicalLimitAndApplicationsAt
      physicalCallenWelton1951ClassicalApplicationsReadout := by
  norm_num [PhysicalCallenWeltonClassicalLimitAndApplicationsAt,
    PhysicalCallenWeltonGeneralizedQuantumNoiseAt,
    physicalCallenWelton1951ClassicalApplicationsReadout,
    physicalCallenWelton1951QuantumNoiseReadout,
    physicalNyquist1928ClassicalVoltageReadout]

theorem physical_callen_welton_coherence_interpretation_remains_future_scoped :
    PhysicalCallenWeltonCoherenceInterpretationAt
      physicalCallenWelton1951CoherenceReadout := by
  norm_num [PhysicalCallenWeltonCoherenceInterpretationAt,
    PhysicalCallenWeltonGeneralizedQuantumNoiseAt,
    physicalCallenWelton1951CoherenceReadout,
    physicalCallenWelton1951QuantumNoiseReadout,
    physicalNyquist1928ClassicalVoltageReadout]

theorem physical_kubo_symmetrized_current_correlation_is_nonvacuous :
    PhysicalKuboSymmetrizedConductivityNoiseAt
      physicalKubo1957SymmetrizedConductivityReadout := by
  norm_num [PhysicalKuboSymmetrizedConductivityNoiseAt,
    physicalKubo1957SymmetrizedConductivityReadout,
    physicalNyquist1928ClassicalVoltageReadout]

theorem physical_kubo_classical_limit_and_scope_are_nonvacuous :
    PhysicalKuboClassicalLimitAndScopeAt
      physicalKubo1957ClassicalScopeReadout := by
  norm_num [PhysicalKuboClassicalLimitAndScopeAt,
    PhysicalKuboSymmetrizedConductivityNoiseAt,
    physicalKubo1957ClassicalScopeReadout,
    physicalKubo1957SymmetrizedConductivityReadout,
    physicalNyquist1928ClassicalVoltageReadout]

noncomputable def physicalNyquistWrongClassicalVoltageSpectrumControl :=
  { physicalNyquist1928ClassicalVoltageReadout with
    classicalVoltageNoiseSpectrumValue := 0 }

noncomputable def physicalNyquistMissingSecondLawBalanceControl :=
  { physicalNyquist1928ClassicalVoltageReadout with
    secondLawBalanceRetained := false }

noncomputable def physicalNyquistMissingFrequencyFilterControl :=
  { physicalNyquist1928ClassicalVoltageReadout with
    nondissipativeFilterSelectsFrequency := false }

noncomputable def physicalNyquistUnmatchedTransmissionLineControl :=
  { physicalNyquist1928ClassicalVoltageReadout with
    matchedTransmissionLineRetained := false }

noncomputable def physicalNyquistTwoSidedConventionControl :=
  { physicalNyquist1928ClassicalVoltageReadout with
    oneSidedPositiveFrequencyConvention := false }

noncomputable def physicalNyquistWrongPlanckEnergyControl :=
  { physicalNyquist1928PlanckReplacementReadout with
    thermalOscillatorEnergyValue := 0 }

noncomputable def physicalNyquistHalfQuantumControl :=
  { physicalNyquist1928PlanckReplacementReadout with
    zeroPointEnergyValue := 1 / 2
    zeroPointContributionAbsent := false }

noncomputable def physicalNyquistExplicitMicroscopicCarrierControl :=
  { physicalNyquist1928CurrentTransferReadout with
    microscopicCarrierDataEnterOnlyThroughResistance := false }

noncomputable def physicalNyquistClaimedGasKineticCalculationControl :=
  { physicalNyquist1928CurrentTransferReadout with
    gasReceiverKineticTheoryCalculationCompleted := true }

noncomputable def physicalCallenWeltonMissingExtensiveConjugacyControl :=
  { physicalCallenWelton1951QuantumNoiseReadout with
    generalizedForceConjugateToExtensiveCoordinate := false }

noncomputable def physicalCallenWeltonAppliedForceControl :=
  { physicalCallenWelton1951QuantumNoiseReadout with
    zeroAppliedForceEquilibrium := false }

noncomputable def physicalCallenWeltonMissingTransitionSumControl :=
  { physicalCallenWelton1951QuantumNoiseReadout with
    perturbativeTransitionSumRetained := false }

noncomputable def physicalCallenWeltonMissingEquilibriumSumControl :=
  { physicalCallenWelton1951QuantumNoiseReadout with
    equilibriumSpectralSumRetained := false }

noncomputable def physicalCallenWeltonMissingDetailedBalanceControl :=
  { physicalCallenWelton1951QuantumNoiseReadout with
    upwardDownwardBalanceRetained := false }

noncomputable def physicalCallenWeltonNonquadraticDissipationControl :=
  { physicalCallenWelton1951QuantumNoiseReadout with
    dissipatedPowerQuadraticInPerturbation := false }

noncomputable def physicalCallenWeltonMissingHalfQuantumControl :=
  { physicalCallenWelton1951QuantumNoiseReadout with
    zeroPointContributionIncluded := false }

noncomputable def physicalCallenWeltonUnqualifiedClassicalLimitControl :=
  { physicalCallenWelton1951ClassicalApplicationsReadout with
    highTemperatureOrLowFrequencyQualified := false }

noncomputable def physicalCallenWeltonExactClassicalLimitControl :=
  { physicalCallenWelton1951ClassicalApplicationsReadout with
    classicalLimitApproximateNotExact := false }

noncomputable def physicalCallenWeltonWrongAcousticFactorControl :=
  { physicalCallenWelton1951ClassicalApplicationsReadout with
    wallPressureVarianceValue := 1 }

noncomputable def physicalCallenWeltonMissingApplicationScopeControl :=
  { physicalCallenWelton1951ClassicalApplicationsReadout with
    brownianHighFrequencyQualificationRetained := false }

noncomputable def physicalCallenWeltonClaimedCompletedIrreversibilityTheoryControl :=
  { physicalCallenWelton1951CoherenceReadout with
    broadIrreversibilityTheoryCompleted := true }

noncomputable def physicalCallenWeltonMissingFutureWorkScopeControl :=
  { physicalCallenWelton1951CoherenceReadout with
    broadIrreversibilityTheoryFutureWork := false }

noncomputable def physicalCallenWeltonMissingCoherenceLossControl :=
  { physicalCallenWelton1951CoherenceReadout with
    fluctuationsDestroySourceCoherence := false }

noncomputable def physicalKuboWrongConductivityCorrelationControl :=
  { physicalKubo1957SymmetrizedConductivityReadout with
    symmetricConductivityRealPartValue := 0 }

noncomputable def physicalKuboOrderedEqualsSymmetrizedControl :=
  { physicalKubo1957SymmetrizedConductivityReadout with
    orderedAndSymmetrizedCorrelationsIdentified := true }

noncomputable def physicalKuboJointObservationControl :=
  { physicalKubo1957SymmetrizedConductivityReadout with
    actualJointObservationClaimed := true }

noncomputable def physicalKuboMissingObservationQualificationControl :=
  { physicalKubo1957SymmetrizedConductivityReadout with
    observationBridgeQualified := false }

noncomputable def physicalKuboMissingQuantumKernelControl :=
  { physicalKubo1957SymmetrizedConductivityReadout with
    quantumOscillatorKernelRetained := false }

noncomputable def physicalKuboMissingClassicalRecoveryControl :=
  { physicalKubo1957ClassicalScopeReadout with
    classicalKernelLimitRecovered := false }

noncomputable def physicalKuboStaticIsothermalCollapseControl :=
  { physicalKubo1957ClassicalScopeReadout with
    isolatedStaticEqualsIsothermalUnconditionally := true }

noncomputable def physicalKuboUnqualifiedReciprocityControl :=
  { physicalKubo1957ClassicalScopeReadout with
    reciprocityRequiresTimeReversalSigns := false }

noncomputable def physicalKuboProjectedBandSumRuleControl :=
  { physicalKubo1957ClassicalScopeReadout with
    projectedBandInheritsFullSumRule := true }

noncomputable def physicalKuboCollapsedEinsteinRelationsControl :=
  { physicalKubo1957ClassicalScopeReadout with
    interactingEinsteinRelationIndependent := false }

theorem nyquist_classical_balance_line_modes_and_convention_are_independent :
    PhysicalNyquistClassicalVoltageAt
        physicalNyquist1928ClassicalVoltageReadout ∧
      ¬PhysicalNyquistClassicalVoltageAt
          physicalNyquistWrongClassicalVoltageSpectrumControl ∧
        ¬PhysicalNyquistClassicalVoltageAt
            physicalNyquistMissingSecondLawBalanceControl ∧
          ¬PhysicalNyquistClassicalVoltageAt
              physicalNyquistMissingFrequencyFilterControl ∧
            ¬PhysicalNyquistClassicalVoltageAt
                physicalNyquistUnmatchedTransmissionLineControl ∧
              ¬PhysicalNyquistClassicalVoltageAt
                physicalNyquistTwoSidedConventionControl := by
  refine ⟨physical_nyquist_classical_one_sided_voltage_law_is_nonvacuous,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalNyquistClassicalVoltageAt,
      physicalNyquistWrongClassicalVoltageSpectrumControl,
      physicalNyquistMissingSecondLawBalanceControl,
      physicalNyquistMissingFrequencyFilterControl,
      physicalNyquistUnmatchedTransmissionLineControl,
      physicalNyquistTwoSidedConventionControl,
      physicalNyquist1928ClassicalVoltageReadout]

theorem nyquist_planck_replacement_current_transfer_and_carrier_scope_are_independent :
    PhysicalNyquistPlanckReplacementAt
        physicalNyquist1928PlanckReplacementReadout ∧
      PhysicalNyquistCurrentTransferAndCarrierScopeAt
          physicalNyquist1928CurrentTransferReadout ∧
        ¬PhysicalNyquistPlanckReplacementAt
            physicalNyquistWrongPlanckEnergyControl ∧
          ¬PhysicalNyquistPlanckReplacementAt
              physicalNyquistHalfQuantumControl ∧
            ¬PhysicalNyquistCurrentTransferAndCarrierScopeAt
                physicalNyquistExplicitMicroscopicCarrierControl ∧
              ¬PhysicalNyquistCurrentTransferAndCarrierScopeAt
                physicalNyquistClaimedGasKineticCalculationControl := by
  refine ⟨physical_nyquist_planck_replacement_is_zero_point_free,
    physical_nyquist_current_transfer_and_carrier_scope_are_nonvacuous,
    ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalNyquistPlanckReplacementAt,
      PhysicalNyquistCurrentTransferAndCarrierScopeAt,
      PhysicalNyquistClassicalVoltageAt,
      physicalNyquistWrongPlanckEnergyControl,
      physicalNyquistHalfQuantumControl,
      physicalNyquistExplicitMicroscopicCarrierControl,
      physicalNyquistClaimedGasKineticCalculationControl,
      physicalNyquist1928PlanckReplacementReadout,
      physicalNyquist1928CurrentTransferReadout,
      physicalNyquist1928ClassicalVoltageReadout]
  all_goals
    have exponentialPositive : 0 < Real.exp 1 - 1 := by
      have : 1 < Real.exp 1 := (Real.one_lt_exp_iff).2 (by norm_num)
      linarith
    exact (ne_of_gt exponentialPositive).symm

theorem callen_welton_quantum_sums_zero_point_and_classical_scope_are_independent :
    PhysicalCallenWeltonGeneralizedQuantumNoiseAt
        physicalCallenWelton1951QuantumNoiseReadout ∧
      PhysicalCallenWeltonClassicalLimitAndApplicationsAt
          physicalCallenWelton1951ClassicalApplicationsReadout ∧
        ¬PhysicalCallenWeltonGeneralizedQuantumNoiseAt
            physicalCallenWeltonMissingExtensiveConjugacyControl ∧
          ¬PhysicalCallenWeltonGeneralizedQuantumNoiseAt
              physicalCallenWeltonAppliedForceControl ∧
            ¬PhysicalCallenWeltonGeneralizedQuantumNoiseAt
                physicalCallenWeltonMissingTransitionSumControl ∧
              ¬PhysicalCallenWeltonGeneralizedQuantumNoiseAt
                  physicalCallenWeltonMissingEquilibriumSumControl ∧
                ¬PhysicalCallenWeltonGeneralizedQuantumNoiseAt
                    physicalCallenWeltonMissingDetailedBalanceControl ∧
                  ¬PhysicalCallenWeltonGeneralizedQuantumNoiseAt
                      physicalCallenWeltonNonquadraticDissipationControl ∧
                    ¬PhysicalCallenWeltonGeneralizedQuantumNoiseAt
                        physicalCallenWeltonMissingHalfQuantumControl ∧
                      ¬PhysicalCallenWeltonClassicalLimitAndApplicationsAt
                          physicalCallenWeltonUnqualifiedClassicalLimitControl ∧
                        ¬PhysicalCallenWeltonClassicalLimitAndApplicationsAt
                            physicalCallenWeltonExactClassicalLimitControl ∧
                          ¬PhysicalCallenWeltonClassicalLimitAndApplicationsAt
                              physicalCallenWeltonWrongAcousticFactorControl ∧
                            ¬PhysicalCallenWeltonClassicalLimitAndApplicationsAt
                              physicalCallenWeltonMissingApplicationScopeControl := by
  refine ⟨physical_callen_welton_quantum_force_noise_and_half_quantum_are_nonvacuous,
    physical_callen_welton_classical_limit_and_applications_are_scoped,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalCallenWeltonClassicalLimitAndApplicationsAt,
      PhysicalCallenWeltonGeneralizedQuantumNoiseAt,
      physicalCallenWeltonMissingExtensiveConjugacyControl,
      physicalCallenWeltonAppliedForceControl,
      physicalCallenWeltonMissingTransitionSumControl,
      physicalCallenWeltonMissingEquilibriumSumControl,
      physicalCallenWeltonMissingDetailedBalanceControl,
      physicalCallenWeltonNonquadraticDissipationControl,
      physicalCallenWeltonMissingHalfQuantumControl,
      physicalCallenWeltonUnqualifiedClassicalLimitControl,
      physicalCallenWeltonExactClassicalLimitControl,
      physicalCallenWeltonWrongAcousticFactorControl,
      physicalCallenWeltonMissingApplicationScopeControl,
      physicalCallenWelton1951ClassicalApplicationsReadout,
      physicalCallenWelton1951QuantumNoiseReadout,
      physicalNyquist1928ClassicalVoltageReadout]

theorem callen_welton_coherence_interpretation_and_future_theory_scope_are_independent :
    PhysicalCallenWeltonCoherenceInterpretationAt
        physicalCallenWelton1951CoherenceReadout ∧
      ¬PhysicalCallenWeltonCoherenceInterpretationAt
          physicalCallenWeltonClaimedCompletedIrreversibilityTheoryControl ∧
        ¬PhysicalCallenWeltonCoherenceInterpretationAt
            physicalCallenWeltonMissingFutureWorkScopeControl ∧
          ¬PhysicalCallenWeltonCoherenceInterpretationAt
            physicalCallenWeltonMissingCoherenceLossControl := by
  refine ⟨physical_callen_welton_coherence_interpretation_remains_future_scoped,
    ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalCallenWeltonCoherenceInterpretationAt,
      PhysicalCallenWeltonGeneralizedQuantumNoiseAt,
      physicalCallenWeltonClaimedCompletedIrreversibilityTheoryControl,
      physicalCallenWeltonMissingFutureWorkScopeControl,
      physicalCallenWeltonMissingCoherenceLossControl,
      physicalCallenWelton1951CoherenceReadout,
      physicalCallenWelton1951QuantumNoiseReadout,
      physicalNyquist1928ClassicalVoltageReadout]

theorem kubo_symmetrized_correlation_observation_and_response_scope_are_independent :
    PhysicalKuboSymmetrizedConductivityNoiseAt
        physicalKubo1957SymmetrizedConductivityReadout ∧
      PhysicalKuboClassicalLimitAndScopeAt
          physicalKubo1957ClassicalScopeReadout ∧
        ¬PhysicalKuboSymmetrizedConductivityNoiseAt
            physicalKuboWrongConductivityCorrelationControl ∧
          ¬PhysicalKuboSymmetrizedConductivityNoiseAt
              physicalKuboOrderedEqualsSymmetrizedControl ∧
            ¬PhysicalKuboSymmetrizedConductivityNoiseAt
                physicalKuboJointObservationControl ∧
              ¬PhysicalKuboSymmetrizedConductivityNoiseAt
                  physicalKuboMissingObservationQualificationControl ∧
                ¬PhysicalKuboSymmetrizedConductivityNoiseAt
                    physicalKuboMissingQuantumKernelControl ∧
                  ¬PhysicalKuboClassicalLimitAndScopeAt
                      physicalKuboMissingClassicalRecoveryControl ∧
                    ¬PhysicalKuboClassicalLimitAndScopeAt
                        physicalKuboStaticIsothermalCollapseControl ∧
                      ¬PhysicalKuboClassicalLimitAndScopeAt
                          physicalKuboUnqualifiedReciprocityControl ∧
                        ¬PhysicalKuboClassicalLimitAndScopeAt
                            physicalKuboProjectedBandSumRuleControl ∧
                          ¬PhysicalKuboClassicalLimitAndScopeAt
                            physicalKuboCollapsedEinsteinRelationsControl := by
  refine ⟨physical_kubo_symmetrized_current_correlation_is_nonvacuous,
    physical_kubo_classical_limit_and_scope_are_nonvacuous,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalKuboClassicalLimitAndScopeAt,
      PhysicalKuboSymmetrizedConductivityNoiseAt,
      physicalKuboWrongConductivityCorrelationControl,
      physicalKuboOrderedEqualsSymmetrizedControl,
      physicalKuboJointObservationControl,
      physicalKuboMissingObservationQualificationControl,
      physicalKuboMissingQuantumKernelControl,
      physicalKuboMissingClassicalRecoveryControl,
      physicalKuboStaticIsothermalCollapseControl,
      physicalKuboUnqualifiedReciprocityControl,
      physicalKuboProjectedBandSumRuleControl,
      physicalKuboCollapsedEinsteinRelationsControl,
      physicalKubo1957ClassicalScopeReadout,
      physicalKubo1957SymmetrizedConductivityReadout,
      physicalNyquist1928ClassicalVoltageReadout]
  all_goals
    exact Real.pi_ne_zero.symm

def physicalNoiseScopePossibility :
    PossibilityStatusContext PhysicalNoiseScopeClaim PhysicalNoiseSource where
  consideredPossibleAt := fun claim source =>
    (source = .nyquist1928 ∧
      (claim = .nyquistPlanckReplacementIncludesHalfQuantum ∨
        claim = .nyquistMicroscopicCarrierDataEnterExplicitly ∨
        claim = .nyquistGasReceiverKineticTheoryCalculationCompleted)) ∨
      (source = .callenWelton1951 ∧
        (claim = .callenWeltonClassicalLimitExactAtAllFrequencies ∨
          claim = .callenWeltonVacuumTermIsThermalOnly ∨
          claim = .callenWeltonGeneralIrreversibilityTheoryCompleted)) ∨
        (source = .kubo1957 ∧
          (claim = .kuboSymmetrizedCorrelationIsJointObservedCorrelation ∨
            claim = .kuboIsolatedStaticEqualsIsothermalUnconditionally ∨
            claim = .kuboProjectedBandInheritsFullSumRule ∨
            claim = .kuboSimpleEinsteinRelationDeterminesInteractingRelation))

def physicalNoiseScopeEstablishment :
    EstablishmentStatusContext PhysicalNoiseScopeClaim PhysicalNoiseSource where
  establishedAt := fun claim _ =>
    claim = .sourceQualifiedEquilibriumNoiseDissipation

theorem noise_source_overclaims_remain_epistemically_open :
    physicalNoiseScopePossibility.TentativeAt
        physicalNoiseScopeEstablishment
          .nyquistPlanckReplacementIncludesHalfQuantum .nyquist1928 ∧
      physicalNoiseScopePossibility.TentativeAt
          physicalNoiseScopeEstablishment
            .nyquistMicroscopicCarrierDataEnterExplicitly .nyquist1928 ∧
        physicalNoiseScopePossibility.TentativeAt
            physicalNoiseScopeEstablishment
              .nyquistGasReceiverKineticTheoryCalculationCompleted .nyquist1928 ∧
          physicalNoiseScopePossibility.TentativeAt
              physicalNoiseScopeEstablishment
                .callenWeltonClassicalLimitExactAtAllFrequencies
                  .callenWelton1951 ∧
            physicalNoiseScopePossibility.TentativeAt
                physicalNoiseScopeEstablishment
                  .callenWeltonVacuumTermIsThermalOnly .callenWelton1951 ∧
              physicalNoiseScopePossibility.TentativeAt
                  physicalNoiseScopeEstablishment
                    .callenWeltonGeneralIrreversibilityTheoryCompleted
                      .callenWelton1951 ∧
                physicalNoiseScopePossibility.TentativeAt
                    physicalNoiseScopeEstablishment
                      .kuboSymmetrizedCorrelationIsJointObservedCorrelation
                        .kubo1957 ∧
                  physicalNoiseScopePossibility.TentativeAt
                      physicalNoiseScopeEstablishment
                        .kuboIsolatedStaticEqualsIsothermalUnconditionally
                          .kubo1957 ∧
                    physicalNoiseScopePossibility.TentativeAt
                        physicalNoiseScopeEstablishment
                          .kuboProjectedBandInheritsFullSumRule .kubo1957 ∧
                      physicalNoiseScopePossibility.TentativeAt
                          physicalNoiseScopeEstablishment
                            .kuboSimpleEinsteinRelationDeterminesInteractingRelation
                              .kubo1957 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalNoiseScopePossibility, physicalNoiseScopeEstablishment]

theorem noise_sources_distinguish_nyquist_circuit_callen_welton_quantum_force_and_kubo_symmetrized_correlation :
    PhysicalNyquistPlanckReplacementAt
        physicalNyquist1928PlanckReplacementReadout ∧
      PhysicalNyquistCurrentTransferAndCarrierScopeAt
          physicalNyquist1928CurrentTransferReadout ∧
        PhysicalCallenWeltonClassicalLimitAndApplicationsAt
            physicalCallenWelton1951ClassicalApplicationsReadout ∧
          PhysicalCallenWeltonCoherenceInterpretationAt
              physicalCallenWelton1951CoherenceReadout ∧
            PhysicalKuboClassicalLimitAndScopeAt
                physicalKubo1957ClassicalScopeReadout ∧
              physicalNyquist1928PlanckReplacementReadout.source ≠
                  physicalCallenWelton1951QuantumNoiseReadout.source ∧
                physicalCallenWelton1951QuantumNoiseReadout.source ≠
                    physicalKubo1957SymmetrizedConductivityReadout.source ∧
                  physicalNyquist1928PlanckReplacementReadout.zeroPointEnergyValue =
                      0 ∧
                    0 < physicalCallenWelton1951QuantumNoiseReadout.zeroPointEnergyValue ∧
                      ¬PhysicalNyquistPlanckReplacementAt
                          physicalNyquistHalfQuantumControl ∧
                        ¬PhysicalCallenWeltonClassicalLimitAndApplicationsAt
                            physicalCallenWeltonExactClassicalLimitControl ∧
                          ¬PhysicalCallenWeltonCoherenceInterpretationAt
                              physicalCallenWeltonClaimedCompletedIrreversibilityTheoryControl ∧
                            ¬PhysicalKuboSymmetrizedConductivityNoiseAt
                                physicalKuboOrderedEqualsSymmetrizedControl ∧
                              ¬PhysicalKuboSymmetrizedConductivityNoiseAt
                                  physicalKuboJointObservationControl ∧
                                ¬PhysicalKuboClassicalLimitAndScopeAt
                                  physicalKuboProjectedBandSumRuleControl := by
  obtain ⟨planck, current, _wrongEnergy, noHalf, _carrier, _gas⟩ :=
    nyquist_planck_replacement_current_transfer_and_carrier_scope_are_independent
  obtain ⟨_quantum, applications, _conjugacy, _applied, _transition,
      _equilibrium, _balance, _quadratic, _half, _qualified,
      noExactClassical, _factor, _application⟩ :=
    callen_welton_quantum_sums_zero_point_and_classical_scope_are_independent
  obtain ⟨coherence, noCompleted, _future, _loss⟩ :=
    callen_welton_coherence_interpretation_and_future_theory_scope_are_independent
  obtain ⟨_symmetrized, kubo, _wrong, noOrdered, noJoint, _observation,
      _kernel, _recovery, _static, _reciprocity, noProjected,
      _einstein⟩ :=
    kubo_symmetrized_correlation_observation_and_response_scope_are_independent
  refine ⟨planck, current, applications, coherence, kubo, ?_, ?_, rfl,
    ?_, noHalf, noExactClassical, noCompleted, noOrdered, noJoint,
    noProjected⟩
  · simp [physicalNyquist1928PlanckReplacementReadout,
      physicalNyquist1928ClassicalVoltageReadout,
      physicalCallenWelton1951QuantumNoiseReadout]
  · simp [physicalCallenWelton1951QuantumNoiseReadout,
      physicalNyquist1928ClassicalVoltageReadout,
      physicalKubo1957SymmetrizedConductivityReadout]
  · norm_num [physicalCallenWelton1951QuantumNoiseReadout,
      physicalNyquist1928ClassicalVoltageReadout]

end Countermodels

end EquilibriumNoiseDissipationContext

/-!
The response-to-noise handoff is optional. Nyquist's transmission-line
argument and Callen-Welton's spectral-sum argument do not thereby acquire
Kubo's causal-kernel and correlation-admittance premises.
-/

/--
Two independently selected calculations can use different physical systems,
forces, coefficient types, and frequency arguments. Their compatibility must
be established by explicit relations rather than by identifying those data.
-/
structure LinearResponseNoiseDissipationHandoff
    (ResponseSystem : Type uResponseSystem)
    (ResponseRegime : Type uResponseRegime)
    (ResponseTemperature : Type uResponseTemperature)
    (ResponseProtocol : Type uResponseProtocol)
    (ResponseForce : Type uResponseForce)
    (ResponseFlux : Type uResponseFlux)
    (ResponseKernelArgument : Type uResponseKernelArgument)
    (ResponseKernelValue : Type uResponseKernelValue)
    (ResponseTransportValue : Type uResponseTransportValue)
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Frequency : Type uFrequency)
    (Force : Type uForce) (DissipationValue : Type uDissipationValue)
    (NoiseValue : Type uNoiseValue) where
  responseModel :
    LinearResponseTransportCalculationModel
      ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
        ResponseForce ResponseFlux ResponseKernelArgument
          ResponseKernelValue ResponseTransportValue
  noiseModel :
    EquilibriumNoiseDissipationCalculationModel
      System Regime Temperature Frequency Force DissipationValue NoiseValue
  responseSystemSupportsNoiseSystemAt : ResponseSystem -> System -> Prop
  responseRegimeSupportsNoiseRegimeAt : ResponseRegime -> Regime -> Prop
  responseTemperatureMatchesNoiseTemperatureAt :
    ResponseTemperature -> Temperature -> Prop
  responseForceSupportsNoiseForceAt : ResponseForce -> Force -> Prop
  responseFluxGeneratesNoiseAt : ResponseFlux -> System -> Force -> Prop
  kernelArgumentForFrequency : Frequency -> ResponseKernelArgument
  kernelFrequencyCompatibleAt : ResponseKernelArgument -> Frequency -> Prop
  responseTransportSupportsDissipationAt :
    ResponseTransportValue -> DissipationValue ->
      ResponseSystem -> System -> Frequency -> Prop
  selectedNoiseConventionCompatibleAt :
    NoiseValue -> System -> Force -> Frequency -> Prop

namespace LinearResponseNoiseDissipationHandoff

variable
  {ResponseSystem : Type uResponseSystem}
  {ResponseRegime : Type uResponseRegime}
  {ResponseTemperature : Type uResponseTemperature}
  {ResponseProtocol : Type uResponseProtocol}
  {ResponseForce : Type uResponseForce}
  {ResponseFlux : Type uResponseFlux}
  {ResponseKernelArgument : Type uResponseKernelArgument}
  {ResponseKernelValue : Type uResponseKernelValue}
  {ResponseTransportValue : Type uResponseTransportValue}
  {System : Type uSystem}
  {Regime : Type uRegime}
  {Temperature : Type uTemperature}
  {Frequency : Type uFrequency}
  {Force : Type uForce}
  {DissipationValue : Type uDissipationValue}
  {NoiseValue : Type uNoiseValue}

/--
Every selected noise frequency receives its own compatible response kernel,
transport-to-dissipation relation, and noise-convention witness. The response
system, regime, bath temperature, force, and flux are separately aligned.
-/
def SelectedResponseNoiseDissipationCompatibilityAt
    (handoff :
      LinearResponseNoiseDissipationHandoff
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue
              System Regime Temperature Frequency Force
                DissipationValue NoiseValue) : Prop :=
  handoff.responseSystemSupportsNoiseSystemAt
      handoff.responseModel.system handoff.noiseModel.system /\
    handoff.responseRegimeSupportsNoiseRegimeAt
        handoff.responseModel.regime handoff.noiseModel.regime /\
      handoff.responseTemperatureMatchesNoiseTemperatureAt
          handoff.responseModel.temperature handoff.noiseModel.temperature /\
        handoff.responseForceSupportsNoiseForceAt
            handoff.responseModel.force handoff.noiseModel.force /\
          handoff.responseFluxGeneratesNoiseAt
              handoff.responseModel.flux handoff.noiseModel.system
                handoff.noiseModel.force /\
            forall frequency,
              handoff.noiseModel.selectedFrequencySector frequency ->
                handoff.responseModel.selectedKernelSector
                    (handoff.kernelArgumentForFrequency frequency) /\
                  handoff.kernelFrequencyCompatibleAt
                      (handoff.kernelArgumentForFrequency frequency)
                        frequency /\
                    handoff.responseTransportSupportsDissipationAt
                        (handoff.responseModel.transportValueAt
                          handoff.responseModel.system
                            handoff.responseModel.flux
                              handoff.responseModel.force)
                        (handoff.noiseModel.dissipationValueAt
                          handoff.noiseModel.system frequency)
                        handoff.responseModel.system handoff.noiseModel.system
                          frequency /\
                      handoff.selectedNoiseConventionCompatibleAt
                        (handoff.noiseModel.noiseValueAt
                          handoff.noiseModel.system handoff.noiseModel.force
                            frequency)
                        handoff.noiseModel.system handoff.noiseModel.force
                          frequency

/-- Both completed physical routes and their compatibility are independent. -/
def NonvacuousResponseGroundedNoiseDissipationAt
    (handoff :
      LinearResponseNoiseDissipationHandoff
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue
              System Regime Temperature Frequency Force
                DissipationValue NoiseValue) : Prop :=
  handoff.responseModel.NonvacuousLinearResponseTransportAt /\
    handoff.noiseModel.NonvacuousEquilibriumNoiseDissipationAt /\
      handoff.SelectedResponseNoiseDissipationCompatibilityAt

/--
The response derivation, fluctuation-dissipation derivation, and argument
joining their selected calculations remain three separately realized inputs.
-/
def SourceSensitiveResponseNoiseDissipationHandoffAt
    (handoff :
      LinearResponseNoiseDissipationHandoff
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue
              System Regime Temperature Frequency Force
                DissipationValue NoiseValue)
    (responseContext :
      LinearResponseTransportContext
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue)
    (noiseContext :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {ResponseDerivation NoiseDerivation HandoffDerivation : Type uDerivation}
    (responseSourceDerivation : ResponseDerivation)
    (responseDerivationObtains : ResponseDerivation -> Prop)
    (noiseSourceDerivation : NoiseDerivation)
    (noiseDerivationObtains : NoiseDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  responseContext.SelectedLinearResponseTransportSemanticsAt
      handoff.responseModel /\
    noiseContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        handoff.noiseModel /\
      handoff.SelectedResponseNoiseDissipationCompatibilityAt /\
        responseContext.DirectSourceStructuralLinearResponseTransportExplanationAt
            handoff.responseModel responseSourceDerivation
              responseDerivationObtains /\
          noiseContext.DirectSourceStructuralNoiseDissipationExplanationAt
              handoff.noiseModel noiseSourceDerivation
                noiseDerivationObtains /\
            handoffDerivationObtains handoffSourceDerivation

/-- The physical endpoints and all independent source arguments coexist. -/
def SourceSensitiveResponseGroundedNoiseDissipationAt
    (handoff :
      LinearResponseNoiseDissipationHandoff
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue
              System Regime Temperature Frequency Force
                DissipationValue NoiseValue)
    (responseContext :
      LinearResponseTransportContext
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue)
    (noiseContext :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {ResponseDerivation NoiseDerivation HandoffDerivation : Type uDerivation}
    (responseSourceDerivation : ResponseDerivation)
    (responseDerivationObtains : ResponseDerivation -> Prop)
    (noiseSourceDerivation : NoiseDerivation)
    (noiseDerivationObtains : NoiseDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  handoff.NonvacuousResponseGroundedNoiseDissipationAt /\
    handoff.SourceSensitiveResponseNoiseDissipationHandoffAt
      responseContext noiseContext
        responseSourceDerivation responseDerivationObtains
          noiseSourceDerivation noiseDerivationObtains
            handoffSourceDerivation handoffDerivationObtains

/-- Neither completed child route supplies the compatibility argument. -/
theorem response_noise_handoff_and_calculations_realize_nonvacuous_composition
    (handoff :
      LinearResponseNoiseDissipationHandoff
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue
              System Regime Temperature Frequency Force
                DissipationValue NoiseValue)
    (response : handoff.responseModel.NonvacuousLinearResponseTransportAt)
    (noise : handoff.noiseModel.NonvacuousEquilibriumNoiseDissipationAt)
    (compatibility : handoff.SelectedResponseNoiseDissipationCompatibilityAt) :
    handoff.NonvacuousResponseGroundedNoiseDissipationAt :=
  ⟨response, noise, compatibility⟩

/-- The joined result retains both actual endpoints and their alignment. -/
theorem composed_noise_retains_causal_response_transport_and_frequency_convention
    (handoff :
      LinearResponseNoiseDissipationHandoff
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue
              System Regime Temperature Frequency Force
                DissipationValue NoiseValue)
    (composed : handoff.NonvacuousResponseGroundedNoiseDissipationAt) :
    handoff.responseModel.CausalResponse /\
      handoff.responseModel.TransportReadout /\
        handoff.noiseModel.NoiseConventionReadout /\
          handoff.SelectedResponseNoiseDissipationCompatibilityAt :=
  ⟨composed.1.2.2.2.2.1,
    composed.1.2.2.2.2.2.2,
    composed.2.1.2.2.2.2.2.2.1,
    composed.2.2⟩

/-- All three source arguments are required to join the explanations. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_response_noise_handoff
    (handoff :
      LinearResponseNoiseDissipationHandoff
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue
              System Regime Temperature Frequency Force
                DissipationValue NoiseValue)
    (responseContext :
      LinearResponseTransportContext
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue)
    (noiseContext :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {ResponseDerivation NoiseDerivation HandoffDerivation : Type uDerivation}
    (responseSourceDerivation : ResponseDerivation)
    (responseDerivationObtains : ResponseDerivation -> Prop)
    (noiseSourceDerivation : NoiseDerivation)
    (noiseDerivationObtains : NoiseDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (responseSelected :
      responseContext.SelectedLinearResponseTransportSemanticsAt
        handoff.responseModel)
    (noiseSelected :
      noiseContext.SelectedEquilibriumNoiseDissipationSemanticsAt
        handoff.noiseModel)
    (compatibility : handoff.SelectedResponseNoiseDissipationCompatibilityAt)
    (responseExplanation :
      responseContext.DirectSourceStructuralLinearResponseTransportExplanationAt
        handoff.responseModel responseSourceDerivation
          responseDerivationObtains)
    (noiseExplanation :
      noiseContext.DirectSourceStructuralNoiseDissipationExplanationAt
        handoff.noiseModel noiseSourceDerivation noiseDerivationObtains)
    (handoffSourceRealized : handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveResponseNoiseDissipationHandoffAt
      responseContext noiseContext
        responseSourceDerivation responseDerivationObtains
          noiseSourceDerivation noiseDerivationObtains
            handoffSourceDerivation handoffDerivationObtains :=
  ⟨responseSelected, noiseSelected, compatibility, responseExplanation,
    noiseExplanation, handoffSourceRealized⟩

/-- A completed source-sensitive handoff exposes the response derivation. -/
theorem source_sensitive_response_noise_handoff_exposes_response_derivation
    (handoff :
      LinearResponseNoiseDissipationHandoff
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue
              System Regime Temperature Frequency Force
                DissipationValue NoiseValue)
    (responseContext :
      LinearResponseTransportContext
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue)
    (noiseContext :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {ResponseDerivation NoiseDerivation HandoffDerivation : Type uDerivation}
    {responseSourceDerivation : ResponseDerivation}
    {responseDerivationObtains : ResponseDerivation -> Prop}
    {noiseSourceDerivation : NoiseDerivation}
    {noiseDerivationObtains : NoiseDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveResponseNoiseDissipationHandoffAt
        responseContext noiseContext
          responseSourceDerivation responseDerivationObtains
            noiseSourceDerivation noiseDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    responseDerivationObtains responseSourceDerivation :=
  responseContext
    |>.source_structural_linear_response_transport_explanation_exposes_derivation
      sourceSensitive.2.2.2.1

/-- A completed source-sensitive handoff exposes the noise derivation. -/
theorem source_sensitive_response_noise_handoff_exposes_noise_derivation
    (handoff :
      LinearResponseNoiseDissipationHandoff
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue
              System Regime Temperature Frequency Force
                DissipationValue NoiseValue)
    (responseContext :
      LinearResponseTransportContext
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue)
    (noiseContext :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {ResponseDerivation NoiseDerivation HandoffDerivation : Type uDerivation}
    {responseSourceDerivation : ResponseDerivation}
    {responseDerivationObtains : ResponseDerivation -> Prop}
    {noiseSourceDerivation : NoiseDerivation}
    {noiseDerivationObtains : NoiseDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveResponseNoiseDissipationHandoffAt
        responseContext noiseContext
          responseSourceDerivation responseDerivationObtains
            noiseSourceDerivation noiseDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    noiseDerivationObtains noiseSourceDerivation :=
  noiseContext
    |>.source_structural_noise_dissipation_explanation_exposes_derivation
      handoff.noiseModel sourceSensitive.2.2.2.2.1

/-- Child explanations do not manufacture the separate joining argument. -/
theorem source_sensitive_response_noise_handoff_exposes_handoff_derivation
    (handoff :
      LinearResponseNoiseDissipationHandoff
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue
              System Regime Temperature Frequency Force
                DissipationValue NoiseValue)
    (responseContext :
      LinearResponseTransportContext
        ResponseSystem ResponseRegime ResponseTemperature ResponseProtocol
          ResponseForce ResponseFlux ResponseKernelArgument
            ResponseKernelValue ResponseTransportValue)
    (noiseContext :
      EquilibriumNoiseDissipationContext
        System Regime Temperature Frequency Force
          DissipationValue NoiseValue)
    {ResponseDerivation NoiseDerivation HandoffDerivation : Type uDerivation}
    {responseSourceDerivation : ResponseDerivation}
    {responseDerivationObtains : ResponseDerivation -> Prop}
    {noiseSourceDerivation : NoiseDerivation}
    {noiseDerivationObtains : NoiseDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveResponseNoiseDissipationHandoffAt
        responseContext noiseContext
          responseSourceDerivation responseDerivationObtains
            noiseSourceDerivation noiseDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoffDerivationObtains handoffSourceDerivation :=
  sourceSensitive.2.2.2.2.2

namespace Countermodels

open LinearResponseTransportContext.Countermodels
open EquilibriumNoiseDissipationContext.Countermodels

/-- Distinct response carriers feed a separately represented noise model. -/
def physicalResponseNoiseHandoff :
    LinearResponseNoiseDissipationHandoff
      PhysicalTransportSystem PhysicalTransportRegime
        PhysicalTransportTemperature PhysicalTransportProtocol
          PhysicalTransportForce PhysicalTransportFlux
            PhysicalTransportKernelTime PhysicalTransportKernelValue
              PhysicalTransportValue Bool Bool Bool Bool Bool Bool Bool where
  responseModel := physicalElectricTransportModel
  noiseModel := selectedDataCalculation
  responseSystemSupportsNoiseSystemAt
    | .chargeConductor, true => True
    | _, _ => False
  responseRegimeSupportsNoiseRegimeAt
    | .weakElectricDrive, true => True
    | _, _ => False
  responseTemperatureMatchesNoiseTemperatureAt
    | .electricalBath, true => True
    | _, _ => False
  responseForceSupportsNoiseForceAt
    | .electricField, true => True
    | _, _ => False
  responseFluxGeneratesNoiseAt
    | .electricCurrent, true, true => True
    | _, _, _ => False
  kernelArgumentForFrequency := fun frequency =>
    if frequency then .earlyTime else .lateTime
  kernelFrequencyCompatibleAt
    | .earlyTime, true => True
    | .lateTime, false => True
    | _, _ => False
  responseTransportSupportsDissipationAt
    | .conductivity, true, .chargeConductor, true, true => True
    | _, _, _, _, _ => False
  selectedNoiseConventionCompatibleAt := fun value system force frequency =>
    value = true /\ system = true /\ force = true /\ frequency = true

/-- Electric response, conductivity, and the selected noise all coexist. -/
theorem physical_response_grounded_noise_composition_is_nonvacuous :
    physicalResponseNoiseHandoff
      |>.NonvacuousResponseGroundedNoiseDissipationAt := by
  obtain ⟨_force, _flux, _kernels, _early, _late, _missingKernel,
      _causal, _represented, _missingTransport, electric, _thermal⟩ :=
    linear_transport_distinguishes_forces_fluxes_kernel_times_values_and_controls
  have noise :=
    selected_noise_dissipation_model_realizes_nonvacuous_frequency_route.2
  refine ⟨electric.2, noise, ?_⟩
  simp [SelectedResponseNoiseDissipationCompatibilityAt,
    physicalResponseNoiseHandoff, physicalElectricTransportModel,
    physicalElectricTransportContext, selectedDataCalculation,
    selectedDataContext, LinearResponseTransportContext.calculationModel,
    EquilibriumNoiseDissipationContext.calculationModel]

def wrongResponseSystemHandoff :=
  { physicalResponseNoiseHandoff with
      responseSystemSupportsNoiseSystemAt := fun _ _ => False }

def wrongDissipationCoefficientHandoff :=
  { physicalResponseNoiseHandoff with
      responseTransportSupportsDissipationAt := fun value _ _ _ _ =>
        value = PhysicalTransportValue.thermalConductivity }

def wrongResponseFrequencyHandoff :=
  { physicalResponseNoiseHandoff with
      kernelArgumentForFrequency := fun _ => .lateTime }

def wrongNoiseConventionHandoff :=
  { physicalResponseNoiseHandoff with
      selectedNoiseConventionCompatibleAt := fun value _ _ _ =>
        value = false }

/-- Complete child calculations do not identify different selected systems. -/
theorem completed_response_and_noise_do_not_supply_system_alignment :
    (wrongResponseSystemHandoff.responseModel
        |>.NonvacuousLinearResponseTransportAt) /\
      (wrongResponseSystemHandoff.noiseModel
          |>.NonvacuousEquilibriumNoiseDissipationAt) /\
        ¬(wrongResponseSystemHandoff
            |>.SelectedResponseNoiseDissipationCompatibilityAt) := by
  have completed := physical_response_grounded_noise_composition_is_nonvacuous
  refine ⟨completed.1, completed.2.1, ?_⟩
  intro compatibility
  exact compatibility.1

/-- An independently valid conductivity readout is not a thermal coefficient. -/
theorem completed_response_and_noise_do_not_supply_wrong_transport_coefficient :
    (wrongDissipationCoefficientHandoff.responseModel
        |>.NonvacuousLinearResponseTransportAt) /\
      (wrongDissipationCoefficientHandoff.noiseModel
          |>.NonvacuousEquilibriumNoiseDissipationAt) /\
        ¬(wrongDissipationCoefficientHandoff
            |>.SelectedResponseNoiseDissipationCompatibilityAt) := by
  have completed := physical_response_grounded_noise_composition_is_nonvacuous
  refine ⟨completed.1, completed.2.1, ?_⟩
  intro compatibility
  have coefficient := compatibility.2.2.2.2.2 true rfl |>.2.2.1
  simp [wrongDissipationCoefficientHandoff, physicalResponseNoiseHandoff,
    physicalElectricTransportModel, physicalElectricTransportContext,
    LinearResponseTransportContext.calculationModel] at coefficient

/-- Kernel admissibility alone does not identify the selected frequency map. -/
theorem completed_response_and_noise_do_not_supply_wrong_frequency_handoff :
    (wrongResponseFrequencyHandoff.responseModel
        |>.NonvacuousLinearResponseTransportAt) /\
      (wrongResponseFrequencyHandoff.noiseModel
          |>.NonvacuousEquilibriumNoiseDissipationAt) /\
        ¬(wrongResponseFrequencyHandoff
            |>.SelectedResponseNoiseDissipationCompatibilityAt) := by
  have completed := physical_response_grounded_noise_composition_is_nonvacuous
  refine ⟨completed.1, completed.2.1, ?_⟩
  intro compatibility
  have frequency := compatibility.2.2.2.2.2 true rfl |>.2.1
  exact frequency

/-- A correct fluctuation value does not validate an incompatible convention. -/
theorem completed_response_and_noise_do_not_supply_wrong_noise_convention :
    (wrongNoiseConventionHandoff.responseModel
        |>.NonvacuousLinearResponseTransportAt) /\
      (wrongNoiseConventionHandoff.noiseModel
          |>.NonvacuousEquilibriumNoiseDissipationAt) /\
        ¬(wrongNoiseConventionHandoff
            |>.SelectedResponseNoiseDissipationCompatibilityAt) := by
  have completed := physical_response_grounded_noise_composition_is_nonvacuous
  refine ⟨completed.1, completed.2.1, ?_⟩
  intro compatibility
  have convention := compatibility.2.2.2.2.2 true rfl |>.2.2.2
  simp [wrongNoiseConventionHandoff, physicalResponseNoiseHandoff,
    selectedDataCalculation, selectedDataContext,
    EquilibriumNoiseDissipationContext.calculationModel] at convention

def availableResponseNoiseChildDerivationObtains : Unit -> Prop :=
  fun _ => True

inductive MissingResponseNoiseHandoffDerivation where
  | absent

def missingResponseNoiseHandoffDerivationObtains :
    MissingResponseNoiseHandoffDerivation -> Prop :=
  fun _ => False

/--
Completed response and noise endpoints, their actual compatibility, and both
source explanations do not manufacture the separate joining derivation.
-/
theorem
    completed_response_noise_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    (physicalResponseNoiseHandoff
        |>.NonvacuousResponseGroundedNoiseDissipationAt) /\
      (physicalElectricTransportContext
        |>.DirectSourceStructuralLinearResponseTransportExplanationAt
          physicalElectricTransportModel ()
            availableResponseNoiseChildDerivationObtains) /\
        (selectedDataContext
          |>.DirectSourceStructuralNoiseDissipationExplanationAt
            selectedDataCalculation ()
              availableResponseNoiseChildDerivationObtains) /\
          ¬(physicalResponseNoiseHandoff
            |>.SourceSensitiveResponseGroundedNoiseDissipationAt
              physicalElectricTransportContext selectedDataContext
                () availableResponseNoiseChildDerivationObtains
                  () availableResponseNoiseChildDerivationObtains
                    .absent missingResponseNoiseHandoffDerivationObtains) := by
  have completed := physical_response_grounded_noise_composition_is_nonvacuous
  have responseEstablished :
      physicalElectricTransportContext.EstablishedLinearResponseTransportAt
        physicalElectricTransportModel :=
    ⟨rfl, completed.1⟩
  have noiseEstablished :
      selectedDataContext.EstablishedEquilibriumNoiseDissipationAt
        selectedDataCalculation :=
    ⟨rfl, completed.2.1⟩
  have responseExplanation :=
    physicalElectricTransportContext
      |>.source_derivation_and_applicable_route_realize_source_structural_linear_response_transport_explanation
        physicalElectricTransportModel ()
          availableResponseNoiseChildDerivationObtains trivial
            (physicalElectricTransportContext
              |>.established_transport_exposes_complete_route
                responseEstablished)
  have noiseExplanation :=
    selectedDataContext
      |>.source_derivation_and_applicable_route_realize_structural_noise_dissipation_explanation
        () availableResponseNoiseChildDerivationObtains trivial
          (selectedDataContext
            |>.established_relation_exposes_complete_route noiseEstablished)
  refine ⟨completed, responseExplanation, noiseExplanation, ?_⟩
  intro sourceSensitive
  exact sourceSensitive.2.2.2.2.2.2

/--
The source-faithful electric transport witness coexists with Kubo's actual
symmetrized conductivity spectrum, while changed system, coefficient,
frequency, convention, and absent source arguments remain independent errors.
-/
theorem
    response_noise_handoffs_distinguish_systems_coefficients_frequency_conventions_and_source_derivations :
    (physicalResponseNoiseHandoff
        |>.NonvacuousResponseGroundedNoiseDissipationAt) /\
      PhysicalKuboSymmetrizedConductivityNoiseAt
          physicalKubo1957SymmetrizedConductivityReadout /\
        ¬(wrongResponseSystemHandoff
            |>.SelectedResponseNoiseDissipationCompatibilityAt) /\
          ¬(wrongDissipationCoefficientHandoff
              |>.SelectedResponseNoiseDissipationCompatibilityAt) /\
            ¬(wrongResponseFrequencyHandoff
                |>.SelectedResponseNoiseDissipationCompatibilityAt) /\
              ¬(wrongNoiseConventionHandoff
                  |>.SelectedResponseNoiseDissipationCompatibilityAt) /\
                ¬(physicalResponseNoiseHandoff
                    |>.SourceSensitiveResponseGroundedNoiseDissipationAt
                      physicalElectricTransportContext selectedDataContext
                        () availableResponseNoiseChildDerivationObtains
                          () availableResponseNoiseChildDerivationObtains
                            .absent
                              missingResponseNoiseHandoffDerivationObtains) :=
  ⟨physical_response_grounded_noise_composition_is_nonvacuous,
    physical_kubo_symmetrized_current_correlation_is_nonvacuous,
    completed_response_and_noise_do_not_supply_system_alignment.2.2,
    completed_response_and_noise_do_not_supply_wrong_transport_coefficient.2.2,
    completed_response_and_noise_do_not_supply_wrong_frequency_handoff.2.2,
    completed_response_and_noise_do_not_supply_wrong_noise_convention.2.2,
    completed_response_noise_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition.2.2.2⟩

end Countermodels

end LinearResponseNoiseDissipationHandoff

end PhysicsLogic.Framework
