import PhysicsLogic.Framework.EquilibriumNoiseDissipation
import PhysicsLogic.Philosophy.Measurement
import PhysicsLogic.Philosophy.DescriptiveCompleteness
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-!
An independent finite-system test of the converse of thermal noise inference.
Callen-Welton (1951), p. 35 (2.8) and pp. 36-37 (4.3)-(4.9), assumes
Boltzmann populations in deriving its forward relation. This diagnostic is
not a converse asserted by that paper and does not realize its dense-spectrum
golden-rule approximation. The units are beta = hbar = 1, and all records below
are ideal exact correlation functions, not finite empirical estimates.

All physical definitions precede the calculations. The alternatives are
diagonal density matrices for one fixed Hamiltonian, not arbitrary spectra.
The positive completeness result concerns only this diagonal family and the
three individually resolved adjacent-transition probes. A separate coherent
state tests that restriction: all those autocorrelations miss its coherence,
whereas a cross correlation detects it. Commutation with the nondegenerate
Hamiltonian restores the diagonal restriction, not dynamical equilibration.
Two calibrated probes at two specified times recover every energy population
directly from their noise and response, without a balance hypothesis. The
algebraic decoding applies to arbitrary complex matrices; that full-state
decoder additionally assumes commutation. Equal-time records alone have a stationary,
positive, normalized non-Gibbs alternative.
-/

set_option autoImplicit false

namespace PhysicsLogicConsumer.ThermalProbeCompleteness

open MeasureTheory
open PhysicsLogic.Framework.ThermalTransitionSpectrum
open PhysicsLogic.Philosophy.Measurement
open scoped ComplexOrder

noncomputable section

abbrev Level := Fin 4
abbrev Population := Level → Real
abbrev Operator := Matrix Level Level Complex

def energy (level : Level) : Real := (level.val : Real) * Real.log 2

abbrev ensemble : CanonicalEnsemble where
  State := Level
  stateMeasurable := ⊤
  stateMeasure := Measure.count
  energy := energy
  inverseTemperature := 1

def gibbs : Population := ![8 / 15, 4 / 15, 2 / 15, 1 / 15]
def alternative : Population := ![8 / 15, 4 / 15, 1 / 10, 1 / 10]

def Admissible (population : Population) : Prop :=
  (∀ level, 0 ≤ population level) ∧ ∑ level, population level = 1

def density (population : Population) : Operator :=
  Matrix.diagonal fun level => (population level : Complex)

def hamiltonian : Operator := Matrix.diagonal fun level => (energy level : Complex)

def propagator (time : Real) : Operator :=
  Matrix.diagonal fun level => Complex.exp (-Complex.I * (energy level * time : Real))

def evolved (observable : Operator) (time : Real) : Operator :=
  propagator (-time) * observable * propagator time

def lower (edge : Fin 3) : Level := ⟨edge.val, Nat.lt_trans edge.isLt (by decide)⟩
def upper (edge : Fin 3) : Level := edge.succ

def probe (edge : Fin 3) : Operator := fun initial final =>
  if (initial = lower edge ∧ final = upper edge) ∨
      (initial = upper edge ∧ final = lower edge) then 1 else 0

def ordered (population : Population) (edge : Fin 3) (time : Real) : Complex :=
  Matrix.trace (density population * probe edge * evolved (probe edge) time)

def reverseOrdered (population : Population) (edge : Fin 3) (time : Real) : Complex :=
  Matrix.trace (density population * evolved (probe edge) time * probe edge)

def noise (population : Population) (edge : Fin 3) (time : Real) : Complex :=
  (ordered population edge time + reverseOrdered population edge time) / 2

/-- Response to a perturbation +V(t)Q, with hbar = 1 and a retarded time argument. -/
def response (population : Population) (edge : Fin 3) (time : Real) : Complex :=
  if time < 0 then 0 else
    Complex.I * (ordered population edge time - reverseOrdered population edge time)

def forwardLine (population : Population) (edge : Fin 3) : Real :=
  population (lower edge) * Complex.normSq (probe edge (lower edge) (upper edge))

def backwardLine (population : Population) (edge : Fin 3) : Real :=
  population (upper edge) * Complex.normSq (probe edge (upper edge) (lower edge))

def Balanced (population : Population) (edge : Fin 3) : Prop :=
  backwardLine population edge = (1 / 2) * forwardLine population edge

def recordAccess : RecordAccessContext Population Unit (Real → Complex × Complex) Population where
  admissible := Admissible
  recordAt := fun _ population time => (noise population 0 time, response population 0 time)
  valueAt := id

abbrev thermalSlice : TransitionSlice where
  ensemble := ensemble
  Transition := Unit
  transitionMeasurable := ⊤
  transitionMeasure := Measure.count
  initial := fun _ => 0
  final := fun _ => 1
  firstOperator := probe 0
  secondOperator := probe 0

def coherent : Operator :=
  density gibbs + Matrix.single 0 2 (1 / 30) + Matrix.single 2 0 (1 / 30)

def stateOrdered (state : Operator) (edge : Fin 3) (time : Real) : Complex :=
  Matrix.trace (state * probe edge * evolved (probe edge) time)

def stateReverseOrdered (state : Operator) (edge : Fin 3) (time : Real) : Complex :=
  Matrix.trace (state * evolved (probe edge) time * probe edge)

def fullProbeAccess :
    RecordAccessContext Operator Unit (Fin 3 → Real → Complex × Complex) Operator where
  admissible := fun state => state.PosSemidef ∧ Matrix.trace state = 1
  recordAt := fun _ state edge time =>
    ((stateOrdered state edge time + stateReverseOrdered state edge time) / 2,
      if time < 0 then 0 else
        Complex.I * (stateOrdered state edge time - stateReverseOrdered state edge time))
  valueAt := id

/-- Completeness of an exact record relative to selected density-matrix entries
in this fixed energy basis. Admissibility requires an actual density matrix;
representation means that every compatible density matrix has the stated entry.
This is an informational interpretation, not an EPR reality criterion or a
claim that complex off-diagonal entries are individual measurement outcomes. -/
def entryDescription (selected : Level × Level → Prop) :
    PhysicsLogic.Philosophy.DescriptiveCompleteness.CompletenessContext
      (Fin 3 → Real → Complex × Complex) (Level × Level) Operator where
  physicallyAdmissible := fun entry actual =>
    selected entry ∧ actual.PosSemidef ∧ Matrix.trace actual = 1
  representedBy := fun record entry actual =>
    fullProbeAccess.RecordConstrainsValueAt () record
      (fun candidate => candidate entry.1 entry.2 = actual entry.1 entry.2)

theorem the_two_populations_are_strictly_positive_and_normalized :
    (∀ level, 0 < gibbs level) ∧ Admissible gibbs ∧
      (∀ level, 0 < alternative level) ∧ Admissible alternative := by
  have g : ∀ level, 0 < gibbs level := by intro level; fin_cases level <;> norm_num [gibbs]
  have a : ∀ level, 0 < alternative level := by
    intro level; fin_cases level <;> norm_num [alternative]
  refine ⟨g, ⟨fun level => le_of_lt (g level), ?_⟩,
    a, ⟨fun level => le_of_lt (a level), ?_⟩⟩ <;>
    norm_num [gibbs, alternative, Fin.sum_univ_succ] <;> rfl

theorem admissible_populations_give_positive_unit_trace_states
    (population : Population) (admissible : Admissible population) :
    (density population).PosSemidef ∧ Matrix.trace (density population) = 1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro level
    exact Complex.zero_le_real.mpr (admissible.1 level)
  · simp only [density, Matrix.trace_diagonal, ← Complex.ofReal_sum, admissible.2,
      Complex.ofReal_one]

theorem every_diagonal_state_commutes_with_the_same_hamiltonian (population : Population) :
    density population * hamiltonian = hamiltonian * density population := by
  simp only [density, hamiltonian, Matrix.diagonal_mul_diagonal]
  congr 1
  funext level
  exact mul_comm _ _

theorem the_actual_matrix_evolution_is_the_public_energy_formula
    (observable : Operator) (time : Real) :
    evolved observable time = ensemble.heisenbergMatrix 1 time observable := by
  ext initial final
  simp only [evolved, propagator, Matrix.mul_diagonal, Matrix.diagonal_mul,
    CanonicalEnsemble.heisenbergMatrix]
  rw [mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem every_diagonal_state_is_stationary (population : Population) (time : Real) :
    evolved (density population) time = density population := by
  rw [the_actual_matrix_evolution_is_the_public_energy_formula]
  ext initial final
  by_cases same : initial = final
  · subst final
    simp [CanonicalEnsemble.heisenbergMatrix]
  · simp [CanonicalEnsemble.heisenbergMatrix, density, Matrix.diagonal_apply_ne _ same]

theorem the_propagator_inverse_is_its_adjoint (time : Real) :
    propagator (-time) = (propagator time).conjTranspose := by
  simp only [propagator, Matrix.diagonal_conjTranspose]
  congr 1
  funext level
  change Complex.exp (-Complex.I * (energy level * -time : Real)) =
    (starRingEnd Complex) (Complex.exp (-Complex.I * (energy level * time : Real)))
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem the_propagator_is_unitary (time : Real) :
    (propagator time).conjTranspose * propagator time = 1 ∧
      propagator time * (propagator time).conjTranspose = 1 := by
  rw [← the_propagator_inverse_is_its_adjoint]
  constructor <;>
    simp only [propagator, Matrix.diagonal_mul_diagonal, ← Complex.exp_add]
  all_goals
    ext initial final
    by_cases same : initial = final
    · subst final
      simp
    · simp [same]

theorem each_probe_is_hermitian (edge : Fin 3) : (probe edge).IsHermitian := by
  ext initial final
  fin_cases edge <;> fin_cases initial <;> fin_cases final <;>
    norm_num [probe, lower, upper, Matrix.conjTranspose_apply]

theorem boltzmann_weights :
    ensemble.boltzmannWeight = ![(1 : Real), 1 / 2, 1 / 4, 1 / 8] := by
  have gap : Real.exp (-Real.log (2 : Real)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have twice : Real.exp (-(2 * Real.log (2 : Real))) = 1 / 4 := by
    rw [show -(2 * Real.log (2 : Real)) = -Real.log 2 + -Real.log 2 by ring,
      Real.exp_add, gap]
    norm_num
  have thrice : Real.exp (-(3 * Real.log (2 : Real))) = 1 / 8 := by
    rw [show -(3 * Real.log (2 : Real)) = -(2 * Real.log 2) + -Real.log 2 by ring,
      Real.exp_add, gap, twice]
    norm_num
  funext level
  fin_cases level <;> norm_num [CanonicalEnsemble.boltzmannWeight, energy, gap, twice, thrice]

theorem the_reference_population_is_the_actual_gibbs_density : ensemble.density = gibbs := by
  have partition : ensemble.partition = 15 / 8 := by
    change (∫ level : Level, ensemble.boltzmannWeight level ∂Measure.count) = _
    rw [MeasureTheory.integral_count, boltzmann_weights]
    norm_num [Fin.sum_univ_succ]
  funext level
  fin_cases level <;> norm_num [CanonicalEnsemble.density, partition, boltzmann_weights, gibbs]

theorem canonical_normalization : ensemble.Normalizable := by
  refine ⟨?_, ?_⟩
  · exact integrable_count_iff.mpr (hasSum_fintype _).summable
  · change 0 < ∫ level : Level, ensemble.boltzmannWeight level ∂Measure.count
    rw [MeasureTheory.integral_count, boltzmann_weights]
    norm_num [Fin.sum_univ_succ]

theorem the_library_normalizes_the_reference_law : IsProbabilityMeasure ensemble.law :=
  ensemble.canonical_law_is_probability canonical_normalization

theorem the_alternative_is_not_gibbs : alternative ≠ ensemble.density := by
  rw [the_reference_population_is_the_actual_gibbs_density]
  intro same
  have value := congrFun same 2
  change (1 / 10 : Real) = 2 / 15 at value
  norm_num at value

theorem the_alternative_is_not_gibbs_at_any_temperature (inverseTemperature : Real) :
    alternative ≠ ({ ensemble with inverseTemperature := inverseTemperature } : CanonicalEnsemble).density := by
  let candidate : CanonicalEnsemble := { ensemble with inverseTemperature := inverseTemperature }
  intro same
  have equalUpper := candidate.density_at_energy_difference 2 3
  have unequalLower := candidate.density_at_energy_difference 0 1
  change alternative = candidate.density at same
  rw [← same] at equalUpper unequalLower
  change (1 / 10 : Real) = Real.exp (-inverseTemperature *
    (3 * Real.log 2 - 2 * Real.log 2)) * (1 / 10) at equalUpper
  rw [show 3 * Real.log (2 : Real) - 2 * Real.log 2 = Real.log 2 by ring] at equalUpper
  have exponential : Real.exp (-inverseTemperature * Real.log 2) = Real.exp 0 := by
    rw [Real.exp_zero]
    linarith
  have exponent := Real.exp_injective exponential
  have betaZero : inverseTemperature = 0 := by
    have gapPositive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
    nlinarith
  norm_num [candidate, energy, betaZero, alternative] at unequalLower

theorem the_transition_weights_are_actual_populations (population : Population) (edge : Fin 3) :
    forwardLine population edge = population (lower edge) ∧
      backwardLine population edge = population (upper edge) := by
  fin_cases edge <;> simp [forwardLine, backwardLine, probe, lower, upper]

theorem the_full_ordered_correlation_is_the_two_line_sum
    (population : Population) (edge : Fin 3) (time : Real) :
    ordered population edge time =
      (population (lower edge) : Complex) * Complex.exp (Complex.I * (Real.log 2 * time : Real)) +
      (population (upper edge) : Complex) * Complex.exp (-Complex.I * (Real.log 2 * time : Real)) := by
  unfold ordered
  rw [the_actual_matrix_evolution_is_the_public_energy_formula]
  fin_cases edge <;>
    simp [Matrix.trace, Matrix.mul_apply, density,
      CanonicalEnsemble.heisenbergMatrix, probe, lower, upper, energy, Fin.sum_univ_succ] <;>
    ring_nf

theorem the_reverse_correlation_is_the_reversed_two_line_sum
    (population : Population) (edge : Fin 3) (time : Real) :
    reverseOrdered population edge time =
      (population (lower edge) : Complex) * Complex.exp (-Complex.I * (Real.log 2 * time : Real)) +
      (population (upper edge) : Complex) * Complex.exp (Complex.I * (Real.log 2 * time : Real)) := by
  unfold reverseOrdered
  rw [the_actual_matrix_evolution_is_the_public_energy_formula]
  fin_cases edge <;>
    simp [Matrix.trace, Matrix.mul_apply, density,
      CanonicalEnsemble.heisenbergMatrix, probe, lower, upper, energy, Fin.sum_univ_succ] <;>
    ring_nf

theorem the_same_probe_has_identical_full_correlations (time : Real) :
    ordered gibbs 0 time = ordered alternative 0 time ∧
      reverseOrdered gibbs 0 time = reverseOrdered alternative 0 time := by
  simp [the_full_ordered_correlation_is_the_two_line_sum,
    the_reverse_correlation_is_the_reversed_two_line_sum, gibbs, alternative, lower, upper]

theorem the_same_probe_has_identical_noise_and_response :
    recordAccess.recordAt () gibbs = recordAccess.recordAt () alternative := by
  funext time
  have same := the_same_probe_has_identical_full_correlations time
  simp only [recordAccess, noise, response, same.1, same.2]

theorem the_library_excludes_exact_state_recovery_from_this_probe :
    ¬∃ population, recordAccess.RecordDeterminesValueAt ()
      (recordAccess.recordAt () gibbs) population := by
  apply recordAccess.ambiguous_record_does_not_determine_a_value () gibbs alternative
    the_two_populations_are_strictly_positive_and_normalized.2.1
    the_two_populations_are_strictly_positive_and_normalized.2.2.2
    the_same_probe_has_identical_noise_and_response
  change gibbs ≠ alternative
  intro same
  apply the_alternative_is_not_gibbs
  exact same.symm.trans the_reference_population_is_the_actual_gibbs_density.symm

theorem the_library_excludes_thermal_certification_from_this_probe :
    ¬recordAccess.RecordConstrainsValueAt () (recordAccess.recordAt () gibbs)
      (fun population => population = ensemble.density) := by
  intro constrained
  exact the_alternative_is_not_gibbs
    (recordAccess.record_constraint_holds_on_compatible_configuration () _ _ constrained alternative
      ⟨the_two_populations_are_strictly_positive_and_normalized.2.2.2,
        the_same_probe_has_identical_noise_and_response.symm⟩)

theorem the_next_probe_distinguishes_the_actual_correlations :
    noise gibbs 1 0 ≠ noise alternative 1 0 := by
  simp only [noise, the_full_ordered_correlation_is_the_two_line_sum,
    the_reverse_correlation_is_the_reversed_two_line_sum]
  change (((4 / 15 : Real) : Complex) * Complex.exp (Complex.I * (Real.log 2 * 0 : Real)) +
    ((2 / 15 : Real) : Complex) * Complex.exp (-Complex.I * (Real.log 2 * 0 : Real)) +
    (((4 / 15 : Real) : Complex) * Complex.exp (-Complex.I * (Real.log 2 * 0 : Real)) +
    ((2 / 15 : Real) : Complex) * Complex.exp (Complex.I * (Real.log 2 * 0 : Real)))) / 2 ≠ _
  norm_num [alternative, lower, upper]
  change (2 / 5 : Complex) ≠ 4 / 15 + ((1 / 10 : Real) : Complex)
  norm_num

theorem selected_transition_balance_does_not_establish_the_thermal_state :
    Balanced alternative 0 ∧ ¬Balanced alternative 1 ∧ ¬Balanced alternative 2 ∧
      alternative ≠ ensemble.density := by
  simp only [Balanced, (the_transition_weights_are_actual_populations _ _).1,
    (the_transition_weights_are_actual_populations _ _).2]
  refine ⟨?_, ?_, ?_, the_alternative_is_not_gibbs⟩
  · change (4 / 15 : Real) = 1 / 2 * (8 / 15)
    norm_num
  · change (1 / 10 : Real) ≠ 1 / 2 * (4 / 15)
    norm_num
  · change (1 / 10 : Real) ≠ 1 / 2 * (1 / 10)
    norm_num

theorem all_resolved_adjacent_balances_and_normalization_determine_gibbs
    (population : Population) (normalized : ∑ level, population level = 1)
    (balances : ∀ edge, Balanced population edge) : population = ensemble.density := by
  have b0 := balances 0
  have b1 := balances 1
  have b2 := balances 2
  simp only [Balanced, (the_transition_weights_are_actual_populations _ _).1,
    (the_transition_weights_are_actual_populations _ _).2] at b0 b1 b2
  change population 1 = 1 / 2 * population 0 at b0
  change population 2 = 1 / 2 * population 1 at b1
  change population 3 = 1 / 2 * population 2 at b2
  simp [Fin.sum_univ_succ] at normalized
  rw [the_reference_population_is_the_actual_gibbs_density]
  funext level
  fin_cases level
  · change population 0 = 8 / 15
    linarith
  · change population 1 = 4 / 15
    linarith
  · change population 2 = 2 / 15
    linarith
  · change population 3 = 1 / 15
    linarith

theorem the_library_derives_reference_spectral_balance :
    thermalSlice.backwardSpectrum = (1 / 2 : Complex) * thermalSlice.forwardSpectrum := by
  have gap : thermalSlice.HasGap (Real.log 2) := by
    apply Filter.Eventually.of_forall
    intro transition
    norm_num [TransitionSlice.gapAt, energy]
  have result := thermalSlice.canonical_spectral_detailed_balance (Real.log 2) gap
  have exponential : Real.exp (-Real.log (2 : Real)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  simpa only [show thermalSlice.ensemble.inverseTemperature = 1 from rfl,
    neg_one_mul, exponential, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using result

theorem the_reference_spectral_weights_are_the_same_matrix_transition :
    thermalSlice.forwardSpectrum = (8 / 15 : Complex) ∧
      thermalSlice.backwardSpectrum = (4 / 15 : Complex) := by
  constructor <;>
    simp only [TransitionSlice.forwardSpectrum, TransitionSlice.backwardSpectrum] <;>
    rw [MeasureTheory.integral_count] <;>
    simp [TransitionSlice.forwardIntegrand,
      TransitionSlice.backwardIntegrand, TransitionSlice.matrixProduct,
      the_reference_population_is_the_actual_gibbs_density, gibbs, probe, lower, upper]

theorem the_library_derives_reference_fluctuation_dissipation :
    thermalSlice.symmetrizedSpectrum =
      (oscillatorEnergy 1 (Real.log 2) : Complex) * thermalSlice.relaxationSpectrum (Real.log 2) := by
  apply thermalSlice.canonical_symmetrized_fluctuation_dissipation
  · refine ⟨canonical_normalization, by norm_num, ?_, ?_⟩
    · apply Filter.Eventually.of_forall
      intro transition
      norm_num [TransitionSlice.gapAt, energy]
    · exact integrable_count_iff.mpr (hasSum_fintype _).summable
  · exact ne_of_gt (Real.log_pos (by norm_num))

theorem the_nonthermal_probe_obeys_the_same_spectral_fdt :
    (((forwardLine alternative 0 + backwardLine alternative 0) / 2 : Real) : Complex) =
      (oscillatorEnergy 1 (Real.log 2) : Complex) *
        (((forwardLine alternative 0 - backwardLine alternative 0) / Real.log 2 : Real) : Complex) := by
  have fdt := the_library_derives_reference_fluctuation_dissipation
  simp only [TransitionSlice.symmetrizedSpectrum, TransitionSlice.relaxationSpectrum,
    TransitionSlice.commutatorSpectrum, the_reference_spectral_weights_are_the_same_matrix_transition.1,
    the_reference_spectral_weights_are_the_same_matrix_transition.2] at fdt
  simp only [(the_transition_weights_are_actual_populations _ _).1,
    (the_transition_weights_are_actual_populations _ _).2]
  change (((8 / 15 + 4 / 15) / 2 : Real) : Complex) =
    (oscillatorEnergy 1 (Real.log 2) : Complex) * (((8 / 15 - 4 / 15) / Real.log 2 : Real) : Complex)
  simpa only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_ofNat] using fdt

set_option backward.isDefEq.respectTransparency false

theorem every_state_has_the_same_two_line_diagonal_formula
    (state : Operator) (edge : Fin 3) (time : Real) :
    stateOrdered state edge time =
      state (lower edge) (lower edge) * Complex.exp (Complex.I * (Real.log 2 * time : Real)) +
      state (upper edge) (upper edge) * Complex.exp (-Complex.I * (Real.log 2 * time : Real)) ∧
    stateReverseOrdered state edge time =
      state (lower edge) (lower edge) * Complex.exp (-Complex.I * (Real.log 2 * time : Real)) +
      state (upper edge) (upper edge) * Complex.exp (Complex.I * (Real.log 2 * time : Real)) := by
  constructor
  · unfold stateOrdered
    rw [the_actual_matrix_evolution_is_the_public_energy_formula]
    fin_cases edge <;>
      simp [Matrix.trace, Matrix.mul_apply, CanonicalEnsemble.heisenbergMatrix,
        probe, lower, upper, energy, Fin.sum_univ_succ] <;> ring_nf
  · unfold stateReverseOrdered
    rw [the_actual_matrix_evolution_is_the_public_energy_formula]
    fin_cases edge <;>
      simp [Matrix.trace, Matrix.mul_apply, CanonicalEnsemble.heisenbergMatrix,
        probe, lower, upper, energy, Fin.sum_univ_succ] <;> ring_nf

theorem the_coherent_state_has_the_same_energy_populations (level : Level) :
    coherent level level = (gibbs level : Complex) := by
  fin_cases level <;> norm_num [coherent, density, Matrix.single, Fin.ext_iff]

theorem the_coherent_state_is_positive_and_normalized :
    coherent.PosSemidef ∧ Matrix.trace coherent = 1 := by
  let residual : Population := ![1 / 2, 4 / 15, 1 / 10, 1 / 15]
  let vector : Level → Complex := ![1, 0, 1, 0]
  have diagonalPositive : (density residual).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro level
    apply Complex.zero_le_real.mpr
    fin_cases level <;> norm_num [residual]
  have rankOnePositive : ((1 / 30 : Complex) • Matrix.vecMulVec vector (star vector)).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star vector).smul (by norm_num [Complex.le_def])
  have decomposition : coherent =
      density residual + (1 / 30 : Complex) • Matrix.vecMulVec vector (star vector) := by
    ext initial final
    fin_cases initial <;> fin_cases final <;>
      norm_num [coherent, density, gibbs, residual, vector,
        Matrix.single, Matrix.vecMulVec, Fin.ext_iff]
  refine ⟨decomposition ▸ diagonalPositive.add rankOnePositive, ?_⟩
  simp only [Matrix.trace, Matrix.diag, the_coherent_state_has_the_same_energy_populations]
  norm_num [gibbs, Fin.sum_univ_succ]

theorem the_coherent_state_is_not_the_gibbs_matrix : coherent ≠ density ensemble.density := by
  intro same
  have entry := congrFun (congrFun same 0) 2
  norm_num [coherent, density, Matrix.single, Fin.ext_iff] at entry

theorem all_resolved_autocorrelations_miss_the_coherence (edge : Fin 3) (time : Real) :
    stateOrdered coherent edge time = ordered gibbs edge time ∧
      stateReverseOrdered coherent edge time = reverseOrdered gibbs edge time := by
  simp only [(every_state_has_the_same_two_line_diagonal_formula _ _ _).1,
    (every_state_has_the_same_two_line_diagonal_formula _ _ _).2,
    the_coherent_state_has_the_same_energy_populations,
    the_full_ordered_correlation_is_the_two_line_sum,
    the_reverse_correlation_is_the_reversed_two_line_sum, and_self]

theorem all_resolved_noise_and_response_records_miss_the_coherence :
    fullProbeAccess.recordAt () coherent = fullProbeAccess.recordAt () (density gibbs) := by
  funext edge time
  have same := all_resolved_autocorrelations_miss_the_coherence edge time
  change ((stateOrdered coherent edge time + stateReverseOrdered coherent edge time) / 2,
    if time < 0 then 0 else Complex.I * (stateOrdered coherent edge time - stateReverseOrdered coherent edge time)) =
    ((ordered gibbs edge time + reverseOrdered gibbs edge time) / 2,
      if time < 0 then 0 else Complex.I * (ordered gibbs edge time - reverseOrdered gibbs edge time))
  rw [same.1, same.2]

theorem the_library_excludes_thermal_certification_without_the_diagonal_restriction :
    ¬fullProbeAccess.RecordConstrainsValueAt () (fullProbeAccess.recordAt () (density gibbs))
      (fun state => state = density ensemble.density) := by
  intro constrained
  exact the_coherent_state_is_not_the_gibbs_matrix
    (fullProbeAccess.record_constraint_holds_on_compatible_configuration () _ _ constrained coherent
      ⟨the_coherent_state_is_positive_and_normalized,
        all_resolved_noise_and_response_records_miss_the_coherence⟩)

theorem a_cross_correlation_detects_the_coherence :
    Matrix.trace (coherent * probe 0 * probe 1) = (1 / 30 : Complex) ∧
      Matrix.trace (density gibbs * probe 0 * probe 1) = 0 := by
  have product : probe 0 * probe 1 = Matrix.single (0 : Level) 2 (1 : Complex) := by
    have first : probe 0 = Matrix.single (0 : Level) 1 (1 : Complex) + Matrix.single 1 0 1 := by
      ext initial final
      fin_cases initial <;> fin_cases final <;>
        norm_num [Matrix.single, probe, lower, upper, Fin.ext_iff]
    have second : probe 1 = Matrix.single (1 : Level) 2 (1 : Complex) + Matrix.single 2 1 1 := by
      ext initial final
      fin_cases initial <;> fin_cases final <;>
        norm_num [Matrix.single, probe, lower, upper, Fin.ext_iff]
    rw [first, second]
    norm_num [add_mul, mul_add, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne, Fin.ext_iff]
  simp only [Matrix.mul_assoc, product, Matrix.trace_mul_single]
  norm_num [coherent, density, Matrix.single, Fin.ext_iff]

theorem commuting_with_this_hamiltonian_eliminates_every_off_diagonal_entry
    (state : Operator) (commutes : state * hamiltonian = hamiltonian * state)
    (initial final : Level) (distinct : initial ≠ final) : state initial final = 0 := by
  have entry := congrFun (congrFun commutes initial) final
  simp only [hamiltonian, Matrix.mul_diagonal, Matrix.diagonal_mul] at entry
  have nondegenerate : energy final ≠ energy initial := by
    intro same
    have positive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
    have values : (final.val : Real) = initial.val :=
      (mul_right_cancel₀ (ne_of_gt positive)) same
    have indices : final.val = initial.val := by exact_mod_cast values
    exact distinct (Fin.ext indices.symm)
  have product : state initial final * ((energy final : Complex) - (energy initial : Complex)) = 0 := by
    linear_combination entry
  exact (mul_eq_zero.mp product).resolve_right (by exact_mod_cast sub_ne_zero.mpr nondegenerate)

theorem the_coherent_state_does_not_commute_with_the_hamiltonian :
    coherent * hamiltonian ≠ hamiltonian * coherent := by
  intro commutes
  have zeroEntry := commuting_with_this_hamiltonian_eliminates_every_off_diagonal_entry
    coherent commutes 0 2 (by decide)
  norm_num [coherent, density, Matrix.single, Fin.ext_iff] at zeroEntry

theorem a_positive_commuting_state_is_its_real_diagonal
    (state : Operator) (positive : state.PosSemidef)
    (commutes : state * hamiltonian = hamiltonian * state) :
    state = density (fun level => (state level level).re) := by
  ext initial final
  by_cases same : initial = final
  · subst final
    have realEntry := positive.isHermitian.apply initial initial
    have imaginary := congrArg Complex.im realEntry
    simp at imaginary
    simp only [density, Matrix.diagonal_apply_eq]
    apply Complex.ext
    · rfl
    · simp only [Complex.ofReal_im]
      linarith
  · rw [commuting_with_this_hamiltonian_eliminates_every_off_diagonal_entry state commutes _ _ same]
    simp [density, same]

theorem a_commuting_density_with_all_resolved_balances_is_gibbs
    (state : Operator) (positive : state.PosSemidef) (normalized : Matrix.trace state = 1)
    (commutes : state * hamiltonian = hamiltonian * state)
    (balances : ∀ edge, Balanced (fun level => (state level level).re) edge) :
    state = density ensemble.density := by
  have populationNormalization : ∑ level, (state level level).re = 1 := by
    have realTrace := congrArg Complex.re normalized
    simpa [Matrix.trace] using realTrace
  rw [a_positive_commuting_state_is_its_real_diagonal state positive commutes]
  rw [all_resolved_adjacent_balances_and_normalization_determine_gibbs _ populationNormalization balances]

theorem a_positive_commuting_state_is_fixed_by_free_evolution
    (state : Operator) (positive : state.PosSemidef)
    (commutes : state * hamiltonian = hamiltonian * state) (time : Real) :
    propagator time * state * propagator (-time) = state := by
  rw [a_positive_commuting_state_is_its_real_diagonal state positive commutes]
  simpa only [evolved, neg_neg] using
    every_diagonal_state_is_stationary (fun level => (state level level).re) (-time)

theorem the_coherent_state_changes_at_a_positive_time :
    0 < Real.pi / (2 * Real.log 2) ∧
      propagator (Real.pi / (2 * Real.log 2)) * coherent *
        propagator (-(Real.pi / (2 * Real.log 2))) ≠ coherent := by
  have gapPositive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  refine ⟨div_pos Real.pi_pos (mul_pos (by norm_num) gapPositive), ?_⟩
  intro unchanged
  have transformed := the_actual_matrix_evolution_is_the_public_energy_formula coherent
    (-(Real.pi / (2 * Real.log 2)))
  have unchangedEvolution : evolved coherent (-(Real.pi / (2 * Real.log 2))) = coherent := by
    simpa only [evolved, neg_neg] using unchanged
  have entry := congrFun (congrFun (transformed.symm.trans unchangedEvolution) 0) 2
  have phase : (energy (0 : Level) - energy (2 : Level)) *
      (-(Real.pi / (2 * Real.log 2))) / 1 = Real.pi := by
    norm_num [energy]
    field_simp
  change Complex.exp (Complex.I *
    (((energy (0 : Level) - energy (2 : Level)) * (-(Real.pi / (2 * Real.log 2))) / 1 : Real) : Complex)) *
      coherent 0 2 = coherent 0 2 at entry
  rw [phase, mul_comm Complex.I, Complex.exp_pi_mul_I] at entry
  norm_num [coherent, density, Matrix.single, Fin.ext_iff] at entry

theorem the_selected_record_times_measure_population_sum_and_difference
    (state : Operator) (edge : Fin 3) :
    0 < Real.pi / (2 * Real.log 2) ∧
    (fullProbeAccess.recordAt () state edge 0).1 =
      state (lower edge) (lower edge) + state (upper edge) (upper edge) ∧
    (fullProbeAccess.recordAt () state edge (Real.pi / (2 * Real.log 2))).2 =
      2 * (state (upper edge) (upper edge) - state (lower edge) (lower edge)) := by
  have gapPositive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have timePositive : 0 < Real.pi / (2 * Real.log 2) :=
    div_pos Real.pi_pos (mul_pos (by norm_num) gapPositive)
  have phase : Real.log 2 * (Real.pi / (2 * Real.log 2)) = Real.pi / 2 := by
    field_simp
  have positivePhase : Complex.exp (Complex.I * ((Real.pi / 2 : Real) : Complex)) =
      Complex.I := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, mul_comm Complex.I] using
      Complex.exp_pi_div_two_mul_I
  have negativePhase : Complex.exp (-Complex.I * ((Real.pi / 2 : Real) : Complex)) =
      -Complex.I := by
    rw [neg_mul, Complex.exp_neg, positivePhase]
    simp
  refine ⟨timePositive, ?_, ?_⟩
  · change (stateOrdered state edge 0 + stateReverseOrdered state edge 0) / 2 = _
    rw [(every_state_has_the_same_two_line_diagonal_formula _ _ _).1,
      (every_state_has_the_same_two_line_diagonal_formula _ _ _).2]
    simp
  · change (if Real.pi / (2 * Real.log 2) < 0 then 0 else
      Complex.I * (stateOrdered state edge _ - stateReverseOrdered state edge _)) = _
    rw [if_neg (not_lt.mpr timePositive.le),
      (every_state_has_the_same_two_line_diagonal_formula _ _ _).1,
      (every_state_has_the_same_two_line_diagonal_formula _ _ _).2,
      phase, positivePhase, negativePhase]
    linear_combination 2 * (state (lower edge) (lower edge) - state (upper edge) (upper edge)) *
      Complex.I_mul_I

theorem each_population_pair_is_decoded_from_the_actual_records
    (state : Operator) (edge : Fin 3) :
    state (lower edge) (lower edge) =
      (fullProbeAccess.recordAt () state edge 0).1 / 2 -
        (fullProbeAccess.recordAt () state edge (Real.pi / (2 * Real.log 2))).2 / 4 ∧
    state (upper edge) (upper edge) =
      (fullProbeAccess.recordAt () state edge 0).1 / 2 +
        (fullProbeAccess.recordAt () state edge (Real.pi / (2 * Real.log 2))).2 / 4 := by
  rw [(the_selected_record_times_measure_population_sum_and_difference state edge).2.1,
    (the_selected_record_times_measure_population_sum_and_difference state edge).2.2]
  constructor <;> ring

theorem two_disjoint_probes_at_two_times_determine_exactly_the_diagonal
    (first second : Operator) :
    (∀ edge : Fin 3, edge = 0 ∨ edge = 2 →
      (fullProbeAccess.recordAt () first edge 0).1 =
        (fullProbeAccess.recordAt () second edge 0).1 ∧
      (fullProbeAccess.recordAt () first edge (Real.pi / (2 * Real.log 2))).2 =
        (fullProbeAccess.recordAt () second edge (Real.pi / (2 * Real.log 2))).2) ↔
    ∀ level, first level level = second level level := by
  constructor
  · intro same
    have pair : ∀ edge : Fin 3, edge = 0 ∨ edge = 2 →
        first (lower edge) (lower edge) = second (lower edge) (lower edge) ∧
        first (upper edge) (upper edge) = second (upper edge) (upper edge) := by
      intro edge selected
      rw [(each_population_pair_is_decoded_from_the_actual_records first edge).1,
        (each_population_pair_is_decoded_from_the_actual_records first edge).2,
        (each_population_pair_is_decoded_from_the_actual_records second edge).1,
        (each_population_pair_is_decoded_from_the_actual_records second edge).2,
        (same edge selected).1, (same edge selected).2]
      exact ⟨rfl, rfl⟩
    intro level
    fin_cases level
    · exact (pair 0 (Or.inl rfl)).1
    · exact (pair 0 (Or.inl rfl)).2
    · exact (pair 2 (Or.inr rfl)).1
    · exact (pair 2 (Or.inr rfl)).2
  · intro same edge _
    rw [(the_selected_record_times_measure_population_sum_and_difference first edge).2.1,
      (the_selected_record_times_measure_population_sum_and_difference second edge).2.1,
      (the_selected_record_times_measure_population_sum_and_difference first edge).2.2,
      (the_selected_record_times_measure_population_sum_and_difference second edge).2.2,
      same, same]
    exact ⟨rfl, rfl⟩

theorem complete_probe_records_agree_exactly_when_the_diagonals_agree
    (first second : Operator) :
    fullProbeAccess.recordAt () first = fullProbeAccess.recordAt () second ↔
      ∀ level, first level level = second level level := by
  constructor
  · intro same
    apply (two_disjoint_probes_at_two_times_determine_exactly_the_diagonal first second).mp
    intro edge _
    exact ⟨congrArg (fun record => (record edge 0).1) same,
      congrArg (fun record => (record edge (Real.pi / (2 * Real.log 2))).2) same⟩
  · intro same
    funext edge time
    change ((stateOrdered first edge time + stateReverseOrdered first edge time) / 2,
      if time < 0 then 0 else Complex.I * (stateOrdered first edge time - stateReverseOrdered first edge time)) =
      ((stateOrdered second edge time + stateReverseOrdered second edge time) / 2,
      if time < 0 then 0 else Complex.I * (stateOrdered second edge time - stateReverseOrdered second edge time))
    simp only [(every_state_has_the_same_two_line_diagonal_formula _ _ _).1,
      (every_state_has_the_same_two_line_diagonal_formula _ _ _).2, same]

theorem commuting_states_with_the_same_diagonal_are_equal
    (first second : Operator)
    (firstCommutes : first * hamiltonian = hamiltonian * first)
    (secondCommutes : second * hamiltonian = hamiltonian * second)
    (same : ∀ level, first level level = second level level) : first = second := by
  ext initial final
  by_cases equal : initial = final
  · subst final
    exact same initial
  · rw [commuting_with_this_hamiltonian_eliminates_every_off_diagonal_entry
      first firstCommutes initial final equal,
      commuting_with_this_hamiltonian_eliminates_every_off_diagonal_entry
      second secondCommutes initial final equal]

theorem a_commuting_state_is_gibbs_exactly_when_the_four_readings_match
    (state : Operator) (commutes : state * hamiltonian = hamiltonian * state) :
    (∀ edge : Fin 3, edge = 0 ∨ edge = 2 →
      (fullProbeAccess.recordAt () state edge 0).1 =
        (fullProbeAccess.recordAt () (density ensemble.density) edge 0).1 ∧
      (fullProbeAccess.recordAt () state edge (Real.pi / (2 * Real.log 2))).2 =
        (fullProbeAccess.recordAt () (density ensemble.density) edge (Real.pi / (2 * Real.log 2))).2) ↔
    state = density ensemble.density := by
  rw [two_disjoint_probes_at_two_times_determine_exactly_the_diagonal]
  exact ⟨commuting_states_with_the_same_diagonal_are_equal state (density ensemble.density)
    commutes (every_diagonal_state_commutes_with_the_same_hamiltonian _),
    fun same level => congrFun (congrFun same level) level⟩

theorem the_library_certifies_exactly_the_observed_energy_populations
    (actual : Operator) (positive : actual.PosSemidef) (normalized : Matrix.trace actual = 1) :
    fullProbeAccess.RecordConstrainsValueAt () (fullProbeAccess.recordAt () actual)
      (fun state => ∀ level, state level level = actual level level) := by
  refine ⟨⟨actual, ⟨positive, normalized⟩, rfl⟩, ?_⟩
  intro state compatible
  exact (complete_probe_records_agree_exactly_when_the_diagonals_agree state actual).mp compatible.2

theorem the_library_certifies_gibbs_conditionally_on_commutation :
    fullProbeAccess.RecordConstrainsValueAt ()
      (fullProbeAccess.recordAt () (density ensemble.density))
      (fun state => state * hamiltonian = hamiltonian * state → state = density ensemble.density) := by
  have admissible : (density ensemble.density).PosSemidef ∧
      Matrix.trace (density ensemble.density) = 1 := by
    rw [the_reference_population_is_the_actual_gibbs_density]
    exact admissible_populations_give_positive_unit_trace_states gibbs
      the_two_populations_are_strictly_positive_and_normalized.2.1
  apply fullProbeAccess.record_constraint_mono () _
    (fun state => ∀ level, state level level = density ensemble.density level level) _
    (the_library_certifies_exactly_the_observed_energy_populations _ admissible.1 admissible.2)
  intro state same commutes
  exact commuting_states_with_the_same_diagonal_are_equal state (density ensemble.density)
    commutes (every_diagonal_state_commutes_with_the_same_hamiltonian _) same

theorem equal_time_records_do_not_determine_even_stationary_populations :
    let candidate := density (![1 / 2, 3 / 10, 1 / 10, 1 / 10] : Population)
    candidate.PosSemidef ∧ Matrix.trace candidate = 1 ∧
    candidate * hamiltonian = hamiltonian * candidate ∧
    (∀ edge, fullProbeAccess.recordAt () candidate edge 0 =
      fullProbeAccess.recordAt () (density gibbs) edge 0) ∧
    (fullProbeAccess.recordAt () candidate 0 (Real.pi / (2 * Real.log 2))).2 ≠
      (fullProbeAccess.recordAt () (density gibbs) 0 (Real.pi / (2 * Real.log 2))).2 ∧
    candidate ≠ density ensemble.density := by
  let population : Population := ![1 / 2, 3 / 10, 1 / 10, 1 / 10]
  have admissible : Admissible population := by
    constructor
    · intro level
      fin_cases level <;> norm_num [population]
    · norm_num [population, Fin.sum_univ_succ]
  have physical := admissible_populations_give_positive_unit_trace_states population admissible
  refine ⟨physical.1, physical.2, every_diagonal_state_commutes_with_the_same_hamiltonian _,
    ?_, ?_, ?_⟩
  · intro edge
    change ((stateOrdered (density population) edge 0 + stateReverseOrdered (density population) edge 0) / 2,
      if (0 : Real) < 0 then 0 else
        Complex.I * (stateOrdered (density population) edge 0 - stateReverseOrdered (density population) edge 0)) =
      ((stateOrdered (density gibbs) edge 0 + stateReverseOrdered (density gibbs) edge 0) / 2,
      if (0 : Real) < 0 then 0 else
        Complex.I * (stateOrdered (density gibbs) edge 0 - stateReverseOrdered (density gibbs) edge 0))
    simp only [(every_state_has_the_same_two_line_diagonal_formula _ _ _).1,
      (every_state_has_the_same_two_line_diagonal_formula _ _ _).2]
    fin_cases edge <;>
      norm_num [density, population, gibbs, lower, upper, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Fin.ext_iff]
  · rw [(the_selected_record_times_measure_population_sum_and_difference _ _).2.2,
      (the_selected_record_times_measure_population_sum_and_difference _ _).2.2]
    norm_num [density, gibbs, lower, upper]
  · intro same
    have entry := congrFun (congrFun same 0) 0
    rw [the_reference_population_is_the_actual_gibbs_density] at entry
    norm_num [density, gibbs] at entry

theorem the_library_cannot_certify_commutation_from_gibbs_records :
    ¬fullProbeAccess.RecordConstrainsValueAt ()
      (fullProbeAccess.recordAt () (density ensemble.density))
      (fun state => state * hamiltonian = hamiltonian * state) := by
  rw [the_reference_population_is_the_actual_gibbs_density]
  intro constrained
  exact the_coherent_state_does_not_commute_with_the_hamiltonian
    (fullProbeAccess.record_constraint_holds_on_compatible_configuration () _ _ constrained coherent
      ⟨the_coherent_state_is_positive_and_normalized,
        all_resolved_noise_and_response_records_miss_the_coherence⟩)

namespace DescriptiveScope

open PhysicsLogic.Philosophy.DescriptiveCompleteness

theorem completeness_iff_nonempty_entry_scope_and_recovery
    (selected : Level × Level → Prop) (actual : Operator) :
    (entryDescription selected).CompleteAt (fullProbeAccess.recordAt () actual) actual ↔
      (actual.PosSemidef ∧ Matrix.trace actual = 1) ∧
        (∃ entry, selected entry) ∧
          ∀ candidate, candidate.PosSemidef → Matrix.trace candidate = 1 →
            fullProbeAccess.recordAt () candidate = fullProbeAccess.recordAt () actual →
              ∀ entry, selected entry →
                candidate entry.1 entry.2 = actual entry.1 entry.2 := by
  constructor
  · intro complete
    obtain ⟨entry, chosen, physical⟩ := complete.1
    refine ⟨physical, ⟨entry, chosen⟩, ?_⟩
    intro candidate positive normalized same entry selectedEntry
    exact (complete.2 entry ⟨selectedEntry, physical⟩).2 candidate
      ⟨⟨positive, normalized⟩, same⟩
  · rintro ⟨physical, ⟨entry, chosen⟩, recovers⟩
    refine ⟨⟨entry, chosen, physical⟩, ?_⟩
    intro entry admissible
    refine ⟨⟨actual, physical, rfl⟩, ?_⟩
    intro candidate compatible
    exact recovers candidate compatible.1.1 compatible.1.2 compatible.2 entry admissible.1

theorem all_energy_populations_are_descriptively_complete
    (actual : Operator) (positive : actual.PosSemidef)
    (normalized : Matrix.trace actual = 1) :
    (entryDescription (fun entry => entry.1 = entry.2)).CompleteAt
      (fullProbeAccess.recordAt () actual) actual := by
  apply (completeness_iff_nonempty_entry_scope_and_recovery _ actual).mpr
  refine ⟨⟨positive, normalized⟩, ⟨(0, 0), rfl⟩, ?_⟩
  intro candidate _ _ same entry diagonal
  rw [diagonal]
  exact (complete_probe_records_agree_exactly_when_the_diagonals_agree candidate actual).mp same _

theorem the_same_record_is_complete_for_populations_but_omits_coherence :
    let record := fullProbeAccess.recordAt () (density gibbs)
    (entryDescription (fun entry => entry.1 = entry.2)).CompleteAt record (density gibbs) ∧
      (entryDescription (fun _ => True)).IncompleteAt record (density gibbs) ∧
        ¬(entryDescription (fun _ => True)).CompleteAt record (density gibbs) := by
  dsimp only
  have physical := admissible_populations_give_positive_unit_trace_states gibbs
    the_two_populations_are_strictly_positive_and_normalized.2.1
  have omission : (entryDescription (fun _ => True)).IncompleteAt
      (fullProbeAccess.recordAt () (density gibbs)) (density gibbs) := by
    refine ⟨(0, 2), ⟨True.intro, physical⟩, ?_⟩
    intro constrained
    have same := constrained.2 coherent
      ⟨the_coherent_state_is_positive_and_normalized,
        all_resolved_noise_and_response_records_miss_the_coherence⟩
    change coherent 0 2 = density gibbs 0 2 at same
    norm_num [coherent, density, Matrix.single_apply, Matrix.diagonal_apply, Fin.ext_iff] at same
  exact ⟨all_energy_populations_are_descriptively_complete _ physical.1 physical.2,
    omission, incompleteness_excludes_completeness _ _ _ omission⟩

theorem empty_entry_scope_is_neither_complete_nor_incomplete :
    let record := fullProbeAccess.recordAt () (density gibbs)
    (∃ candidate, fullProbeAccess.RecordFiberAt () record candidate) ∧
      ¬(entryDescription (fun _ => False)).CompleteAt record (density gibbs) ∧
        ¬(entryDescription (fun _ => False)).IncompleteAt record (density gibbs) := by
  dsimp only
  refine ⟨⟨density gibbs, admissible_populations_give_positive_unit_trace_states gibbs
    the_two_populations_are_strictly_positive_and_normalized.2.1, rfl⟩, ?_, ?_⟩
  · apply (not_complete_iff_empty_or_omitted _ _ _).mpr
    exact Or.inl (fun _ admissible => admissible.1)
  · rintro ⟨_, admissible, _⟩
    exact admissible.1

end DescriptiveScope

namespace Calibration

/-!
Callen-Welton (1951), (2.1), (2.15), (3.1)-(3.5) uses the same Q in the
perturbation and fluctuations (Q-dot has additional frequency factors).
This finite diagnostic instead permits distinct positive real detector and
drive gains. Response is to +V(t) B with observed A, hbar = 1. These are
exact coordinate correlations, not the paper's impedance/force spectrum,
finite measurement estimates, or a converse attributed to the authors.
-/

structure Configuration where
  state : Operator
  detectorGain : Fin 3 → Real
  driveGain : Fin 3 → Real

def detector (c : Configuration) (edge : Fin 3) : Operator :=
  (c.detectorGain edge : Complex) • probe edge

def drive (c : Configuration) (edge : Fin 3) : Operator :=
  (c.driveGain edge : Complex) • probe edge

def records (c : Configuration) (edge : Fin 3) (time : Real) : Complex × Complex :=
  ((Matrix.trace (c.state * detector c edge * evolved (detector c edge) time) +
      Matrix.trace (c.state * evolved (detector c edge) time * detector c edge)) / 2,
    if time < 0 then 0 else Complex.I *
      (Matrix.trace (c.state * drive c edge * evolved (detector c edge) time) -
        Matrix.trace (c.state * evolved (detector c edge) time * drive c edge)))

def access :
    RecordAccessContext Configuration Unit (Fin 3 → Real → Complex × Complex) Operator where
  admissible := fun c => c.state.PosSemidef ∧ Matrix.trace c.state = 1 ∧
    c.state * hamiltonian = hamiltonian * c.state ∧
    (∀ edge, 0 < c.detectorGain edge) ∧ (∀ edge, 0 < c.driveGain edge)
  recordAt := fun _ => records
  valueAt := Configuration.state

def reference : Configuration := ⟨density gibbs, fun _ => 1, fun _ => 1⟩

def differentPopulation : Population := ![27 / 40, 9 / 40, 3 / 40, 1 / 40]

def alternativeGain (edge : Fin 3) : Real :=
  Real.sqrt ((![8 / 9, 4 / 3, 2] : Fin 3 → Real) edge)

def miscalibrated : Configuration :=
  ⟨density differentPopulation, alternativeGain, fun edge => (2 / 3) * alternativeGain edge⟩

theorem real_gains_preserve_hermitian_probes (c : Configuration) (edge : Fin 3) :
    (detector c edge).IsHermitian ∧ (drive c edge).IsHermitian := by
  constructor <;>
    simp [detector, drive, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      (each_probe_is_hermitian edge).eq]

theorem actual_trace_records_scale_quadratically_and_bilinearly
    (c : Configuration) (edge : Fin 3) (time : Real) :
    records c edge time =
      ((c.detectorGain edge : Complex)^2 * (fullProbeAccess.recordAt () c.state edge time).1,
        ((c.detectorGain edge * c.driveGain edge : Real) : Complex) *
          (fullProbeAccess.recordAt () c.state edge time).2) := by
  have linear (gain : Complex) : evolved (gain • probe edge) time = gain • evolved (probe edge) time := by
    simp [evolved]
  simp only [records, detector, drive, linear, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, fullProbeAccess, stateOrdered, stateReverseOrdered,
    Complex.ofReal_mul]
  apply Prod.ext
  · dsimp
    ring
  · dsimp
    split_ifs <;> ring

theorem the_two_readings_retain_the_relative_gain
    (c : Configuration) (edge : Fin 3) :
    (records c edge 0).1 = (c.detectorGain edge : Complex)^2 *
      (c.state (lower edge) (lower edge) + c.state (upper edge) (upper edge)) ∧
    (records c edge (Real.pi / (2 * Real.log 2))).2 =
      ((c.detectorGain edge * c.driveGain edge : Real) : Complex) *
        (2 * (c.state (upper edge) (upper edge) - c.state (lower edge) (lower edge))) := by
  simp [actual_trace_records_scale_quadratically_and_bilinearly,
    (the_selected_record_times_measure_population_sum_and_difference _ _).2.1,
    (the_selected_record_times_measure_population_sum_and_difference _ _).2.2]

theorem matched_nonzero_gain_cancels_exactly_in_the_balance_test
    (c : Configuration) (edge : Fin 3)
    (nonzero : c.detectorGain edge ≠ 0) (matched : c.driveGain edge = c.detectorGain edge) :
    (records c edge (Real.pi / (2 * Real.log 2))).2 =
      -(2 / 3 : Complex) * (records c edge 0).1 ↔
    c.state (upper edge) (upper edge) = (1 / 2 : Complex) * c.state (lower edge) (lower edge) := by
  rw [(the_two_readings_retain_the_relative_gain c edge).1,
    (the_two_readings_retain_the_relative_gain c edge).2, matched, Complex.ofReal_mul]
  have gainNonzero : (c.detectorGain edge : Complex)^2 ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr nonzero)
  constructor
  · intro equation
    have cancelled : 2 * (c.state (upper edge) (upper edge) - c.state (lower edge) (lower edge)) =
        -(2 / 3 : Complex) * (c.state (lower edge) (lower edge) + c.state (upper edge) (upper edge)) := by
      apply mul_left_cancel₀ gainNonzero
      linear_combination equation
    linear_combination (3 / 8 : Complex) * cancelled
  · intro balance
    rw [balance]
    ring

theorem normalized_commuting_states_are_identified_without_absolute_gain_calibration
    (c : Configuration) (positive : c.state.PosSemidef) (normalized : Matrix.trace c.state = 1)
    (commutes : c.state * hamiltonian = hamiltonian * c.state)
    (nonzero : ∀ edge, c.detectorGain edge ≠ 0)
    (matched : ∀ edge, c.driveGain edge = c.detectorGain edge) :
    (∀ edge, (records c edge (Real.pi / (2 * Real.log 2))).2 =
      -(2 / 3 : Complex) * (records c edge 0).1) ↔ c.state = density ensemble.density := by
  constructor
  · intro readings
    apply a_commuting_density_with_all_resolved_balances_is_gibbs _ positive normalized commutes
    intro edge
    have balance := congrArg Complex.re
      ((matched_nonzero_gain_cancels_exactly_in_the_balance_test c edge (nonzero edge) (matched edge)).mp
        (readings edge))
    change backwardLine (fun level => (c.state level level).re) edge =
      (1 / 2) * forwardLine (fun level => (c.state level level).re) edge
    rw [(the_transition_weights_are_actual_populations _ _).1,
      (the_transition_weights_are_actual_populations _ _).2]
    simpa using balance
  · intro same edge
    apply (matched_nonzero_gain_cancels_exactly_in_the_balance_test c edge (nonzero edge) (matched edge)).mpr
    rw [same, the_reference_population_is_the_actual_gibbs_density]
    fin_cases edge <;> norm_num [density, gibbs, lower, upper, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff]

theorem reference_and_alternative_are_stationary_positive_normalized_with_positive_gains :
    access.admissible reference ∧ access.admissible miscalibrated := by
  have populationPositive : ∀ level, 0 < differentPopulation level := by
    intro level
    fin_cases level <;> norm_num [differentPopulation]
  have populationNormalized : ∑ level, differentPopulation level = 1 := by
    norm_num [differentPopulation, Fin.sum_univ_succ]
  have alternativePhysical := admissible_populations_give_positive_unit_trace_states differentPopulation
    ⟨fun level => (populationPositive level).le, populationNormalized⟩
  have gainPositive : ∀ edge, 0 < alternativeGain edge := by
    intro edge
    apply Real.sqrt_pos.mpr
    fin_cases edge <;> norm_num
  have referencePhysical := admissible_populations_give_positive_unit_trace_states gibbs
    the_two_populations_are_strictly_positive_and_normalized.2.1
  exact ⟨⟨referencePhysical.1, referencePhysical.2,
      every_diagonal_state_commutes_with_the_same_hamiltonian _, by norm_num [reference], by norm_num [reference]⟩,
    ⟨alternativePhysical.1, alternativePhysical.2,
      every_diagonal_state_commutes_with_the_same_hamiltonian _, gainPositive,
      fun edge => mul_pos (by norm_num) (gainPositive edge)⟩⟩

theorem all_time_records_depend_on_two_gain_weighted_population_combinations
    (c : Configuration) (edge : Fin 3) (time : Real) :
    records c edge time =
      ((c.detectorGain edge : Complex)^2 *
        (c.state (lower edge) (lower edge) + c.state (upper edge) (upper edge)) *
        ((Complex.exp (Complex.I * (Real.log 2 * time : Real)) +
          Complex.exp (-Complex.I * (Real.log 2 * time : Real))) / 2),
      if time < 0 then 0 else Complex.I *
        (((c.detectorGain edge * c.driveGain edge : Real) : Complex) *
          (c.state (lower edge) (lower edge) - c.state (upper edge) (upper edge))) *
          (Complex.exp (Complex.I * (Real.log 2 * time : Real)) -
            Complex.exp (-Complex.I * (Real.log 2 * time : Real)))) := by
  rw [actual_trace_records_scale_quadratically_and_bilinearly]
  simp only [fullProbeAccess,
    (every_state_has_the_same_two_line_diagonal_formula _ _ _).1,
    (every_state_has_the_same_two_line_diagonal_formula _ _ _).2]
  apply Prod.ext
  · dsimp
    ring
  · dsimp
    split_ifs <;> ring

theorem all_three_complete_records_agree_despite_relative_miscalibration :
    records reference = records miscalibrated := by
  have squares (edge : Fin 3) : (alternativeGain edge : Complex)^2 =
      (((![8 / 9, 4 / 3, 2] : Fin 3 → Real) edge : Real) : Complex) := by
    rw [← Complex.ofReal_pow]
    congr 1
    apply Real.sq_sqrt
    fin_cases edge <;> norm_num
  funext edge time
  rw [all_time_records_depend_on_two_gain_weighted_population_combinations,
    all_time_records_depend_on_two_gain_weighted_population_combinations]
  have weighted :
      (miscalibrated.detectorGain edge : Complex)^2 *
        (miscalibrated.state (lower edge) (lower edge) + miscalibrated.state (upper edge) (upper edge)) =
        reference.state (lower edge) (lower edge) + reference.state (upper edge) (upper edge) ∧
      ((miscalibrated.detectorGain edge * miscalibrated.driveGain edge : Real) : Complex) *
        (miscalibrated.state (lower edge) (lower edge) - miscalibrated.state (upper edge) (upper edge)) =
        reference.state (lower edge) (lower edge) - reference.state (upper edge) (upper edge) := by
    simp only [miscalibrated, reference, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    have product : (alternativeGain edge : Complex) * ((2 / 3 : Complex) * alternativeGain edge) =
        (2 / 3 : Complex) * (alternativeGain edge : Complex)^2 := by ring
    rw [product, squares]
    fin_cases edge <;> norm_num [density, differentPopulation, gibbs, lower, upper,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff]
  rw [weighted.1, weighted.2]
  simp [reference]

theorem every_reference_channel_has_nonzero_noise_and_response (edge : Fin 3) :
    (records reference edge 0).1 ≠ 0 ∧
    (records reference edge (Real.pi / (2 * Real.log 2))).2 ≠ 0 := by
  rw [(the_two_readings_retain_the_relative_gain reference edge).1,
    (the_two_readings_retain_the_relative_gain reference edge).2]
  fin_cases edge <;> norm_num [reference, density, gibbs, lower, upper,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff]

theorem the_alternative_state_is_not_gibbs_at_the_declared_temperature :
    miscalibrated.state ≠ density ensemble.density := by
  intro same
  have entry := congrFun (congrFun same 0) 0
  rw [the_reference_population_is_the_actual_gibbs_density] at entry
  norm_num [miscalibrated, differentPopulation, density, gibbs] at entry

theorem the_library_cannot_recover_the_state_with_uncertain_relative_gains :
    ¬∃ state, access.RecordDeterminesValueAt () (records reference) state := by
  apply access.ambiguous_record_does_not_determine_a_value () reference miscalibrated
    reference_and_alternative_are_stationary_positive_normalized_with_positive_gains.1
    reference_and_alternative_are_stationary_positive_normalized_with_positive_gains.2
    all_three_complete_records_agree_despite_relative_miscalibration
  intro same
  apply the_alternative_state_is_not_gibbs_at_the_declared_temperature
  simpa only [access, reference, the_reference_population_is_the_actual_gibbs_density] using same.symm

theorem the_library_cannot_certify_gibbs_with_uncertain_relative_gains :
    ¬access.RecordConstrainsValueAt () (records reference) (fun state => state = density ensemble.density) := by
  intro certified
  exact the_alternative_state_is_not_gibbs_at_the_declared_temperature
    (access.record_constraint_holds_on_compatible_configuration () _ _ certified miscalibrated
      ⟨reference_and_alternative_are_stationary_positive_normalized_with_positive_gains.2,
        all_three_complete_records_agree_despite_relative_miscalibration.symm⟩)

end Calibration

/-!
The complete ordered cross-correlations of the same three adjacent probes
recover the two even-separation blocks, not the full density matrix. Parity
below means level-index parity, not spatial inversion or superselection. Time is
measured from a fixed preparation at zero. These are exact uncentered operator
products, not a stationary response formula or sequential outcome probabilities.
Kubo 1957, p. 578, (4.4), explicitly separates operator correlations from actual
observed two-time values when measurement disturbance matters. The following
finite inference diagnostic is not a converse or tomography claim of that paper.
-/
namespace CrossProbeScope

def records (state : Operator) (first second : Fin 3) (time : Real) : Complex :=
  Matrix.trace (state * probe first * evolved (probe second) time)

def access : RecordAccessContext Operator Unit (Fin 3 → Fin 3 → Real → Complex) Operator where
  admissible := fun state => state.PosSemidef ∧ Matrix.trace state = 1
  recordAt := fun _ => records
  valueAt := id

def hidden : Operator :=
  density gibbs + Matrix.single 0 3 (1 / 60) + Matrix.single 3 0 (1 / 60)

def outerProbe : Operator := Matrix.single 0 3 1 + Matrix.single 3 0 1

theorem complete_cross_records_agree_exactly_on_even_separation_entries
    (first second : Operator) :
    records first = records second ↔
      ∀ initial final : Level, initial.val % 2 = final.val % 2 →
        first initial final = second initial final := by
  constructor
  · intro same
    have self : ∀ edge time, stateOrdered first edge time = stateOrdered second edge time :=
      fun edge time => congrArg (fun record => record edge edge time) same
    have reverse : ∀ edge time,
        stateReverseOrdered first edge time = stateReverseOrdered second edge time := by
      intro edge time
      have atNegative := self edge (-time)
      rw [(every_state_has_the_same_two_line_diagonal_formula _ _ _).1,
        (every_state_has_the_same_two_line_diagonal_formula _ _ _).1] at atNegative
      rw [(every_state_has_the_same_two_line_diagonal_formula _ _ _).2,
        (every_state_has_the_same_two_line_diagonal_formula _ _ _).2]
      simpa only [mul_neg, Complex.ofReal_neg, neg_mul, neg_neg] using atNegative
    have diagonal : ∀ level, first level level = second level level := by
      apply (complete_probe_records_agree_exactly_when_the_diagonals_agree first second).mp
      funext edge time
      change ((stateOrdered first edge time + stateReverseOrdered first edge time) / 2,
        if time < 0 then 0 else Complex.I * (stateOrdered first edge time - stateReverseOrdered first edge time)) = _
      rw [self, reverse]
      rfl
    have atZero (a b : Fin 3) := congrArg (fun record => record a b 0) same
    have e20 := atZero 0 1
    have e02 := atZero 1 0
    have e31 := atZero 1 2
    have e13 := atZero 2 1
    have probes (edge : Fin 3) : probe edge =
        Matrix.single (lower edge) (upper edge) (1 : Complex) + Matrix.single (upper edge) (lower edge) 1 := by
      ext initial final
      fin_cases edge <;> fin_cases initial <;> fin_cases final <;>
        norm_num [probe, lower, upper, Matrix.single, Fin.ext_iff]
    have products :
        probe 0 * probe 1 = Matrix.single (0 : Level) 2 (1 : Complex) ∧
        probe 1 * probe 0 = Matrix.single (2 : Level) 0 (1 : Complex) ∧
        probe 1 * probe 2 = Matrix.single (1 : Level) 3 (1 : Complex) ∧
        probe 2 * probe 1 = Matrix.single (3 : Level) 1 (1 : Complex) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [probes, probes] <;>
        simp only [show lower 0 = (0 : Level) from rfl, show upper 0 = (1 : Level) from rfl,
          show lower 1 = (1 : Level) from rfl, show upper 1 = (2 : Level) from rfl,
          show lower 2 = (2 : Level) from rfl, show upper 2 = (3 : Level) from rfl] <;>
        norm_num [add_mul, mul_add, Matrix.single_mul_single_same,
          Matrix.single_mul_single_of_ne, Fin.ext_iff]
    simp only [records, evolved, propagator, mul_zero, Complex.ofReal_zero, neg_zero,
      Complex.exp_zero, Matrix.diagonal_one, one_mul, mul_one, Matrix.mul_assoc,
      products.1, products.2.1, products.2.2.1, products.2.2.2,
      Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at e20 e02 e31 e13
    intro initial final parity
    fin_cases initial <;> fin_cases final <;> norm_num at parity <;>
      first | exact diagonal _ | exact e20 | exact e02 | exact e31 | exact e13
  · intro same
    have diagonal := fun level => same level level rfl
    have e02 := same 0 2 (by decide)
    have e20 := same 2 0 (by decide)
    have e13 := same 1 3 (by decide)
    have e31 := same 3 1 (by decide)
    funext a b time
    simp only [records, the_actual_matrix_evolution_is_the_public_energy_formula]
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.trace, Matrix.mul_apply, CanonicalEnsemble.heisenbergMatrix,
        probe, lower, upper, energy, Fin.sum_univ_succ, diagonal, e02, e20, e13, e31]

theorem cross_records_retain_more_information_than_all_autocorrelations :
    fullProbeAccess.recordAt () coherent = fullProbeAccess.recordAt () (density gibbs) ∧
      records coherent ≠ records (density gibbs) := by
  refine ⟨all_resolved_noise_and_response_records_miss_the_coherence, ?_⟩
  intro same
  have entry := (complete_cross_records_agree_exactly_on_even_separation_entries _ _).mp same
    0 2 (by decide)
  norm_num [coherent, density, Matrix.single, Fin.ext_iff] at entry

theorem the_library_certifies_the_actual_even_separation_entries
    (actual : Operator) (positive : actual.PosSemidef) (normalized : Matrix.trace actual = 1) :
    access.RecordConstrainsValueAt () (records actual)
      (fun state => ∀ initial final : Level, initial.val % 2 = final.val % 2 →
        state initial final = actual initial final) := by
  refine ⟨⟨actual, ⟨positive, normalized⟩, rfl⟩, ?_⟩
  intro candidate compatible
  exact (complete_cross_records_agree_exactly_on_even_separation_entries candidate actual).mp compatible.2

theorem absence_of_cross_parity_coherence_makes_the_record_complete
    (first second : Operator)
    (firstBlocks : ∀ initial final : Level, initial.val % 2 ≠ final.val % 2 → first initial final = 0)
    (secondBlocks : ∀ initial final : Level, initial.val % 2 ≠ final.val % 2 → second initial final = 0) :
    records first = records second ↔ first = second := by
  constructor
  · intro same
    have entries := (complete_cross_records_agree_exactly_on_even_separation_entries _ _).mp same
    ext initial final
    by_cases parity : initial.val % 2 = final.val % 2
    · exact entries initial final parity
    · rw [firstBlocks initial final parity, secondBlocks initial final parity]
  · exact congrArg records

theorem the_conditional_recovery_includes_an_actual_nonstationary_state :
    coherent.PosSemidef ∧ Matrix.trace coherent = 1 ∧
      propagator (Real.pi / (2 * Real.log 2)) * coherent *
        propagator (-(Real.pi / (2 * Real.log 2))) ≠ coherent ∧
      access.RecordConstrainsValueAt () (records coherent)
        (fun state => (∀ initial final : Level, initial.val % 2 ≠ final.val % 2 →
          state initial final = 0) → state = coherent) := by
  have blocks : ∀ initial final : Level, initial.val % 2 ≠ final.val % 2 →
      coherent initial final = 0 := by
    intro initial final different
    fin_cases initial <;> fin_cases final <;> norm_num at different <;>
      norm_num [coherent, density, Matrix.single, Fin.ext_iff]
  refine ⟨the_coherent_state_is_positive_and_normalized.1,
    the_coherent_state_is_positive_and_normalized.2,
    the_coherent_state_changes_at_a_positive_time.2, ?_⟩
  apply access.record_constraint_mono () _ _ _
    (the_library_certifies_the_actual_even_separation_entries coherent
      the_coherent_state_is_positive_and_normalized.1 the_coherent_state_is_positive_and_normalized.2)
  intro state entries stateBlocks
  exact (absence_of_cross_parity_coherence_makes_the_record_complete state coherent stateBlocks blocks).mp
    ((complete_cross_records_agree_exactly_on_even_separation_entries _ _).mpr entries)

theorem the_hidden_coherence_is_positive_and_normalized :
    hidden.PosSemidef ∧ Matrix.trace hidden = 1 := by
  let residual : Population := ![31 / 60, 4 / 15, 2 / 15, 1 / 20]
  let vector : Level → Complex := ![1, 0, 0, 1]
  have diagonalPositive : (density residual).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro level
    apply Complex.zero_le_real.mpr
    fin_cases level <;> norm_num [residual]
  have rankOnePositive : ((1 / 60 : Complex) • Matrix.vecMulVec vector (star vector)).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star vector).smul (by norm_num [Complex.le_def])
  have decomposition : hidden =
      density residual + (1 / 60 : Complex) • Matrix.vecMulVec vector (star vector) := by
    ext initial final
    fin_cases initial <;> fin_cases final <;>
      norm_num [hidden, density, gibbs, residual, vector, Matrix.single, Matrix.vecMulVec, Fin.ext_iff]
  refine ⟨decomposition ▸ diagonalPositive.add rankOnePositive, ?_⟩
  rw [hidden, Matrix.trace_add, Matrix.trace_add]
  norm_num [Matrix.trace_single_eq_of_ne, density, Matrix.trace_diagonal, gibbs, Fin.sum_univ_succ, Fin.ext_iff]

theorem all_cross_records_still_miss_a_positive_nongibbs_coherence :
    records hidden = records (density gibbs) ∧ hidden ≠ density ensemble.density := by
  constructor
  · apply (complete_cross_records_agree_exactly_on_even_separation_entries _ _).mpr
    intro initial final parity
    fin_cases initial <;> fin_cases final <;> norm_num at parity <;>
      norm_num [hidden, density, Matrix.single, Fin.ext_iff]
  · intro same
    have entry := congrFun (congrFun same 0) 3
    norm_num [hidden, density, Matrix.single, Fin.ext_iff] at entry

theorem the_missing_coherence_has_an_independent_hermitian_readout :
    outerProbe.IsHermitian ∧ Matrix.trace (hidden * outerProbe) = (1 / 30 : Complex) ∧
      Matrix.trace (density gibbs * outerProbe) = 0 ∧
      ∀ edge time, Matrix.trace (hidden * evolved (probe edge) time) = 0 ∧
        Matrix.trace (density gibbs * evolved (probe edge) time) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext initial final
    fin_cases initial <;> fin_cases final <;>
      norm_num [outerProbe, Matrix.conjTranspose_apply, Matrix.single, Fin.ext_iff]
  · rw [outerProbe, Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_single, Matrix.trace_mul_single]
    norm_num [hidden, density, Matrix.single, Fin.ext_iff]
  · rw [outerProbe, Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_single, Matrix.trace_mul_single]
    norm_num [density, Matrix.diagonal_apply, Fin.ext_iff]
  · intro edge time
    have diagonalMean (population : Population) :
        Matrix.trace (density population * evolved (probe edge) time) = 0 := by
      rw [the_actual_matrix_evolution_is_the_public_energy_formula]
      simp only [density, Matrix.diagonal_mul, Matrix.trace, Matrix.diag]
      have zero (level : Level) : probe edge level level = 0 := by
        fin_cases edge <;> fin_cases level <;> norm_num [probe, lower, upper, Fin.ext_iff]
      simp [CanonicalEnsemble.heisenbergMatrix, zero]
    refine ⟨?_, diagonalMean gibbs⟩
    rw [hidden, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      diagonalMean, Matrix.trace_single_mul, Matrix.trace_single_mul]
    simp only [the_actual_matrix_evolution_is_the_public_energy_formula]
    fin_cases edge <;>
      norm_num [CanonicalEnsemble.heisenbergMatrix, probe, lower, upper, Fin.sum_univ_succ, Fin.ext_iff]

theorem the_library_rejects_full_state_recovery_from_all_cross_records :
    ¬∃ state, access.RecordDeterminesValueAt () (records (density gibbs)) state := by
  apply access.ambiguous_record_does_not_determine_a_value () (density gibbs) hidden
    (admissible_populations_give_positive_unit_trace_states gibbs
      the_two_populations_are_strictly_positive_and_normalized.2.1)
    the_hidden_coherence_is_positive_and_normalized
    all_cross_records_still_miss_a_positive_nongibbs_coherence.1.symm
  intro same
  apply all_cross_records_still_miss_a_positive_nongibbs_coherence.2
  simpa only [access, the_reference_population_is_the_actual_gibbs_density] using same.symm

end CrossProbeScope
end
end PhysicsLogicConsumer.ThermalProbeCompleteness
