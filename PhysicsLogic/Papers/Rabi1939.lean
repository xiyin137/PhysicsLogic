import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.MathematicsAndNature
import PhysicsLogic.Philosophy.Observability
import PhysicsLogic.Philosophy.OperationalValue
import PhysicsLogic.Paradigm.ExperimentalInference
import PhysicsLogic.Paradigm.UncertaintyAssessment
import PhysicsLogic.Framework.ResonantTransitionSpectroscopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Formal Logic of Rabi et al. 1939

This module parses the complete Rabi-Millman-Kusch-Zacharias molecular-beam
resonance paper. It separates resonant transition dynamics, gradient-field
refocusing and detector readout, calibration, cross-molecule isotope
assignment, magnetic-moment extraction, precision scope, and the qualified
comparison with hyperfine-based theory.

The transition formulas, apparatus calibrations, isotope assignments,
moment calculations, uncertainty estimates, and theoretical comparisons
remain explicit proposition-valued paper-local inputs. Lean checks their
logical composition and three justified philosophy-layer realizations.

The source-sensitive shared adapter starts from raw weak-drive, gradient-
refocusing, calibration, cross-molecule assignment, and Li-7 formula
conditions. It constructs every established spectroscopy stage internally
rather than accepting the complete paper conclusion.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Rabi1939

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.MathematicsAndNature
open PhysicsLogic.Philosophy.Observability
open PhysicsLogic.Philosophy.OperationalValue
open PhysicsLogic.Paradigm.ExperimentalInference
open PhysicsLogic.Paradigm.UncertaintyAssessment
open PhysicsLogic.Framework

universe
  uState uNucleus uMolecule uRegion uField uFieldValue uAngularMomentum
  uFrequency uProbability uSignal uCurve uRatio uGFactor uSpin uMoment
  uObservation uCalibration uUncertainty uQuantity uFormula uProcedure
  uApparatus uAgent uRegime

inductive RabiAlternative where
  | physicalEffect
  | experimentalError
deriving DecidableEq, Repr

inductive RabiReadoutAlternative where
  | uncontrolledPathTransition
deriving DecidableEq, Repr

inductive RabiControlResult where
  | strongFieldSuppression
deriving DecidableEq, Repr

inductive RabiSpectroscopyTheory where
  | molecularBeamMagneticResonance
deriving DecidableEq, Repr

inductive RabiSpectroscopyWorld where
  | lithiumBeamResonanceApparatus
deriving DecidableEq, Repr

/-- The paper-local source of Rabi's selected spectroscopy extraction. -/
inductive RabiResonantSpectroscopyDerivation where
  | singleRegionGradientRefocusingAndCrossMoleculeMomentExtraction
deriving DecidableEq, Repr

/-!
Finite magnetic sublevels and the source-reconstructed Majorana transition
kernel. Majorana 1932, p. 45, equation (4), supplies the factorial formula;
the distinct Rabi 1937 and 1939 printings are retained as explicit diagnostics.
The polynomial agrees on the tangent domain and includes its endpoint.
-/

namespace MagneticSublevels

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

noncomputable section

abbrev Sublevel (twiceSpin : Nat) := Fin (twiceSpin + 1)

def magneticQuantumNumber (twiceSpin : Nat) (level : Sublevel twiceSpin) : Real :=
  (twiceSpin : Real) / 2 - level.val

theorem magnetic_sublevels_lie_between_minus_and_plus_spin
    (twiceSpin : Nat) (level : Sublevel twiceSpin) :
    -(twiceSpin : Real) / 2 ≤ magneticQuantumNumber twiceSpin level ∧
      magneticQuantumNumber twiceSpin level ≤ (twiceSpin : Real) / 2 := by
  have upper : level.val ≤ twiceSpin := Nat.lt_succ_iff.mp level.isLt
  have upperReal : (level.val : Real) ≤ twiceSpin := by exact_mod_cast upper
  have lowerReal : (0 : Real) ≤ level.val := Nat.cast_nonneg _
  dsimp [magneticQuantumNumber]
  constructor <;> linarith

theorem equal_magnetic_quantum_numbers_are_the_same_sublevel
    (twiceSpin : Nat) (initial final : Sublevel twiceSpin) :
    magneticQuantumNumber twiceSpin initial = magneticQuantumNumber twiceSpin final ↔ initial = final := by
  constructor
  · intro equal
    apply Fin.ext
    have values : (initial.val : Real) = final.val := by
      dsimp [magneticQuantumNumber] at equal
      linarith
    exact_mod_cast values
  · rintro rfl
    rfl

def magneticProjection (twiceSpin : Nat) (signedMoment : Real)
    (level : Sublevel twiceSpin) : Real :=
  signedMoment / ((twiceSpin : Real) / 2) * magneticQuantumNumber twiceSpin level

theorem a_nonzero_moment_distinguishes_every_magnetic_sublevel
    (twiceSpin : Nat) (positiveSpin : 0 < twiceSpin) (signedMoment : Real)
    (nonzeroMoment : signedMoment ≠ 0) (initial final : Sublevel twiceSpin) :
    magneticProjection twiceSpin signedMoment initial = magneticProjection twiceSpin signedMoment final ↔
      initial = final := by
  have spinNonzero : (twiceSpin : Real) / 2 ≠ 0 := by positivity
  rw [magneticProjection, magneticProjection,
    mul_right_inj' (div_ne_zero nonzeroMoment spinNonzero)]
  exact equal_magnetic_quantum_numbers_are_the_same_sublevel twiceSpin initial final

-- Majorana 1932, original p. 45, equation (4). Rabi 1939 equation (3)
-- drops one factorial; Rabi 1937 equation (17) changes another factorial index.
-- J=N/2, m=J-i, m'=J-j. The filter prevents saturated Nat subtraction
-- from pretending that a negative factorial index is an admissible term.
def admissibleTerms (twiceSpin : Nat) (initial final : Sublevel twiceSpin) : Finset Nat :=
  (Finset.range (twiceSpin + 1)).filter fun term =>
    final.val ≤ term + initial.val ∧ term + initial.val ≤ twiceSpin ∧ term ≤ final.val

def factorialFactor (twiceSpin : Nat) (initial final : Sublevel twiceSpin) : Real :=
  ((Nat.factorial (twiceSpin - initial.val) * Nat.factorial initial.val *
    Nat.factorial (twiceSpin - final.val) * Nat.factorial final.val : Nat) : Real)

def denominator (twiceSpin : Nat) (initial final : Sublevel twiceSpin) (term : Nat) : Real :=
  ((Nat.factorial term * Nat.factorial (term + initial.val - final.val) *
    Nat.factorial (twiceSpin - initial.val - term) * Nat.factorial (final.val - term) : Nat) : Real)

def sinePower (initial final term : Nat) : Nat := 2 * term + initial - final

def polynomialTerm (twiceSpin : Nat) (cosine sine : Real)
    (initial final : Sublevel twiceSpin) (term : Nat) : Real :=
  (-1 : Real) ^ term *
    cosine ^ (twiceSpin - sinePower initial.val final.val term) *
    sine ^ sinePower initial.val final.val term /
      denominator twiceSpin initial final term

def probability (twiceSpin : Nat) (cosine sine : Real)
    (initial final : Sublevel twiceSpin) : Real :=
  factorialFactor twiceSpin initial final *
    (∑ term ∈ admissibleTerms twiceSpin initial final,
      polynomialTerm twiceSpin cosine sine initial final term) ^ 2

def majoranaTangentProbability (twiceSpin : Nat) (cosine sine : Real)
    (initial final : Sublevel twiceSpin) : Real :=
  cosine ^ (2 * twiceSpin) * factorialFactor twiceSpin initial final *
    (∑ term ∈ admissibleTerms twiceSpin initial final,
      (-1 : Real) ^ term * (sine / cosine) ^ sinePower initial.val final.val term /
        denominator twiceSpin initial final term) ^ 2

def rabi1939PrintedDenominator (twiceSpin : Nat)
    (initial final : Sublevel twiceSpin) (term : Nat) : Real :=
  ((Nat.factorial term * (term + initial.val - final.val) *
    Nat.factorial (twiceSpin - initial.val - term) * Nat.factorial (final.val - term) : Nat) : Real)

def Rabi1939PrintedExpressionDefinedAt (twiceSpin : Nat) (cosine : Real)
    (initial final : Sublevel twiceSpin) : Prop :=
  cosine ≠ 0 ∧ ∀ term ∈ admissibleTerms twiceSpin initial final,
    rabi1939PrintedDenominator twiceSpin initial final term ≠ 0

-- Lean's division by zero gives a totalized expression. It is not a
-- physical interpretation of an undefined quotient in the original print.
def rabi1939TotalizedPrintedProbability (twiceSpin : Nat) (cosine sine : Real)
    (initial final : Sublevel twiceSpin) : Real :=
  cosine ^ (2 * twiceSpin) * factorialFactor twiceSpin initial final *
    (∑ term ∈ admissibleTerms twiceSpin initial final,
      (-1 : Real) ^ term * (sine / cosine) ^ sinePower initial.val final.val term /
        rabi1939PrintedDenominator twiceSpin initial final term) ^ 2

def rabi1937PrintedAdmissibleTerms (twiceSpin : Nat)
    (initial final : Sublevel twiceSpin) : Finset Nat :=
  (Finset.range (twiceSpin + 1)).filter fun term =>
    final.val ≤ term + initial.val ∧ term ≤ initial.val ∧ term ≤ final.val

def rabi1937PrintedDenominator (twiceSpin : Nat)
    (initial final : Sublevel twiceSpin) (term : Nat) : Real :=
  ((Nat.factorial term * Nat.factorial (term + initial.val - final.val) *
    Nat.factorial (initial.val - term) * Nat.factorial (final.val - term) : Nat) : Real)

def rabi1937FiniteSupportPrintedProbability (twiceSpin : Nat) (cosine sine : Real)
    (initial final : Sublevel twiceSpin) : Real :=
  cosine ^ (2 * twiceSpin) * factorialFactor twiceSpin initial final *
    (∑ term ∈ rabi1937PrintedAdmissibleTerms twiceSpin initial final,
      (-1 : Real) ^ term * (sine / cosine) ^ sinePower initial.val final.val term /
        rabi1937PrintedDenominator twiceSpin initial final term) ^ 2

theorem admitted_terms_have_unsaturated_factorial_indices
    (twiceSpin : Nat) (initial final : Sublevel twiceSpin) (term : Nat)
    (member : term ∈ admissibleTerms twiceSpin initial final) :
    (term + initial.val - final.val) + final.val = term + initial.val ∧
      (twiceSpin - initial.val - term) + initial.val + term = twiceSpin ∧
        (final.val - term) + term = final.val ∧
          sinePower initial.val final.val term ≤ twiceSpin := by
  simp only [admissibleTerms, Finset.mem_filter, Finset.mem_range] at member
  have initialBound := initial.isLt
  have finalBound := final.isLt
  dsimp [sinePower]
  omega

theorem each_factorial_denominator_is_strictly_positive
    (twiceSpin : Nat) (initial final : Sublevel twiceSpin) (term : Nat) :
    0 < denominator twiceSpin initial final term := by
  unfold denominator
  exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _)
    (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _)

theorem the_missing_factorial_makes_the_extremal_printed_expression_undefined
    (twiceSpin : Nat) (cosine : Real) :
    ¬Rabi1939PrintedExpressionDefinedAt twiceSpin cosine 0 0 := by
  rintro ⟨_cosine, defined⟩
  have admitted : 0 ∈ admissibleTerms twiceSpin 0 0 := by simp [admissibleTerms]
  exact defined 0 admitted (by simp [rabi1939PrintedDenominator])

theorem totalizing_the_undefined_extremal_row_gives_zero
    (twiceSpin : Nat) (cosine sine : Real) (final : Sublevel twiceSpin) :
    rabi1939TotalizedPrintedProbability twiceSpin cosine sine 0 final = 0 := by
  have zero : ∀ term ∈ admissibleTerms twiceSpin 0 final,
      rabi1939PrintedDenominator twiceSpin 0 final term = 0 := by
    intro term member
    simp only [admissibleTerms, Finset.mem_filter, Finset.mem_range, Fin.val_zero,
      Nat.add_zero] at member
    have equal : term = final.val := by omega
    simp [rabi1939PrintedDenominator, equal]
  have sumZero : (∑ term ∈ admissibleTerms twiceSpin 0 final,
      (-1 : Real) ^ term * (sine / cosine) ^ sinePower 0 final.val term /
        rabi1939PrintedDenominator twiceSpin 0 final term) = 0 := by
    apply Finset.sum_eq_zero
    intro term member
    rw [zero term member]
    simp
  simp only [rabi1939TotalizedPrintedProbability, Fin.val_zero, sumZero,
    OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true, zero_pow, mul_zero]

theorem a_nonzero_cosine_clears_the_admissible_tangent_power
    (cosine sine : Real) (total exponent : Nat) (admissible : exponent ≤ total)
    (nonzero : cosine ≠ 0) :
    cosine ^ total * (sine / cosine) ^ exponent =
      cosine ^ (total - exponent) * sine ^ exponent := by
  have powers : cosine ^ (total - exponent) * cosine ^ exponent = cosine ^ total := by
    rw [← pow_add, Nat.sub_add_cancel admissible]
  rw [div_pow]
  field_simp
  rw [← powers]
  ring

theorem the_majorana_tangent_formula_agrees_with_the_polynomial_on_its_domain
    (twiceSpin : Nat) (cosine sine : Real) (initial final : Sublevel twiceSpin)
    (nonzero : cosine ≠ 0) :
    majoranaTangentProbability twiceSpin cosine sine initial final =
      probability twiceSpin cosine sine initial final := by
  have sumIdentity : cosine ^ twiceSpin *
      (∑ term ∈ admissibleTerms twiceSpin initial final,
        (-1 : Real) ^ term * (sine / cosine) ^ sinePower initial.val final.val term /
          denominator twiceSpin initial final term) =
      ∑ term ∈ admissibleTerms twiceSpin initial final,
        polynomialTerm twiceSpin cosine sine initial final term := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro term member
    have exponentBound :=
      (admitted_terms_have_unsaturated_factorial_indices twiceSpin initial final term member).2.2.2
    calc
      _ = ((-1 : Real) ^ term / denominator twiceSpin initial final term) *
          (cosine ^ twiceSpin * (sine / cosine) ^ sinePower initial.val final.val term) := by ring
      _ = polynomialTerm twiceSpin cosine sine initial final term := by
        rw [a_nonzero_cosine_clears_the_admissible_tangent_power
          cosine sine twiceSpin _ exponentBound nonzero]
        unfold polynomialTerm
        ring
  unfold majoranaTangentProbability probability
  rw [Nat.mul_comm 2 twiceSpin, pow_mul]
  calc
    _ = factorialFactor twiceSpin initial final *
        (cosine ^ twiceSpin * (∑ term ∈ admissibleTerms twiceSpin initial final,
          (-1 : Real) ^ term * (sine / cosine) ^ sinePower initial.val final.val term /
            denominator twiceSpin initial final term)) ^ 2 := by ring
    _ = _ := by rw [sumIdentity]

theorem the_polynomial_transition_probability_is_nonnegative
    (twiceSpin : Nat) (cosine sine : Real) (initial final : Sublevel twiceSpin) :
    0 ≤ probability twiceSpin cosine sine initial final := by
  exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem the_polynomial_transition_kernel_is_continuous
    (twiceSpin : Nat) (initial final : Sublevel twiceSpin) :
    Continuous (fun coordinates : Real × Real =>
      probability twiceSpin coordinates.1 coordinates.2 initial final) := by
  unfold probability polynomialTerm
  fun_prop

def RotationNormalizedAt (cosine sine : Real) : Prop := cosine ^ 2 + sine ^ 2 = 1

-- The general finite-spin normalization theorem may be supplied externally.
-- Its exact mathematical content is visible, rather than a physics claim field.
def RowNormalizedAt (twiceSpin : Nat) (cosine sine : Real) : Prop :=
  ∀ initial, ∑ final, probability twiceSpin cosine sine initial final = 1

theorem row_normalization_bounds_each_actual_transition
    (twiceSpin : Nat) (cosine sine : Real)
    (normalization : RowNormalizedAt twiceSpin cosine sine)
    (initial final : Sublevel twiceSpin) :
    0 ≤ probability twiceSpin cosine sine initial final ∧
      probability twiceSpin cosine sine initial final ≤ 1 := by
  refine ⟨the_polynomial_transition_probability_is_nonnegative _ _ _ _ _, ?_⟩
  calc
    probability twiceSpin cosine sine initial final ≤
        ∑ target, probability twiceSpin cosine sine initial target :=
      Finset.single_le_sum (fun target _ =>
        the_polynomial_transition_probability_is_nonnegative _ _ _ _ target) (Finset.mem_univ final)
    _ = 1 := normalization initial

def spinHalfEntry (cosineSquare sineSquare : Real) (initial final : Fin 2) : Real :=
  if initial = final then cosineSquare else sineSquare

def spinOneEntry (cosineSquare sineSquare : Real) (initial final : Fin 3) : Real :=
  match initial.val, final.val with
  | 0, 0 | 2, 2 => cosineSquare ^ 2
  | 0, 2 | 2, 0 => sineSquare ^ 2
  | 1, 1 => (cosineSquare - sineSquare) ^ 2
  | _, _ => 2 * cosineSquare * sineSquare

def spinThreeHalfEntry (cosineSquare sineSquare : Real) (initial final : Fin 4) : Real :=
  match initial.val, final.val with
  | 0, 0 => cosineSquare ^ 3
  | 0, 1 => 3 * cosineSquare ^ 2 * sineSquare
  | 0, 2 => 3 * cosineSquare * sineSquare ^ 2
  | 0, 3 => sineSquare ^ 3
  | 1, 0 => 3 * cosineSquare ^ 2 * sineSquare
  | 1, 1 => cosineSquare * (cosineSquare - 2 * sineSquare) ^ 2
  | 1, 2 => sineSquare * (2 * cosineSquare - sineSquare) ^ 2
  | 1, 3 => 3 * cosineSquare * sineSquare ^ 2
  | 2, 0 => 3 * cosineSquare * sineSquare ^ 2
  | 2, 1 => sineSquare * (2 * cosineSquare - sineSquare) ^ 2
  | 2, 2 => cosineSquare * (cosineSquare - 2 * sineSquare) ^ 2
  | 2, 3 => 3 * cosineSquare ^ 2 * sineSquare
  | 3, 0 => sineSquare ^ 3
  | 3, 1 => 3 * cosineSquare * sineSquare ^ 2
  | 3, 2 => 3 * cosineSquare ^ 2 * sineSquare
  | 3, 3 => cosineSquare ^ 3
  | _, _ => 0

theorem the_general_spin_half_kernel_has_the_two_state_entries
    (cosine sine : Real) (initial final : Fin 2) :
    probability 1 cosine sine initial final = spinHalfEntry (cosine ^ 2) (sine ^ 2) initial final := by
  fin_cases initial <;> fin_cases final <;>
    norm_num [probability, admissibleTerms, polynomialTerm, sinePower,
      factorialFactor, denominator, spinHalfEntry, Finset.sum_filter, Finset.sum_range_succ]

theorem the_general_spin_one_kernel_has_all_nine_entries
    (cosine sine : Real) (initial final : Fin 3) :
    probability 2 cosine sine initial final = spinOneEntry (cosine ^ 2) (sine ^ 2) initial final := by
  fin_cases initial <;> fin_cases final <;>
    norm_num [probability, admissibleTerms, polynomialTerm, sinePower,
      factorialFactor, denominator, spinOneEntry, Finset.sum_filter, Finset.sum_range_succ] <;> ring

set_option maxHeartbeats 1000000 in
theorem the_general_spin_three_half_kernel_has_all_sixteen_entries
    (cosine sine : Real) (initial final : Fin 4) :
    probability 3 cosine sine initial final = spinThreeHalfEntry (cosine ^ 2) (sine ^ 2) initial final := by
  fin_cases initial <;> fin_cases final <;>
    norm_num [probability, admissibleTerms, polynomialTerm, sinePower,
      factorialFactor, denominator, spinThreeHalfEntry, Finset.sum_filter, Finset.sum_range_succ] <;> ring

theorem the_actual_spin_half_kernel_is_row_normalized
    (cosine sine : Real) (rotation : RotationNormalizedAt cosine sine) :
    RowNormalizedAt 1 cosine sine := by
  intro initial
  dsimp [RotationNormalizedAt] at rotation
  change (∑ final : Fin 2, probability 1 cosine sine initial final) = 1
  rw [Fin.sum_univ_two]
  simp only [the_general_spin_half_kernel_has_the_two_state_entries]
  fin_cases initial <;> simpa [spinHalfEntry, add_comm] using rotation

theorem the_actual_spin_one_kernel_is_row_normalized
    (cosine sine : Real) (rotation : RotationNormalizedAt cosine sine) :
    RowNormalizedAt 2 cosine sine := by
  intro initial
  change (∑ final : Fin 3, probability 2 cosine sine initial final) = 1
  simp only [the_general_spin_one_kernel_has_all_nine_entries]
  have square : (cosine ^ 2 + sine ^ 2) ^ 2 = 1 := by rw [rotation]; norm_num
  have total : (∑ final : Fin 3, spinOneEntry (cosine ^ 2) (sine ^ 2) initial final) =
      (cosine ^ 2 + sine ^ 2) ^ 2 := by
    rw [Fin.sum_univ_three]
    fin_cases initial <;> simp [spinOneEntry] <;> ring
  exact total.trans square

theorem the_actual_spin_three_half_kernel_is_row_normalized
    (cosine sine : Real) (rotation : RotationNormalizedAt cosine sine) :
    RowNormalizedAt 3 cosine sine := by
  intro initial
  change (∑ final : Fin 4, probability 3 cosine sine initial final) = 1
  simp only [the_general_spin_three_half_kernel_has_all_sixteen_entries]
  have cube : (cosine ^ 2 + sine ^ 2) ^ 3 = 1 := by rw [rotation]; norm_num
  have total : (∑ final : Fin 4, spinThreeHalfEntry (cosine ^ 2) (sine ^ 2) initial final) =
      (cosine ^ 2 + sine ^ 2) ^ 3 := by
    rw [Fin.sum_univ_four]
    fin_cases initial <;> simp [spinThreeHalfEntry] <;> ring
  exact total.trans cube

def fromAuxiliaryProbability (twiceSpin : Nat) (auxiliary : Real)
    (initial final : Sublevel twiceSpin) : Real :=
  probability twiceSpin (Real.sqrt (1 - auxiliary)) (Real.sqrt auxiliary) initial final

theorem an_admissible_auxiliary_probability_selects_a_normalized_rotation
    (auxiliary : Real) (nonnegative : 0 ≤ auxiliary) (bounded : auxiliary ≤ 1) :
    RotationNormalizedAt (Real.sqrt (1 - auxiliary)) (Real.sqrt auxiliary) := by
  dsimp [RotationNormalizedAt]
  rw [Real.sq_sqrt (sub_nonneg.mpr bounded), Real.sq_sqrt nonnegative]
  ring

def SourceNuclearSpinAt (twiceSpin : Nat) : Prop :=
  twiceSpin = 1 ∨ twiceSpin = 2 ∨ twiceSpin = 3

theorem the_three_source_nuclear_spins_have_normalized_transition_rows
    (twiceSpin : Nat) (sourceSpin : SourceNuclearSpinAt twiceSpin)
    (auxiliary : Real) (nonnegative : 0 ≤ auxiliary) (bounded : auxiliary ≤ 1)
    (initial : Sublevel twiceSpin) :
    ∑ final, fromAuxiliaryProbability twiceSpin auxiliary initial final = 1 := by
  have rotation := an_admissible_auxiliary_probability_selects_a_normalized_rotation
    auxiliary nonnegative bounded
  rcases sourceSpin with rfl | rfl | rfl
  · exact the_actual_spin_half_kernel_is_row_normalized _ _ rotation initial
  · exact the_actual_spin_one_kernel_is_row_normalized _ _ rotation initial
  · exact the_actual_spin_three_half_kernel_is_row_normalized _ _ rotation initial

theorem the_three_source_nuclear_spins_have_bounded_transition_probabilities
    (twiceSpin : Nat) (sourceSpin : SourceNuclearSpinAt twiceSpin)
    (auxiliary : Real) (nonnegative : 0 ≤ auxiliary) (bounded : auxiliary ≤ 1)
    (initial final : Sublevel twiceSpin) :
    0 ≤ fromAuxiliaryProbability twiceSpin auxiliary initial final ∧
      fromAuxiliaryProbability twiceSpin auxiliary initial final ≤ 1 := by
  apply row_normalization_bounds_each_actual_transition
  intro level
  exact the_three_source_nuclear_spins_have_normalized_transition_rows
    twiceSpin sourceSpin auxiliary nonnegative bounded level

theorem spin_three_half_probabilities_depend_on_the_auxiliary_probability
    (auxiliary : Real) (nonnegative : 0 ≤ auxiliary) (bounded : auxiliary ≤ 1)
    (initial final : Fin 4) :
    fromAuxiliaryProbability 3 auxiliary initial final = spinThreeHalfEntry (1 - auxiliary) auxiliary initial final := by
  dsimp [fromAuxiliaryProbability]
  rw [the_general_spin_three_half_kernel_has_all_sixteen_entries,
    Real.sq_sqrt (sub_nonneg.mpr bounded), Real.sq_sqrt nonnegative]

theorem the_general_kernel_recovers_the_extremal_half_probability_column :
    fromAuxiliaryProbability 3 (1 / 2) 0 0 = 1 / 8 ∧
      fromAuxiliaryProbability 3 (1 / 2) 0 1 = 3 / 8 ∧
        fromAuxiliaryProbability 3 (1 / 2) 0 2 = 3 / 8 ∧
          fromAuxiliaryProbability 3 (1 / 2) 0 3 = 1 / 8 := by
  simp only [spin_three_half_probabilities_depend_on_the_auxiliary_probability
    (1 / 2) (by norm_num) (by norm_num)]
  norm_num [spinThreeHalfEntry]

end

theorem the_1937_printed_index_change_does_not_reproduce_spin_half_transfer :
    rabi1937FiniteSupportPrintedProbability 1 (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) 0 1 = 0 ∧
      probability 1 (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) 0 1 = 1 / 2 := by
  constructor
  · norm_num [rabi1937FiniteSupportPrintedProbability, rabi1937PrintedAdmissibleTerms,
      Finset.sum_filter, Finset.sum_range_succ]
  · rw [the_general_spin_half_kernel_has_the_two_state_entries]
    norm_num [spinHalfEntry]

theorem the_polynomial_endpoint_has_full_reversal_despite_totalized_tangent_zero :
    RotationNormalizedAt 0 1 ∧ probability 3 0 1 0 3 = 1 ∧
      majoranaTangentProbability 3 0 1 0 3 = 0 := by
  refine ⟨by norm_num [RotationNormalizedAt], ?_, ?_⟩
  · rw [the_general_spin_three_half_kernel_has_all_sixteen_entries]
    norm_num [spinThreeHalfEntry]
  · norm_num [majoranaTangentProbability]

end MagneticSublevels

/--
Selected real-valued content of Rabi et al.'s equations (1) and (2).  It is
paper-local because Ramsey's later separated-field calculation has a
different transition formula.
-/
structure ResonanceFormulaReadout where
  staticFieldMagnitude : Real
  oscillatingFieldAmplitude : Real
  angularMomentumMagnitude : Real
  planckConstant : Real
  magneticMoment : Real
  signedMagneticMoment : Real
  larmorFrequency : Real
  driveFrequency : Real
  interactionTime : Real
  transitionProbability : Real

namespace ResonanceFormulaReadout

/-- Positive apparatus and frequency data do not themselves assert that a
selected output is already a physically admissible probability. -/
def PhysicalFieldFrequencyDomainAt (readout : ResonanceFormulaReadout) : Prop :=
  0 < readout.staticFieldMagnitude ∧
    0 < readout.oscillatingFieldAmplitude ∧
      0 < readout.angularMomentumMagnitude ∧
        0 < readout.planckConstant ∧
          0 < readout.larmorFrequency ∧
            0 < readout.driveFrequency ∧
              0 ≤ readout.interactionTime

/-- The strengthened readout additionally records an admissible transition;
equation (2) derives this stronger domain from the apparatus-only domain. -/
def PhysicalFormulaDomainAt (readout : ResonanceFormulaReadout) : Prop :=
  readout.PhysicalFieldFrequencyDomainAt ∧
    0 ≤ readout.transitionProbability ∧
      readout.transitionProbability ≤ 1

/-- The paper's `Delta = H_1/(2 H_0)` in equation (2). -/
noncomputable def equationTwoDeltaValueAt
    (readout : ResonanceFormulaReadout) : Real :=
  readout.oscillatingFieldAmplitude /
    (2 * readout.staticFieldMagnitude)

/-- The paper's `q = f/nu` in equation (2). -/
noncomputable def equationTwoFrequencyRatioValueAt
    (readout : ResonanceFormulaReadout) : Real :=
  readout.driveFrequency / readout.larmorFrequency

noncomputable def equationTwoDetuningFactorValueAt
    (readout : ResonanceFormulaReadout) : Real :=
  (1 - readout.equationTwoFrequencyRatioValueAt) ^ 2 +
    readout.equationTwoDeltaValueAt ^ 2

/-- The field-strength prefactor multiplying the squared sine in (2). -/
noncomputable def equationTwoTransitionEnvelopeValueAt
    (readout : ResonanceFormulaReadout) : Real :=
  readout.equationTwoDeltaValueAt ^ 2 /
    readout.equationTwoDetuningFactorValueAt

/-- A nonzero weak oscillating field makes the printed denominator strictly
positive even at exact resonance; its positivity need not be assumed. -/
theorem physical_field_domain_has_positive_detuning_factor
    (readout : ResonanceFormulaReadout)
    (domain : readout.PhysicalFieldFrequencyDomainAt) :
    0 < readout.equationTwoDetuningFactorValueAt := by
  have deltaPositive : 0 < readout.equationTwoDeltaValueAt := by
    unfold equationTwoDeltaValueAt
    exact div_pos domain.2.1 (mul_pos (by norm_num) domain.1)
  unfold equationTwoDetuningFactorValueAt
  nlinarith [sq_nonneg (1 - readout.equationTwoFrequencyRatioValueAt)]

/-- The detuning envelope is a physically bounded response factor. -/
theorem physical_field_domain_bounds_transition_envelope
    (readout : ResonanceFormulaReadout)
    (domain : readout.PhysicalFieldFrequencyDomainAt) :
    0 ≤ readout.equationTwoTransitionEnvelopeValueAt ∧
      readout.equationTwoTransitionEnvelopeValueAt ≤ 1 := by
  have positiveFactor :=
    readout.physical_field_domain_has_positive_detuning_factor domain
  have numeratorBound :
      readout.equationTwoDeltaValueAt ^ 2 ≤
        readout.equationTwoDetuningFactorValueAt := by
    unfold equationTwoDetuningFactorValueAt
    nlinarith [sq_nonneg (1 - readout.equationTwoFrequencyRatioValueAt)]
  constructor
  · exact div_nonneg (sq_nonneg _) (le_of_lt positiveFactor)
  · apply (div_le_iff₀ positiveFactor).2
    simpa using numeratorBound

/-- The response envelope reaches its maximal value exactly when the drive
frequency equals the Larmor frequency. -/
theorem transition_envelope_is_maximal_iff_drive_matches_larmor
    (readout : ResonanceFormulaReadout)
    (domain : readout.PhysicalFieldFrequencyDomainAt) :
    readout.equationTwoTransitionEnvelopeValueAt = 1 ↔
      readout.driveFrequency = readout.larmorFrequency := by
  have positiveFactor :=
    readout.physical_field_domain_has_positive_detuning_factor domain
  have larmorNonzero : readout.larmorFrequency ≠ 0 :=
    ne_of_gt domain.2.2.2.2.1
  constructor
  · intro maximal
    unfold equationTwoTransitionEnvelopeValueAt at maximal
    have equalNumerator :=
      (div_eq_one_iff_eq (ne_of_gt positiveFactor)).1 maximal
    have ratioOne : readout.equationTwoFrequencyRatioValueAt = 1 := by
      unfold equationTwoDetuningFactorValueAt at equalNumerator
      nlinarith
        [sq_nonneg (1 - readout.equationTwoFrequencyRatioValueAt)]
    exact (div_eq_one_iff_eq larmorNonzero).1 ratioOne
  · intro matched
    have ratioOne : readout.equationTwoFrequencyRatioValueAt = 1 := by
      unfold equationTwoFrequencyRatioValueAt
      rw [matched]
      exact div_self larmorNonzero
    unfold equationTwoTransitionEnvelopeValueAt
    rw [equationTwoDetuningFactorValueAt, ratioOne]
    have deltaPositive : 0 < readout.equationTwoDeltaValueAt := by
      unfold equationTwoDeltaValueAt
      exact div_pos domain.2.1 (mul_pos (by norm_num) domain.1)
    have deltaSquareNonzero :
        readout.equationTwoDeltaValueAt ^ 2 ≠ 0 := by positivity
    simp [deltaSquareNonzero]

/--
Journal p. 527, equation (1):
`nu = mu H_0/(J h)`.
-/
def EquationOneLarmorFrequencyAt
    (readout : ResonanceFormulaReadout) : Prop :=
  readout.PhysicalFieldFrequencyDomainAt ∧
    readout.magneticMoment = |readout.signedMagneticMoment| ∧
      readout.larmorFrequency =
        readout.magneticMoment * readout.staticFieldMagnitude /
          (readout.angularMomentumMagnitude * readout.planckConstant)

/--
Journal p. 529, equation (2), for a weak oscillating field and the selected
spin-one-half transition.  The rotating-field equation and Majorana
higher-spin formula remain separate paper-local calculation hypotheses.
-/
def EquationTwoWeakOscillatingTransitionAt
    (readout : ResonanceFormulaReadout) : Prop :=
  readout.PhysicalFieldFrequencyDomainAt ∧
    readout.transitionProbability =
        readout.equationTwoDeltaValueAt ^ 2 /
            readout.equationTwoDetuningFactorValueAt *
          Real.sin
              (Real.pi * readout.interactionTime *
                readout.driveFrequency *
                  Real.sqrt readout.equationTwoDetuningFactorValueAt) ^ 2

/-- The auxiliary spin-half system has the target's gyromagnetic ratio,
field history, and interaction time. The supplied scalar probability is the
auxiliary probability; the target multiplet requires the Majorana map. -/
noncomputable def spinHalfReference (readout : ResonanceFormulaReadout) : ResonanceFormulaReadout :=
  { readout with
    angularMomentumMagnitude := 1 / 2
    magneticMoment := readout.magneticMoment / (2 * readout.angularMomentumMagnitude)
    signedMagneticMoment := readout.signedMagneticMoment / (2 * readout.angularMomentumMagnitude) }

theorem the_spin_half_reference_retains_the_actual_gyromagnetic_ratios
    (readout : ResonanceFormulaReadout) :
    readout.spinHalfReference.angularMomentumMagnitude = 1 / 2 ∧
      readout.spinHalfReference.magneticMoment / readout.spinHalfReference.angularMomentumMagnitude =
        readout.magneticMoment / readout.angularMomentumMagnitude ∧
      readout.spinHalfReference.signedMagneticMoment / readout.spinHalfReference.angularMomentumMagnitude =
        readout.signedMagneticMoment / readout.angularMomentumMagnitude := by
  refine ⟨rfl, ?_, ?_⟩ <;> dsimp [spinHalfReference] <;> ring

theorem a_physical_target_supplies_a_physical_spin_half_reference
    (readout : ResonanceFormulaReadout) (domain : readout.PhysicalFieldFrequencyDomainAt) :
    readout.spinHalfReference.PhysicalFieldFrequencyDomainAt :=
  ⟨domain.1, domain.2.1, by norm_num [spinHalfReference], domain.2.2.2⟩

theorem the_spin_half_reference_has_the_same_larmor_frequency
    (readout : ResonanceFormulaReadout) (formula : readout.EquationOneLarmorFrequencyAt) :
    readout.spinHalfReference.EquationOneLarmorFrequencyAt := by
  refine ⟨readout.a_physical_target_supplies_a_physical_spin_half_reference formula.1, ?_, ?_⟩
  · dsimp [spinHalfReference]
    rw [abs_div, abs_of_pos (mul_pos (by norm_num) formula.1.2.2.1), formula.2.1]
  · dsimp [spinHalfReference]
    rw [formula.2.2]
    ring

theorem the_target_parameter_formula_is_a_spin_half_auxiliary_calculation
    (readout : ResonanceFormulaReadout) (formula : readout.EquationTwoWeakOscillatingTransitionAt) :
    readout.spinHalfReference.EquationTwoWeakOscillatingTransitionAt ∧
      readout.spinHalfReference.angularMomentumMagnitude = 1 / 2 ∧
        readout.spinHalfReference.transitionProbability = readout.transitionProbability :=
  ⟨⟨readout.a_physical_target_supplies_a_physical_spin_half_reference formula.1, formula.2⟩,
    rfl, rfl⟩

/-- The auxiliary transition and its remaining spin-half outcome. -/
def selectedTransitionOutcomeReadout
    (readout : ResonanceFormulaReadout) :
    TwoStateTransitionOutcomeReadout :=
  TwoStateTransitionOutcomeReadout.ofTransitionProbability
    readout.transitionProbability

theorem physical_formula_domain_realizes_normalized_transition_outcomes
    (readout : ResonanceFormulaReadout)
    (domain : readout.PhysicalFormulaDomainAt) :
    readout.selectedTransitionOutcomeReadout
      |>.NormalizedOutcomeProbabilitiesAt := by
  rcases domain with ⟨_fieldDomain, nonnegative, atMostOne⟩
  exact
    (TwoStateTransitionOutcomeReadout.of_transition_probability_is_normalized_iff
      readout.transitionProbability).2 ⟨nonnegative, atMostOne⟩

theorem equation_two_transition_probability_is_bounded_by_resonance_envelope
    (readout : ResonanceFormulaReadout)
    (formula : readout.EquationTwoWeakOscillatingTransitionAt) :
    0 ≤ readout.transitionProbability ∧
      readout.transitionProbability ≤
        readout.equationTwoTransitionEnvelopeValueAt := by
  obtain ⟨domain, transitionFormula⟩ := formula
  obtain ⟨envelopeNonnegative, _envelopeAtMostOne⟩ :=
    readout.physical_field_domain_bounds_transition_envelope domain
  let phase :=
    Real.pi * readout.interactionTime * readout.driveFrequency *
      Real.sqrt readout.equationTwoDetuningFactorValueAt
  have sineAtMostOne : Real.sin phase ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq phase,
      sq_nonneg (Real.cos phase)]
  change
    (readout.transitionProbability =
      readout.equationTwoTransitionEnvelopeValueAt * Real.sin phase ^ 2)
      at transitionFormula
  rw [transitionFormula]
  constructor
  · exact mul_nonneg envelopeNonnegative (sq_nonneg _)
  · simpa using
      (mul_le_mul_of_nonneg_left sineAtMostOne envelopeNonnegative)

/-- The actual printed equation, not an assumed output range, establishes
both probability bounds and therefore the strengthened physical domain. -/
theorem equation_two_derives_admissible_transition_probability
    (readout : ResonanceFormulaReadout)
    (formula : readout.EquationTwoWeakOscillatingTransitionAt) :
    readout.PhysicalFormulaDomainAt := by
  obtain ⟨nonnegative, boundedByEnvelope⟩ :=
    readout.equation_two_transition_probability_is_bounded_by_resonance_envelope
      formula
  obtain ⟨_envelopeNonnegative, envelopeAtMostOne⟩ :=
    readout.physical_field_domain_bounds_transition_envelope formula.1
  exact ⟨formula.1, nonnegative,
    le_trans boundedByEnvelope envelopeAtMostOne⟩

theorem equation_two_realizes_normalized_transition_outcomes
    (readout : ResonanceFormulaReadout)
    (formula : readout.EquationTwoWeakOscillatingTransitionAt) :
    readout.selectedTransitionOutcomeReadout
      |>.NormalizedOutcomeProbabilitiesAt :=
  readout.physical_formula_domain_realizes_normalized_transition_outcomes
    (readout.equation_two_derives_admissible_transition_probability formula)

/-! The printed weak-field expression has a coherent two-state realization.
This algebraic realization does not identify its generator with the exact
laboratory Hamiltonian. The 1937 source cited on p. 528 uses `q = nu/f`,
whereas the 1939 prose says `q = f/nu`; the latter is retained above. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

def printedMixingSineValue (readout : ResonanceFormulaReadout) : Real :=
  readout.equationTwoDeltaValueAt /
    Real.sqrt readout.equationTwoDetuningFactorValueAt

def printedMixingCosineValue (readout : ResonanceFormulaReadout) : Real :=
  (1 - readout.equationTwoFrequencyRatioValueAt) /
    Real.sqrt readout.equationTwoDetuningFactorValueAt

def printedPulsePhaseValue (readout : ResonanceFormulaReadout) : Real :=
  Real.pi * readout.interactionTime * readout.driveFrequency *
    Real.sqrt readout.equationTwoDetuningFactorValueAt

def printedPulseMatrix (readout : ResonanceFormulaReadout) :
    CoherentTwoState.Operator :=
  CoherentTwoState.pulseMatrix readout.printedMixingSineValue
    readout.printedMixingCosineValue readout.printedPulsePhaseValue

def printedEffectiveAngularFrequencyValue
    (readout : ResonanceFormulaReadout) : Real :=
  2 * Real.pi * readout.driveFrequency *
    Real.sqrt readout.equationTwoDetuningFactorValueAt

theorem printed_equation_two_mixing_is_normalized
    (readout : ResonanceFormulaReadout)
    (domain : readout.PhysicalFieldFrequencyDomainAt) :
    readout.printedMixingSineValue ^ 2 +
      readout.printedMixingCosineValue ^ 2 = 1 := by
  have positive := readout.physical_field_domain_has_positive_detuning_factor domain
  have rootSquare := Real.sq_sqrt (le_of_lt positive)
  unfold printedMixingSineValue printedMixingCosineValue
  rw [div_pow, div_pow, ← add_div, rootSquare]
  rw [add_comm, ← equationTwoDetuningFactorValueAt]
  exact div_self (ne_of_gt positive)

theorem equation_two_realizes_actual_coherent_pulse
    (readout : ResonanceFormulaReadout)
    (formula : readout.EquationTwoWeakOscillatingTransitionAt) :
    CoherentTwoState.NonvacuousCoherentTransitionAt readout.printedPulseMatrix
      CoherentTwoState.lowerState
      (readout.printedPulseMatrix.mulVec CoherentTwoState.lowerState)
      readout.transitionProbability := by
  have positive :=
    readout.physical_field_domain_has_positive_detuning_factor formula.1
  have probability : readout.transitionProbability =
      readout.printedMixingSineValue ^ 2 *
        Real.sin readout.printedPulsePhaseValue ^ 2 := by
    simpa only [printedMixingSineValue, printedPulsePhaseValue, div_pow,
      Real.sq_sqrt (le_of_lt positive)] using formula.2
  rw [probability]
  exact CoherentTwoState.single_pulse_realizes_coherent_transition _ _ _
    (readout.printed_equation_two_mixing_is_normalized formula.1)

theorem printed_pulse_solves_its_effective_schrodinger_equation
    (readout : ResonanceFormulaReadout)
    (domain : readout.PhysicalFieldFrequencyDomainAt)
    (initial : CoherentTwoState.StateVector) :
    CoherentTwoState.SolvesSchrodingerAt
      (CoherentTwoState.rotatingGenerator readout.printedMixingSineValue
        readout.printedMixingCosineValue readout.printedEffectiveAngularFrequencyValue)
      (fun time =>
        (CoherentTwoState.pulseMatrix readout.printedMixingSineValue
          readout.printedMixingCosineValue
          (readout.printedEffectiveAngularFrequencyValue * time / 2)).mulVec initial) :=
  CoherentTwoState.pulse_solves_schrodinger _ _ _
    (readout.printed_equation_two_mixing_is_normalized domain) initial

/-- Apply the ratio convention of Rabi 1937, p. 654, equation (14), to
the same selected weak-field frequencies. This does not identify the exact
1937 precession in the total tilted field with the static-field Larmor value. -/
def original1937FrequencyRatioValue (readout : ResonanceFormulaReadout) : Real :=
  readout.larmorFrequency / readout.driveFrequency

theorem the_two_printed_frequency_ratio_conventions_agree_only_at_resonance
    (readout : ResonanceFormulaReadout)
    (domain : readout.PhysicalFieldFrequencyDomainAt) :
    readout.equationTwoFrequencyRatioValueAt =
        readout.original1937FrequencyRatioValue ↔
      readout.driveFrequency = readout.larmorFrequency := by
  have larmorPositive := domain.2.2.2.2.1
  have drivePositive := domain.2.2.2.2.2.1
  unfold equationTwoFrequencyRatioValueAt original1937FrequencyRatioValue
  constructor
  · intro equalRatios
    have products := (div_eq_div_iff (ne_of_gt larmorPositive)
      (ne_of_gt drivePositive)).1 equalRatios
    nlinarith
  · intro equalFrequencies
    rw [equalFrequencies]

/-- The off-diagonal angular-frequency coupling of one rotating component. -/
def corotatingCouplingValue (readout : ResonanceFormulaReadout) : Real :=
  Real.pi * readout.larmorFrequency * readout.equationTwoDeltaValueAt

/-- Spin-one-half laboratory Hamiltonian divided by hbar for the actual
linearly oscillating transverse field, in the static-field basis. -/
def oscillatingLaboratoryGeneratorAt
    (readout : ResonanceFormulaReadout) (time : Real) :
    CoherentTwoState.Operator :=
  let diagonal := Real.pi * readout.larmorFrequency
  let offDiagonal := 2 * readout.corotatingCouplingValue *
    Real.cos (2 * Real.pi * readout.driveFrequency * time)
  Matrix.of ![![-(diagonal : Complex), (offDiagonal : Complex)],
    ![(offDiagonal : Complex), (diagonal : Complex)]]

def corotatingLaboratoryGeneratorAt
    (readout : ResonanceFormulaReadout) (time : Real) :
    CoherentTwoState.Operator :=
  let angle := 2 * Real.pi * readout.driveFrequency * time
  let diagonal := Real.pi * readout.larmorFrequency
  let coupling := (readout.corotatingCouplingValue : Complex)
  Matrix.of ![![-(diagonal : Complex), coupling * CoherentTwoState.phase angle],
    ![coupling * CoherentTwoState.phase (-angle), (diagonal : Complex)]]

def counterrotatingLaboratoryTermAt
    (readout : ResonanceFormulaReadout) (time : Real) :
    CoherentTwoState.Operator :=
  let angle := 2 * Real.pi * readout.driveFrequency * time
  let coupling := (readout.corotatingCouplingValue : Complex)
  Matrix.of ![![0, coupling * CoherentTwoState.phase (-angle)],
    ![coupling * CoherentTwoState.phase angle, 0]]

/-
The original pp. 527-528 distinguish a rotating drive from two oppositely
rotating components of a linear oscillation. This physical corotating
solution does not silently repair the printed frequency-ratio convention.
-/
def corotatingPhaseFrame (readout : ResonanceFormulaReadout) :
    CoherentTwoState.LinearPhaseFrame where
  angularRate := ![-Real.pi * readout.driveFrequency, Real.pi * readout.driveFrequency]

def physicalCorotatingAngularFrequency (readout : ResonanceFormulaReadout) : Real :=
  2 * Real.pi * readout.larmorFrequency * Real.sqrt readout.equationTwoDetuningFactorValueAt

def physicalCorotatingGenerator (readout : ResonanceFormulaReadout) :
    CoherentTwoState.Operator :=
  CoherentTwoState.rotatingGenerator readout.printedMixingSineValue
    readout.printedMixingCosineValue readout.physicalCorotatingAngularFrequency

theorem physical_corotating_frequency_agrees_with_printed_frequency_only_at_resonance
    (readout : ResonanceFormulaReadout) (domain : readout.PhysicalFieldFrequencyDomainAt) :
    readout.physicalCorotatingAngularFrequency = readout.printedEffectiveAngularFrequencyValue ↔
      readout.driveFrequency = readout.larmorFrequency := by
  have rootNonzero := ne_of_gt (Real.sqrt_pos.mpr
    (readout.physical_field_domain_has_positive_detuning_factor domain))
  have piFactor : (2 : Real) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  unfold physicalCorotatingAngularFrequency printedEffectiveAngularFrequencyValue
  constructor
  · intro same
    exact (mul_left_cancel₀ piFactor (mul_right_cancel₀ rootNonzero same)).symm
  · intro same
    rw [same]

theorem corotating_frame_restores_the_physical_laboratory_generator
    (readout : ResonanceFormulaReadout) (domain : readout.PhysicalFieldFrequencyDomainAt)
    (time : Real) :
    readout.corotatingPhaseFrame.generatorAt (fun _ => readout.physicalCorotatingGenerator) time =
      readout.corotatingLaboratoryGeneratorAt time := by
  have rootNonzero := ne_of_gt (Real.sqrt_pos.mpr
    (readout.physical_field_domain_has_positive_detuning_factor domain))
  have larmorNonzero := ne_of_gt domain.2.2.2.2.1
  have sineProduct : readout.physicalCorotatingAngularFrequency * readout.printedMixingSineValue =
      2 * readout.corotatingCouplingValue := by
    unfold physicalCorotatingAngularFrequency printedMixingSineValue corotatingCouplingValue
    field_simp
  have cosineProduct : readout.physicalCorotatingAngularFrequency * readout.printedMixingCosineValue =
      2 * Real.pi * (readout.larmorFrequency - readout.driveFrequency) := by
    unfold physicalCorotatingAngularFrequency printedMixingCosineValue equationTwoFrequencyRatioValueAt
    field_simp
  ext i j
  rw [CoherentTwoState.LinearPhaseFrame.transformed_generator_entry]
  fin_cases i <;> fin_cases j <;> apply Complex.ext
  all_goals
    simp [physicalCorotatingGenerator, CoherentTwoState.rotatingGenerator,
      corotatingPhaseFrame, corotatingLaboratoryGeneratorAt, neg_mul,
      sineProduct, cosineProduct, CoherentTwoState.phase,
      Complex.mul_re, Complex.mul_im, -Complex.ofReal_sin, -Complex.ofReal_cos]
    <;> ring_nf <;> simp

theorem physical_corotating_source_realizes_nonvacuous_frame_dynamics
    (readout : ResonanceFormulaReadout) (domain : readout.PhysicalFieldFrequencyDomainAt)
    (start : Real) (initial : CoherentTwoState.StateVector)
    (normalized : CoherentTwoState.NormalizedAt initial) :
    readout.corotatingPhaseFrame.NonvacuousFrameDynamicsAt
      (fun _ => readout.physicalCorotatingGenerator)
      (readout.corotatingPhaseFrame.rotatingPulseHistoryFrom readout.printedMixingSineValue
        readout.printedMixingCosineValue readout.physicalCorotatingAngularFrequency start initial) ∧
    CoherentTwoState.SolvesTimeDependentSchrodingerAt readout.corotatingLaboratoryGeneratorAt
      (readout.corotatingPhaseFrame.pulseHistoryFrom readout.printedMixingSineValue
        readout.printedMixingCosineValue readout.physicalCorotatingAngularFrequency start initial) ∧
    readout.corotatingPhaseFrame.pulseHistoryFrom readout.printedMixingSineValue
      readout.printedMixingCosineValue readout.physicalCorotatingAngularFrequency start initial start = initial := by
  have dynamics := readout.corotatingPhaseFrame.physical_pulse_from_entrance_has_nonvacuous_frame_dynamics
    readout.printedMixingSineValue readout.printedMixingCosineValue
    readout.physicalCorotatingAngularFrequency start
    (readout.printed_equation_two_mixing_is_normalized domain) initial normalized
  refine ⟨dynamics, ?_, readout.corotatingPhaseFrame.physical_pulse_attains_the_actual_entrance_state
    _ _ _ start initial⟩
  intro time index
  have identified := readout.corotating_frame_restores_the_physical_laboratory_generator domain time
  dsimp only [physicalCorotatingGenerator] at identified
  simpa only [CoherentTwoState.LinearPhaseFrame.pulseHistoryFrom, identified] using dynamics.2.2.1 time index

def physicalCorotatingHistoryFrom (readout : ResonanceFormulaReadout)
    (start : Real) (initial : CoherentTwoState.StateVector) : Real -> CoherentTwoState.StateVector :=
  readout.corotatingPhaseFrame.pulseHistoryFrom readout.printedMixingSineValue
    readout.printedMixingCosineValue readout.physicalCorotatingAngularFrequency start initial

/-- An exact solution for the retained rotating component is not an exact
solution of the linearly oscillating source field. The initial lower state
has a nonzero omitted upper-state derivative, not merely a different matrix. -/
theorem exact_corotating_history_is_not_the_full_oscillating_history
    (readout : ResonanceFormulaReadout) (domain : readout.PhysicalFieldFrequencyDomainAt) :
    (CoherentTwoState.SolvesTimeDependentSchrodingerAt readout.corotatingLaboratoryGeneratorAt
        (readout.physicalCorotatingHistoryFrom 0 CoherentTwoState.lowerState) ∧
      ∀ time, CoherentTwoState.NormalizedAt
        (readout.physicalCorotatingHistoryFrom 0 CoherentTwoState.lowerState time)) ∧
    ¬CoherentTwoState.SolvesTimeDependentSchrodingerAt readout.oscillatingLaboratoryGeneratorAt
      (readout.physicalCorotatingHistoryFrom 0 CoherentTwoState.lowerState) := by
  have physical := readout.physical_corotating_source_realizes_nonvacuous_frame_dynamics
    domain 0 CoherentTwoState.lowerState CoherentTwoState.lower_state_is_normalized
  refine ⟨⟨physical.2.1, physical.1.2.2.2.1⟩, ?_⟩
  intro alleged
  have incompatible := (physical.2.1 0 1).unique (alleged 0 1)
  change -Complex.I * ((readout.corotatingLaboratoryGeneratorAt 0).mulVec
    (readout.physicalCorotatingHistoryFrom 0 CoherentTwoState.lowerState 0)) 1 =
    -Complex.I * ((readout.oscillatingLaboratoryGeneratorAt 0).mulVec
      (readout.physicalCorotatingHistoryFrom 0 CoherentTwoState.lowerState 0)) 1 at incompatible
  rw [show readout.physicalCorotatingHistoryFrom 0 CoherentTwoState.lowerState 0 =
    CoherentTwoState.lowerState from physical.2.2] at incompatible
  have imaginary := congrArg Complex.im incompatible
  simp [corotatingLaboratoryGeneratorAt, oscillatingLaboratoryGeneratorAt,
    CoherentTwoState.phase, CoherentTwoState.lowerState, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] at imaginary
  have positiveCoupling : 0 < readout.corotatingCouplingValue :=
    mul_pos (mul_pos Real.pi_pos domain.2.2.2.2.1)
      (div_pos domain.2.1 (mul_pos (by norm_num) domain.1))
  linarith

theorem oscillating_laboratory_generator_has_both_rotating_components
    (readout : ResonanceFormulaReadout) (time : Real) :
    readout.oscillatingLaboratoryGeneratorAt time =
      readout.corotatingLaboratoryGeneratorAt time +
        readout.counterrotatingLaboratoryTermAt time := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [oscillatingLaboratoryGeneratorAt, corotatingLaboratoryGeneratorAt,
      counterrotatingLaboratoryTermAt, CoherentTwoState.phase,
      -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring

theorem nonzero_oscillating_field_is_not_exactly_its_corotating_component
    (readout : ResonanceFormulaReadout)
    (domain : readout.PhysicalFieldFrequencyDomainAt) :
    readout.oscillatingLaboratoryGeneratorAt 0 ≠
      readout.corotatingLaboratoryGeneratorAt 0 := by
  have deltaPositive : 0 < readout.equationTwoDeltaValueAt :=
    div_pos domain.2.1 (mul_pos (by norm_num) domain.1)
  have couplingPositive : 0 < readout.corotatingCouplingValue :=
    mul_pos (mul_pos Real.pi_pos domain.2.2.2.2.1) deltaPositive
  intro equalGenerators
  have offDiagonal := congrArg (fun matrix : CoherentTwoState.Operator =>
    (matrix 0 1).re) equalGenerators
  simp [oscillatingLaboratoryGeneratorAt, corotatingLaboratoryGeneratorAt,
    CoherentTwoState.phase] at offDiagonal
  linarith

end

/-- All quantities accessible to the pure oscillating-field experiment. -/
def PureOscillatingObservationsAgreeAt
    (first second : ResonanceFormulaReadout) : Prop :=
  first.staticFieldMagnitude = second.staticFieldMagnitude ∧
    first.oscillatingFieldAmplitude = second.oscillatingFieldAmplitude ∧
      first.angularMomentumMagnitude = second.angularMomentumMagnitude ∧
        first.planckConstant = second.planckConstant ∧
          first.magneticMoment = second.magneticMoment ∧
            first.larmorFrequency = second.larmorFrequency ∧
              first.driveFrequency = second.driveFrequency ∧
                first.interactionTime = second.interactionTime ∧
                  first.transitionProbability = second.transitionProbability

/-- A rotating component resonates only with its matching signed precession. -/
def RotatingFieldSenseSelectsSignedMomentAt
    (readout : ResonanceFormulaReadout) (rotationSense : Real) : Prop :=
  (rotationSense = 1 ∨ rotationSense = -1) ∧
    0 < readout.signedMagneticMoment * rotationSense

/-- Positive measured frequency cannot make the physical signed moment zero. -/
theorem equation_one_has_nonzero_signed_magnetic_moment
    (readout : ResonanceFormulaReadout)
    (formula : readout.EquationOneLarmorFrequencyAt) :
    readout.signedMagneticMoment ≠ 0 := by
  intro zero
  have magnitudeZero : readout.magneticMoment = 0 := by
    simpa [zero] using formula.2.1
  have frequencyZero : readout.larmorFrequency = 0 := by
    rw [formula.2.2, magnitudeZero]
    simp
  exact (ne_of_gt formula.1.2.2.2.2.1) frequencyZero

/-- Pages 527-528: opposite moment signs give identical oscillating data. -/
theorem oscillating_source_formula_admits_opposite_signed_moment
    (readout : ResonanceFormulaReadout)
    (larmor : readout.EquationOneLarmorFrequencyAt)
    (transition : readout.EquationTwoWeakOscillatingTransitionAt) :
    ∃ opposite : ResonanceFormulaReadout,
      opposite.EquationOneLarmorFrequencyAt ∧
        opposite.EquationTwoWeakOscillatingTransitionAt ∧
          readout.PureOscillatingObservationsAgreeAt opposite ∧
            opposite.signedMagneticMoment = -readout.signedMagneticMoment ∧
              opposite.signedMagneticMoment ≠ readout.signedMagneticMoment := by
  let opposite : ResonanceFormulaReadout :=
    { readout with signedMagneticMoment := -readout.signedMagneticMoment }
  have nonzero := readout.equation_one_has_nonzero_signed_magnetic_moment larmor
  refine ⟨opposite, ?_, ?_, ?_, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa [opposite, PhysicalFieldFrequencyDomainAt] using larmor.1
    · simpa [opposite, abs_neg] using larmor.2.1
    · simpa [opposite] using larmor.2.2
  · simpa [opposite, EquationTwoWeakOscillatingTransitionAt,
      PhysicalFieldFrequencyDomainAt, equationTwoDeltaValueAt,
      equationTwoFrequencyRatioValueAt, equationTwoDetuningFactorValueAt]
      using transition
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · change -readout.signedMagneticMoment ≠ readout.signedMagneticMoment
    intro same
    apply nonzero
    linarith

namespace Countermodels

noncomputable def weakResonantCoherentSource : ResonanceFormulaReadout where
  staticFieldMagnitude := 1
  oscillatingFieldAmplitude := 1 / 100
  angularMomentumMagnitude := 1
  planckConstant := 1
  magneticMoment := 1
  signedMagneticMoment := 1
  larmorFrequency := 1
  driveFrequency := 1
  interactionTime := 100
  transitionProbability := 1

set_option backward.isDefEq.respectTransparency false in
theorem weak_resonant_source_satisfies_the_printed_transition_formula :
    weakResonantCoherentSource.EquationTwoWeakOscillatingTransitionAt := by
  have root : Real.sqrt (40000 : Real) = 200 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [weakResonantCoherentSource, EquationTwoWeakOscillatingTransitionAt,
    PhysicalFieldFrequencyDomainAt, equationTwoDeltaValueAt,
    equationTwoFrequencyRatioValueAt, equationTwoDetuningFactorValueAt, root]
  rw [show Real.pi * 100 * (1 / 200) = Real.pi / 2 by ring,
    Real.sin_pi_div_two]
  norm_num

theorem coherent_weak_field_probability_does_not_supply_exact_laboratory_evolution :
    (weakResonantCoherentSource.oscillatingFieldAmplitude /
        weakResonantCoherentSource.staticFieldMagnitude = (1 : Real) / 100 ∧
      CoherentTwoState.NonvacuousCoherentTransitionAt
        weakResonantCoherentSource.printedPulseMatrix CoherentTwoState.lowerState
        (weakResonantCoherentSource.printedPulseMatrix.mulVec
          CoherentTwoState.lowerState) 1) ∧
    ¬(weakResonantCoherentSource.oscillatingLaboratoryGeneratorAt 0 =
      weakResonantCoherentSource.corotatingLaboratoryGeneratorAt 0) := by
  have formula := weak_resonant_source_satisfies_the_printed_transition_formula
  exact ⟨⟨by norm_num [weakResonantCoherentSource],
      weakResonantCoherentSource.equation_two_realizes_actual_coherent_pulse formula⟩,
    weakResonantCoherentSource
      |>.nonzero_oscillating_field_is_not_exactly_its_corotating_component formula.1⟩

noncomputable def weakDetunedRatioSource : ResonanceFormulaReadout :=
  { weakResonantCoherentSource with
    driveFrequency := 99 / 100
    interactionTime :=
      1 / (2 * (99 / 100) * Real.sqrt ((1 / 100 : Real) ^ 2 + (1 / 200 : Real) ^ 2))
    transitionProbability := 1 / 5 }

set_option backward.isDefEq.respectTransparency false in
theorem weak_detuned_source_does_not_identify_reciprocal_frequency_ratios :
    (weakDetunedRatioSource.EquationTwoWeakOscillatingTransitionAt ∧
      0 < weakDetunedRatioSource.interactionTime ∧
      0 < weakDetunedRatioSource.transitionProbability) ∧
    ¬(weakDetunedRatioSource.equationTwoFrequencyRatioValueAt =
        weakDetunedRatioSource.original1937FrequencyRatioValue) := by
  have rootPositive : 0 < Real.sqrt (1 / 8000 : Real) := Real.sqrt_pos.2 (by norm_num)
  have phase : Real.pi *
      (1 / (2 * (99 / 100) * Real.sqrt (1 / 8000 : Real))) *
      (99 / 100) * Real.sqrt (1 / 8000 : Real) = Real.pi / 2 := by
    field_simp
  constructor
  · constructor
    · constructor
      · norm_num [weakDetunedRatioSource, weakResonantCoherentSource,
          PhysicalFieldFrequencyDomainAt]
      · change weakDetunedRatioSource.transitionProbability = _
        norm_num [weakDetunedRatioSource, weakResonantCoherentSource,
          equationTwoDeltaValueAt, equationTwoFrequencyRatioValueAt,
          equationTwoDetuningFactorValueAt] at phase ⊢
        rw [phase, Real.sin_pi_div_two]
        norm_num
    · constructor
      · dsimp [weakDetunedRatioSource]
        positivity
      · norm_num [weakDetunedRatioSource]
  · norm_num [weakDetunedRatioSource, weakResonantCoherentSource,
      equationTwoFrequencyRatioValueAt, original1937FrequencyRatioValue]

def positiveFieldsWithUnphysicalProbability : ResonanceFormulaReadout where
  staticFieldMagnitude := 1
  oscillatingFieldAmplitude := 1
  angularMomentumMagnitude := 1
  planckConstant := 1
  magneticMoment := 1
  signedMagneticMoment := 1
  larmorFrequency := 1
  driveFrequency := 1
  interactionTime := 0
  transitionProbability := 2

/-- Positive fields, positive frequencies, and even a strictly positive
detuning denominator do not themselves constrain an assigned probability. -/
theorem positive_fields_do_not_imply_admissible_transition_probability :
    positiveFieldsWithUnphysicalProbability.PhysicalFieldFrequencyDomainAt ∧
      0 <
        positiveFieldsWithUnphysicalProbability.equationTwoDetuningFactorValueAt ∧
        ¬positiveFieldsWithUnphysicalProbability.PhysicalFormulaDomainAt := by
  norm_num [PhysicalFieldFrequencyDomainAt, PhysicalFormulaDomainAt,
    positiveFieldsWithUnphysicalProbability, equationTwoDetuningFactorValueAt,
    equationTwoFrequencyRatioValueAt, equationTwoDeltaValueAt]

def boundedTransitionWithoutOutcomeComplement :=
  TwoStateTransitionOutcomeReadout.Countermodels.boundedTransitionWithoutCorrectComplement

theorem bounded_transition_probability_does_not_supply_outcome_complement :
    (0 ≤ boundedTransitionWithoutOutcomeComplement.transitionProbabilityValue ∧
      boundedTransitionWithoutOutcomeComplement.transitionProbabilityValue ≤ 1) ∧
        ¬boundedTransitionWithoutOutcomeComplement.NormalizedOutcomeProbabilitiesAt :=
  TwoStateTransitionOutcomeReadout.Countermodels.bounded_transition_does_not_supply_exhaustive_outcome_normalization

noncomputable def positiveSignedMomentSource : ResonanceFormulaReadout where
  staticFieldMagnitude := 1
  oscillatingFieldAmplitude := 1 / 2
  angularMomentumMagnitude := 1
  planckConstant := 1
  magneticMoment := 1
  signedMagneticMoment := 1
  larmorFrequency := 1
  driveFrequency := 1
  interactionTime := 2
  transitionProbability := 1

noncomputable def negativeSignedMomentSource : ResonanceFormulaReadout :=
  { positiveSignedMomentSource with signedMagneticMoment := -1 }

theorem opposite_signed_moments_have_identical_oscillating_observations :
    positiveSignedMomentSource.EquationOneLarmorFrequencyAt ∧
      positiveSignedMomentSource.EquationTwoWeakOscillatingTransitionAt ∧
        negativeSignedMomentSource.EquationOneLarmorFrequencyAt ∧
          negativeSignedMomentSource.EquationTwoWeakOscillatingTransitionAt ∧
            positiveSignedMomentSource.PureOscillatingObservationsAgreeAt
              negativeSignedMomentSource ∧
              negativeSignedMomentSource.signedMagneticMoment < 0 ∧
                0 < positiveSignedMomentSource.signedMagneticMoment := by
  have squareRootSixteen : Real.sqrt (16 : Real) = 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [EquationOneLarmorFrequencyAt,
    EquationTwoWeakOscillatingTransitionAt, PhysicalFieldFrequencyDomainAt,
    PureOscillatingObservationsAgreeAt, positiveSignedMomentSource,
    negativeSignedMomentSource, equationTwoDeltaValueAt,
    equationTwoFrequencyRatioValueAt, equationTwoDetuningFactorValueAt,
    squareRootSixteen, Real.sin_pi_div_two]
  rw [show Real.pi * 2 * (1 / 4) = Real.pi / 2 by ring,
    Real.sin_pi_div_two]
  norm_num

open PhysicsLogic.Framework.ResonantTransitionSpectroscopyContext.Countermodels in
theorem paper_signed_moment_ambiguity_realizes_shared_source_specific_witness :
    positiveSignedMomentSource.EquationOneLarmorFrequencyAt ∧
      positiveSignedMomentSource.EquationTwoWeakOscillatingTransitionAt ∧
        negativeSignedMomentSource.EquationOneLarmorFrequencyAt ∧
          negativeSignedMomentSource.EquationTwoWeakOscillatingTransitionAt ∧
            PhysicalRabiWeakOscillatingTransitionAt
                physicalRabiWeakTransitionReadout ∧
              PhysicalRabiWeakOscillatingTransitionAt
                  physicalRabiOppositeSignedMomentReadout ∧
                positiveSignedMomentSource.signedMagneticMoment =
                    physicalRabiWeakTransitionReadout.signedMagneticMomentValue ∧
                  negativeSignedMomentSource.signedMagneticMoment =
                      physicalRabiOppositeSignedMomentReadout.signedMagneticMomentValue ∧
                    positiveSignedMomentSource.magneticMoment =
                        physicalRabiWeakTransitionReadout.magneticMomentMagnitudeValue ∧
                      negativeSignedMomentSource.magneticMoment =
                          physicalRabiOppositeSignedMomentReadout.magneticMomentMagnitudeValue ∧
                        positiveSignedMomentSource.larmorFrequency =
                            physicalRabiWeakTransitionReadout.larmorFrequencyValue ∧
                          negativeSignedMomentSource.larmorFrequency =
                              physicalRabiOppositeSignedMomentReadout.larmorFrequencyValue ∧
                            positiveSignedMomentSource.transitionProbability =
                                physicalRabiWeakTransitionReadout.transitionProbabilityValue ∧
                              negativeSignedMomentSource.transitionProbability =
                                  physicalRabiOppositeSignedMomentReadout.transitionProbabilityValue ∧
                                0 < positiveSignedMomentSource.transitionProbability ∧
                                  0 < negativeSignedMomentSource.transitionProbability := by
  obtain ⟨positiveLarmor, positiveTransition, negativeLarmor,
    negativeTransition, _⟩ :=
    opposite_signed_moments_have_identical_oscillating_observations
  obtain ⟨sharedPositive, sharedNegative, _⟩ :=
    physical_rabi_opposite_signed_moments_are_oscillating_indistinguishable
  refine ⟨positiveLarmor, positiveTransition, negativeLarmor,
    negativeTransition, sharedPositive, sharedNegative, ?_⟩
  norm_num [positiveSignedMomentSource, negativeSignedMomentSource,
    physicalRabiOppositeSignedMomentReadout,
    physicalRabiWeakTransitionReadout]

theorem rotating_field_direction_distinguishes_the_two_signed_moments :
    positiveSignedMomentSource.RotatingFieldSenseSelectsSignedMomentAt 1 ∧
      ¬negativeSignedMomentSource.RotatingFieldSenseSelectsSignedMomentAt 1 ∧
        negativeSignedMomentSource.RotatingFieldSenseSelectsSignedMomentAt
            (-1) ∧
          ¬positiveSignedMomentSource.RotatingFieldSenseSelectsSignedMomentAt
            (-1) := by
  norm_num [RotatingFieldSenseSelectsSignedMomentAt,
    positiveSignedMomentSource, negativeSignedMomentSource]
  change (0 : Real) < 1
  norm_num

noncomputable def negativeMomentWithWrongMagnitude : ResonanceFormulaReadout :=
  { negativeSignedMomentSource with magneticMoment := -1 }

noncomputable def positiveMagnitudeWithZeroSignedMoment : ResonanceFormulaReadout :=
  { positiveSignedMomentSource with signedMagneticMoment := 0 }

theorem signed_moment_cannot_replace_its_positive_measured_magnitude :
    negativeMomentWithWrongMagnitude.PhysicalFieldFrequencyDomainAt ∧
      negativeMomentWithWrongMagnitude.signedMagneticMoment < 0 ∧
        ¬negativeMomentWithWrongMagnitude.EquationOneLarmorFrequencyAt := by
  norm_num [PhysicalFieldFrequencyDomainAt, EquationOneLarmorFrequencyAt,
    negativeMomentWithWrongMagnitude, negativeSignedMomentSource,
    positiveSignedMomentSource]

theorem positive_magnitude_does_not_permit_a_zero_signed_physical_moment :
    positiveMagnitudeWithZeroSignedMoment.PhysicalFieldFrequencyDomainAt ∧
      0 < positiveMagnitudeWithZeroSignedMoment.magneticMoment ∧
        ¬positiveMagnitudeWithZeroSignedMoment.EquationOneLarmorFrequencyAt := by
  norm_num [PhysicalFieldFrequencyDomainAt, EquationOneLarmorFrequencyAt,
    positiveMagnitudeWithZeroSignedMoment, positiveSignedMomentSource]

theorem a_single_rotating_sense_does_not_retain_both_moment_signs :
    positiveSignedMomentSource.PureOscillatingObservationsAgreeAt
        negativeSignedMomentSource ∧
      positiveSignedMomentSource.RotatingFieldSenseSelectsSignedMomentAt 1 ∧
        ¬negativeSignedMomentSource.RotatingFieldSenseSelectsSignedMomentAt 1 :=
  ⟨opposite_signed_moments_have_identical_oscillating_observations.2.2.2.2.1,
    rotating_field_direction_distinguishes_the_two_signed_moments.1,
    rotating_field_direction_distinguishes_the_two_signed_moments.2.1⟩

/--
Positive fields/frequencies, an admissible probability, and a positive
detuning factor do not by themselves supply either printed resonance formula.
-/
def NamedResonanceOutputsAt (readout : ResonanceFormulaReadout) : Prop :=
  readout.PhysicalFormulaDomainAt ∧
    0 < readout.equationTwoDetuningFactorValueAt

def wrongNamedOutputs : ResonanceFormulaReadout where
  staticFieldMagnitude := 1
  oscillatingFieldAmplitude := 1
  angularMomentumMagnitude := 1
  planckConstant := 1
  magneticMoment := 1
  signedMagneticMoment := 1
  larmorFrequency := 2
  driveFrequency := 1
  interactionTime := 0
  transitionProbability := 1

theorem named_resonance_outputs_do_not_supply_equations_one_and_two :
    NamedResonanceOutputsAt wrongNamedOutputs ∧
      ¬wrongNamedOutputs.EquationOneLarmorFrequencyAt ∧
        ¬wrongNamedOutputs.EquationTwoWeakOscillatingTransitionAt := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [NamedResonanceOutputsAt, wrongNamedOutputs,
      PhysicalFormulaDomainAt, PhysicalFieldFrequencyDomainAt,
      equationTwoDetuningFactorValueAt,
      equationTwoFrequencyRatioValueAt, equationTwoDeltaValueAt]
  · intro formula
    norm_num [wrongNamedOutputs, EquationOneLarmorFrequencyAt,
      PhysicalFormulaDomainAt] at formula
  · intro formula
    norm_num [wrongNamedOutputs, EquationTwoWeakOscillatingTransitionAt,
      PhysicalFormulaDomainAt, equationTwoDetuningFactorValueAt,
      equationTwoFrequencyRatioValueAt, equationTwoDeltaValueAt] at formula

end Countermodels

end ResonanceFormulaReadout

/--
Physical Review 55 p. 533 and Table II on p. 534.  Rabi first converts the
observed resonance ratio `f/H` into a nuclear `g` factor using
`4 pi/(e/Mc)`, then obtains the magnetic moment in nuclear magnetons by
multiplying `g` by the known nuclear spin `i`.  The exact calculated
quantities are separated from the three-decimal table display, whose last
printed digit does not specify a rounding tie-break convention.
-/
structure NuclearMomentFormulaReadout where
  protonSpecificChargeValue : Real
  li6FrequencyFieldRatioValue : Real
  li7FrequencyFieldRatioValue : Real
  f19FrequencyFieldRatioValue : Real
  li6GFactorValue : Real
  li7GFactorValue : Real
  f19GFactorValue : Real
  li6SpinValue : Real
  li7SpinValue : Real
  f19SpinValue : Real
  li6MomentValue : Real
  li7MomentValue : Real
  f19MomentValue : Real

namespace NuclearMomentFormulaReadout

/-- The paper reports positive moment magnitudes; its oscillating-field method
does not determine the sign. -/
def MagnitudeFormulaDomainAt
    (readout : NuclearMomentFormulaReadout) : Prop :=
  0 < readout.protonSpecificChargeValue ∧
    0 < readout.li6FrequencyFieldRatioValue ∧
      0 < readout.li7FrequencyFieldRatioValue ∧
        0 < readout.f19FrequencyFieldRatioValue ∧
          0 < readout.li6GFactorValue ∧
            0 < readout.li7GFactorValue ∧
              0 < readout.f19GFactorValue ∧
                0 < readout.li6SpinValue ∧
                  0 < readout.li7SpinValue ∧
                    0 < readout.f19SpinValue ∧
                      0 < readout.li6MomentValue ∧
                        0 < readout.li7MomentValue ∧
                          0 < readout.f19MomentValue

/-- The printed numerical form of `4 pi/(e/Mc)` in the paper's units:
`1.3122 x 10^(-3)`. -/
noncomputable def printedGFactorCoefficientValueAt
    (_readout : NuclearMomentFormulaReadout) : Real :=
  (13122 : Real) / 10000000

/--
Journal p. 533:
`g = (4 pi/(e/Mc)) (f/H) = 1.3122 x 10^(-3) (f/H)`.
The three selected ratios are the constant values inferred from the
corresponding resonance minima, not individual rows of Table I.
-/
def GFactorFromFrequencyFieldRatioAt
    (readout : NuclearMomentFormulaReadout) : Prop :=
  readout.printedGFactorCoefficientValueAt =
      4 * Real.pi / readout.protonSpecificChargeValue ∧
    readout.li6GFactorValue =
        readout.printedGFactorCoefficientValueAt *
          readout.li6FrequencyFieldRatioValue ∧
      readout.li7GFactorValue =
          readout.printedGFactorCoefficientValueAt *
            readout.li7FrequencyFieldRatioValue ∧
        readout.f19GFactorValue =
          readout.printedGFactorCoefficientValueAt *
            readout.f19FrequencyFieldRatioValue

/-- Journal p. 533: the nuclear moments are obtained directly by multiplying
`g` by the known nuclear spin `i`. -/
def MomentFromGAndSpinAt
    (readout : NuclearMomentFormulaReadout) : Prop :=
  readout.li6MomentValue =
      readout.li6GFactorValue * readout.li6SpinValue ∧
    readout.li7MomentValue =
        readout.li7GFactorValue * readout.li7SpinValue ∧
      readout.f19MomentValue =
        readout.f19GFactorValue * readout.f19SpinValue

/--
A three-decimal table entry resolves a displayed value to within one unit in
its last printed digit.  This deliberately avoids assuming an unprinted
round-to-nearest rule: for example, the displayed Li-7 values do not satisfy
`2.167 * (3/2) = 3.250` as exact real numbers.
-/
def DisplayedAtThreeDecimalResolution
    (value displayed : Real) : Prop :=
  abs (value - displayed) < (1 : Real) / 1000

/--
Journal p. 534, Table II: Li-6, Li-7, and F-19 have spins
`1`, `3/2`, and `1/2`; the displayed `g` factors are
`0.820`, `2.167`, and `5.243`; and the displayed magnetic moments are
`0.820`, `3.250`, and `2.622` nuclear magnetons.
-/
def TableTwoThreeDecimalReadoutAt
    (readout : NuclearMomentFormulaReadout) : Prop :=
  readout.li6SpinValue = 1 ∧
    readout.li7SpinValue = (3 : Real) / 2 ∧
      readout.f19SpinValue = (1 : Real) / 2 ∧
        DisplayedAtThreeDecimalResolution
            readout.li6GFactorValue ((820 : Real) / 1000) ∧
          DisplayedAtThreeDecimalResolution
              readout.li7GFactorValue ((2167 : Real) / 1000) ∧
            DisplayedAtThreeDecimalResolution
                readout.f19GFactorValue ((5243 : Real) / 1000) ∧
              DisplayedAtThreeDecimalResolution
                  readout.li6MomentValue ((820 : Real) / 1000) ∧
                DisplayedAtThreeDecimalResolution
                    readout.li7MomentValue ((3250 : Real) / 1000) ∧
                  DisplayedAtThreeDecimalResolution
                    readout.f19MomentValue ((2622 : Real) / 1000)

def SourceFormulaAt
    (readout : NuclearMomentFormulaReadout) : Prop :=
  readout.MagnitudeFormulaDomainAt ∧
    readout.GFactorFromFrequencyFieldRatioAt ∧
      readout.MomentFromGAndSpinAt ∧
        readout.TableTwoThreeDecimalReadoutAt

theorem li7_moment_uses_known_three_halves_spin
    (readout : NuclearMomentFormulaReadout)
    (source : readout.SourceFormulaAt) :
    readout.li7MomentValue =
      readout.li7GFactorValue * ((3 : Real) / 2) := by
  rcases source with ⟨_domain, _gFactors, moments, table⟩
  rcases moments with ⟨_li6Moment, li7Moment, _f19Moment⟩
  rcases table with ⟨_li6Spin, li7Spin, _f19Spin, _g6, _g7, _gF,
    _moment6, _moment7, _momentF⟩
  rw [li7Spin] at li7Moment
  exact li7Moment

namespace Countermodels

def NamedNuclearMomentCalculationAt
    (readout : NuclearMomentFormulaReadout) : Prop :=
  readout.MagnitudeFormulaDomainAt ∧ readout.MomentFromGAndSpinAt

def wrongNamedNuclearMomentCalculation :
    NuclearMomentFormulaReadout where
  protonSpecificChargeValue := 1
  li6FrequencyFieldRatioValue := 1
  li7FrequencyFieldRatioValue := 1
  f19FrequencyFieldRatioValue := 1
  li6GFactorValue := 1
  li7GFactorValue := 1
  f19GFactorValue := 1
  li6SpinValue := 1
  li7SpinValue := 1
  f19SpinValue := 1
  li6MomentValue := 1
  li7MomentValue := 1
  f19MomentValue := 1

/--
Positive moment magnitudes and the exact moment-equals-`g`-times-spin
relations do not supply the printed frequency-field conversion or Table-II
spin/display readout.
-/
theorem
    named_nuclear_moment_calculation_does_not_supply_ratio_g_factor_and_moment_formula :
    NamedNuclearMomentCalculationAt wrongNamedNuclearMomentCalculation ∧
      ¬wrongNamedNuclearMomentCalculation.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedNuclearMomentCalculationAt, MagnitudeFormulaDomainAt,
      MomentFromGAndSpinAt, wrongNamedNuclearMomentCalculation]
  intro source
  rcases source with ⟨_domain, _gFactors, _moments, table⟩
  rcases table with ⟨_li6Spin, li7Spin, _f19Spin, _g6, _g7, _gF,
    _moment6, _moment7, _momentF⟩
  norm_num [wrongNamedNuclearMomentCalculation] at li7Spin

end Countermodels

end NuclearMomentFormulaReadout

/-!
The pp. 533-534 absolute/relative distinction isolates a common magnetic
standard from field-curve shape, repeatability and line-center errors. These
models isolate the standard's scale error only; they do not claim the other
errors vanish in the experiment or interpret the quoted accuracy as coverage.
-/
namespace FieldCalibration

structure MomentPair where
  firstActual : Real
  secondActual : Real
  firstFieldScale : Real
  secondFieldScale : Real

def MomentPair.PhysicalAt (pair : MomentPair) : Prop :=
  0 < pair.firstActual ∧ 0 < pair.secondActual ∧
    0 < pair.firstFieldScale ∧ 0 < pair.secondFieldScale

def MomentPair.firstEstimate (pair : MomentPair) : Real :=
  pair.firstFieldScale * pair.firstActual

def MomentPair.secondEstimate (pair : MomentPair) : Real :=
  pair.secondFieldScale * pair.secondActual

def MomentPair.Reports (pair : MomentPair) (first second : Real) : Prop :=
  pair.PhysicalAt ∧ pair.firstEstimate = first ∧ pair.secondEstimate = second

def MomentPair.CommonScaleAt (pair : MomentPair) : Prop :=
  pair.firstFieldScale = pair.secondFieldScale

/-- A conditional diagnostic bound at the reported absolute-accuracy scale,
not an assertion that the paper establishes a hard bound for the true error. -/
def MomentPair.HalfPercentScaleBoundAt (pair : MomentPair) : Prop :=
  abs (pair.firstFieldScale - 1) <= 1 / 200 ∧
    abs (pair.secondFieldScale - 1) <= 1 / 200

/-- From the same Larmor relation and known spin, using a calibrated rather
than actual field multiplies the inferred moment by H_actual/H_calibrated. -/
theorem larmor_conversion_exposes_the_field_scale
    (coefficient frequency spin actualField calibratedField actualMoment : Real)
    (actualNonzero : actualField ≠ 0) (calibratedNonzero : calibratedField ≠ 0)
    (physicalLaw : actualMoment = coefficient * (frequency / actualField) * spin) :
    coefficient * (frequency / calibratedField) * spin =
      (actualField / calibratedField) * actualMoment := by
  rw [physicalLaw]
  field_simp

theorem the_estimate_ratio_retains_the_differential_scale
    (pair : MomentPair) :
    pair.firstEstimate / pair.secondEstimate =
      (pair.firstFieldScale / pair.secondFieldScale) *
        (pair.firstActual / pair.secondActual) := by
  dsimp [MomentPair.firstEstimate, MomentPair.secondEstimate]
  field_simp

theorem common_scale_cancels_from_the_moment_ratio
    (pair : MomentPair) (physical : pair.PhysicalAt) (common : pair.CommonScaleAt) :
    pair.firstEstimate / pair.secondEstimate = pair.firstActual / pair.secondActual := by
  rw [the_estimate_ratio_retains_the_differential_scale pair]
  rw [show pair.firstFieldScale = pair.secondFieldScale from common,
    div_self (ne_of_gt physical.2.2.2), one_mul]

noncomputable def commonOffset (first second : Real) : MomentPair :=
  ⟨first * 200 / 201, second * 200 / 201, 201 / 200, 201 / 200⟩

theorem positive_estimates_allow_a_nonexact_common_scale
    (first second : Real) (firstPositive : 0 < first) (secondPositive : 0 < second) :
    (commonOffset first second).Reports first second ∧
      (commonOffset first second).CommonScaleAt ∧
      (commonOffset first second).HalfPercentScaleBoundAt ∧
      (commonOffset first second).firstActual ≠ first := by
  have physical : (commonOffset first second).PhysicalAt := by
    dsimp [MomentPair.PhysicalAt, commonOffset]
    exact ⟨by positivity, by positivity, by norm_num, by norm_num⟩
  refine ⟨⟨physical, ?_, ?_⟩, rfl, ?_, ?_⟩
  · dsimp [MomentPair.firstEstimate, commonOffset]
    ring
  · dsimp [MomentPair.secondEstimate, commonOffset]
    ring
  · norm_num [MomentPair.HalfPercentScaleBoundAt, commonOffset]
  · change first * 200 / 201 ≠ first
    apply ne_of_lt
    linarith

namespace Countermodels

/-- Li-7/Li-6 table centers are used as diagnostic estimates, not as
unrounded source outputs or assertions about the historical calibration. -/
noncomputable def sourceScaleOffset : MomentPair := commonOffset (13 / 4) (41 / 50)

noncomputable def unconstrainedCommonScale : MomentPair :=
  ⟨13 / 8, 41 / 100, 2, 2⟩

noncomputable def unequalScaleOffsets : MomentPair :=
  ⟨650 / 201, 164 / 199, 201 / 200, 199 / 200⟩

theorem source_sized_common_error_preserves_estimates_but_not_exact_moments :
    sourceScaleOffset.Reports (13 / 4) (41 / 50) ∧
      sourceScaleOffset.CommonScaleAt ∧ sourceScaleOffset.HalfPercentScaleBoundAt ∧
      ¬sourceScaleOffset.firstActual = 13 / 4 :=
  positive_estimates_allow_a_nonexact_common_scale _ _ (by norm_num) (by norm_num)

theorem internal_ratio_agreement_does_not_bound_the_absolute_standard :
    unconstrainedCommonScale.Reports (13 / 4) (41 / 50) ∧
      unconstrainedCommonScale.CommonScaleAt ∧
      unconstrainedCommonScale.firstEstimate / unconstrainedCommonScale.secondEstimate =
        unconstrainedCommonScale.firstActual / unconstrainedCommonScale.secondActual ∧
      ¬unconstrainedCommonScale.HalfPercentScaleBoundAt := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · norm_num [MomentPair.Reports, MomentPair.PhysicalAt, MomentPair.firstEstimate,
      MomentPair.secondEstimate, unconstrainedCommonScale]
  · norm_num [MomentPair.firstEstimate, MomentPair.secondEstimate, unconstrainedCommonScale]
  · intro bounded
    have upper := (abs_le.mp bounded.1).2
    change (2 : Real) - 1 <= 1 / 200 at upper
    linarith

theorem two_bounded_scale_errors_need_not_cancel_in_a_ratio :
    unequalScaleOffsets.Reports (13 / 4) (41 / 50) ∧
      unequalScaleOffsets.HalfPercentScaleBoundAt ∧
      ¬unequalScaleOffsets.firstEstimate / unequalScaleOffsets.secondEstimate =
        unequalScaleOffsets.firstActual / unequalScaleOffsets.secondActual := by
  norm_num [MomentPair.Reports, MomentPair.PhysicalAt, MomentPair.firstEstimate,
    MomentPair.secondEstimate, MomentPair.HalfPercentScaleBoundAt, unequalScaleOffsets]

end Countermodels
end FieldCalibration

/-! A diagnostic line shape, not a fit to the historical data. A symmetric
dip of the reported width can be translated without changing its shape. -/
namespace LineMinimumProfile

structure Profile where
  center : Real
  halfWidth : Real

noncomputable def Profile.signal (profile : Profile) (offset : Real) : Real :=
  (offset - profile.center) ^ 2 /
    ((offset - profile.center) ^ 2 + profile.halfWidth ^ 2)

theorem the_signal_is_symmetric_about_its_center (profile : Profile) (offset : Real) :
    profile.signal (profile.center + offset) = profile.signal (profile.center - offset) := by
  dsimp [Profile.signal]
  congr 1 <;> ring

theorem the_signal_is_nonnegative (profile : Profile) (offset : Real) :
    0 <= profile.signal offset :=
  div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem a_positive_width_gives_a_unique_minimum (profile : Profile)
    (positive : 0 < profile.halfWidth) (offset : Real) :
    profile.signal offset = 0 ↔ offset = profile.center := by
  have denominatorPositive :
      0 < (offset - profile.center) ^ 2 + profile.halfWidth ^ 2 := by
    nlinarith [sq_nonneg (offset - profile.center), sq_pos_of_pos positive]
  dsimp [Profile.signal]
  rw [div_eq_zero_iff]
  constructor
  · rintro (zero | zero)
    · simpa only [sq_eq_zero_iff, sub_eq_zero] using zero
    · exact False.elim ((ne_of_gt denominatorPositive) zero)
  · intro equal
    left
    rw [equal]
    ring

def Profile.SymmetricOnePercentDipAt (profile : Profile) : Prop :=
  0 < profile.halfWidth ∧ profile.halfWidth = 1 / 100 ∧
    profile.signal profile.center = 0 ∧
    profile.signal (profile.center + profile.halfWidth) = 1 / 2 ∧
    (∀ offset, profile.signal (profile.center + offset) =
      profile.signal (profile.center - offset)) ∧
    (∀ offset, 0 <= profile.signal offset)

noncomputable def displaced : Profile := ⟨1 / 250, 1 / 100⟩

/-- This rejects a deductive inference from width and symmetry alone, not
the author's tentative judgment about which physical interactions are likely. -/
theorem a_narrow_symmetric_dip_does_not_bound_its_displacement :
    displaced.SymmetricOnePercentDipAt ∧ ¬abs displaced.center <= 3 / 1000 := by
  refine ⟨⟨by norm_num [displaced], rfl, ?_, ?_,
    the_signal_is_symmetric_about_its_center displaced,
    the_signal_is_nonnegative displaced⟩, ?_⟩
  · norm_num [Profile.signal, displaced]
  · norm_num [Profile.signal, displaced]
  · norm_num [displaced]

end LineMinimumProfile

namespace BeamRefocusing

open MeasureTheory
noncomputable section

structure Ray where
  position : Real
  slope : Real
deriving DecidableEq

def drift (distance : Real) (ray : Ray) : Ray :=
  ⟨ray.position + distance * ray.slope, ray.slope⟩

/-- Paraxial constant-gradient motion with fixed longitudinal speed. -/
def magnet (length curvature : Real) (ray : Ray) : Ray :=
  ⟨ray.position + length * ray.slope + curvature * length ^ 2 / 2,
    ray.slope + curvature * length⟩

theorem magnet_transport_satisfies_the_actual_constant_gradient_equations
    (ray : Ray) (curvature length : Real) :
    HasDerivAt (fun x => (magnet x curvature ray).position)
      (magnet length curvature ray).slope length ∧
      HasDerivAt (fun x => (magnet x curvature ray).slope) curvature length := by
  constructor
  · convert ((hasDerivAt_const length ray.position).add
      ((hasDerivAt_id length).mul_const ray.slope)).add
        ((((hasDerivAt_id length).pow 2).const_mul curvature).div_const 2) using 1
    dsimp [magnet]
    ring
  · convert (hasDerivAt_const length ray.slope).add
      ((hasDerivAt_id length).const_mul curvature) using 1
    dsimp [magnet]
    ring

structure Geometry where
  sourceDrift : Real
  firstLength : Real
  firstToSlit : Real
  slitToSecond : Real
  secondLength : Real
  detectorDrift : Real

namespace Geometry

def PhysicalAt (g : Geometry) : Prop :=
  0 ≤ g.sourceDrift ∧ 0 < g.firstLength ∧ 0 ≤ g.firstToSlit ∧
    0 ≤ g.slitToSecond ∧ 0 < g.secondLength ∧ 0 ≤ g.detectorDrift

def slitDistance (g : Geometry) : Real :=
  g.sourceDrift + g.firstLength + g.firstToSlit

def postSlitDistance (g : Geometry) : Real :=
  g.slitToSecond + g.secondLength + g.detectorDrift

def detectorDistance (g : Geometry) : Real :=
  g.slitDistance + g.postSlitDistance

def firstFactor (g : Geometry) : Real :=
  g.firstLength * (2 * g.sourceDrift + g.firstLength) *
    g.postSlitDistance / g.slitDistance

def secondFactor (g : Geometry) : Real :=
  g.secondLength * (g.secondLength + 2 * g.detectorDrift)

theorem physical_geometry_has_positive_slit_distance
    (g : Geometry) (physical : g.PhysicalAt) : 0 < g.slitDistance := by
  rcases physical with ⟨h0, hA, h1, h2, hB, h3⟩
  dsimp [slitDistance]
  linarith

theorem physical_geometry_has_positive_deflection_factors
    (g : Geometry) (physical : g.PhysicalAt) :
    0 < g.firstFactor ∧ 0 < g.secondFactor := by
  have slit := g.physical_geometry_has_positive_slit_distance physical
  rcases physical with ⟨h0, hA, h1, h2, hB, h3⟩
  have post : 0 < g.postSlitDistance := by dsimp [postSlitDistance]; linarith
  dsimp [firstFactor, secondFactor]
  constructor
  · exact div_pos (mul_pos (mul_pos hA (by linarith)) post) slit
  · exact mul_pos hB (by linarith)

end Geometry

structure Apparatus where
  geometry : Geometry
  firstGradientMagnitude : Real
  secondGradientMagnitude : Real
  detectorHalfWidth : Real

structure ParticleRay where
  mass : Real
  speed : Real
  projectionBefore : Real
  projectionAfter : Real

namespace ParticleRay

def PhysicalAt (ray : ParticleRay) : Prop := 0 < ray.mass ∧ 0 < ray.speed

def unchanged (ray : ParticleRay) : ParticleRay :=
  { ray with projectionAfter := ray.projectionBefore }

end ParticleRay

namespace Apparatus

def PhysicalAt (a : Apparatus) : Prop :=
  a.geometry.PhysicalAt ∧ 0 < a.firstGradientMagnitude ∧
    0 < a.secondGradientMagnitude ∧ 0 ≤ a.detectorHalfWidth

def firstCurvature (a : Apparatus) (p : ParticleRay) : Real :=
  p.projectionBefore * a.firstGradientMagnitude / (p.mass * p.speed ^ 2)

/-- Opposite gradients do not require opposite directions of the magnetic field. -/
def secondCurvature (a : Apparatus) (p : ParticleRay) : Real :=
  -(p.projectionAfter * a.secondGradientMagnitude / (p.mass * p.speed ^ 2))

def collimatedInitialSlope (a : Apparatus) (p : ParticleRay) : Real :=
  -(a.firstCurvature p * a.geometry.firstLength *
    (a.geometry.firstLength / 2 + a.geometry.firstToSlit)) / a.geometry.slitDistance

def atSlit (a : Apparatus) (p : ParticleRay) : Ray :=
  drift a.geometry.firstToSlit
    (magnet a.geometry.firstLength (a.firstCurvature p)
      (drift a.geometry.sourceDrift ⟨0, a.collimatedInitialSlope p⟩))

def atDetector (a : Apparatus) (p : ParticleRay) : Ray :=
  drift a.geometry.detectorDrift
    (magnet a.geometry.secondLength (a.secondCurvature p)
      (drift a.geometry.slitToSecond (a.atSlit p)))

/-- The two unnumbered deflections printed on journal p. 528. The second
one is subtracted because the gradients point in opposite directions. -/
def firstPrintedDeflection (a : Apparatus) (p : ParticleRay) : Real :=
  (p.projectionBefore / (2 * p.mass * p.speed ^ 2)) *
    a.firstGradientMagnitude * a.geometry.firstFactor

def secondPrintedDeflection (a : Apparatus) (p : ParticleRay) : Real :=
  (p.projectionAfter / (2 * p.mass * p.speed ^ 2)) *
    a.secondGradientMagnitude * a.geometry.secondFactor

def MatchedGradientGeometryAt (a : Apparatus) : Prop :=
  a.firstGradientMagnitude * a.geometry.firstFactor =
    a.secondGradientMagnitude * a.geometry.secondFactor

def AcceptedAt (a : Apparatus) (p : ParticleRay) : Prop :=
  |(a.atDetector p).position| ≤ a.detectorHalfWidth

def acceptance (a : Apparatus) (p : ParticleRay) : Real := by
  classical
  exact if a.AcceptedAt p then 1 else 0

theorem the_selected_initial_slope_passes_through_the_actual_slit
    (a : Apparatus) (p : ParticleRay)
    (slit : a.geometry.slitDistance ≠ 0) :
    (a.atSlit p).position = 0 := by
  dsimp [atSlit, drift, magnet, collimatedInitialSlope]
  field_simp
  simp only [Geometry.slitDistance] at *
  ring

theorem composed_ray_transport_has_the_printed_detector_deflection
    (a : Apparatus) (p : ParticleRay)
    (slit : a.geometry.slitDistance ≠ 0)
    (mass : p.mass ≠ 0) (speed : p.speed ≠ 0) :
    (a.atDetector p).position =
      a.firstPrintedDeflection p - a.secondPrintedDeflection p := by
  dsimp [atDetector, atSlit, drift, magnet, collimatedInitialSlope,
    firstCurvature, secondCurvature, firstPrintedDeflection, secondPrintedDeflection,
    Geometry.firstFactor, Geometry.secondFactor]
  field_simp
  simp only [Geometry.slitDistance, Geometry.postSlitDistance] at *
  ring

theorem matched_gradient_geometry_computes_the_projection_difference
    (a : Apparatus) (p : ParticleRay) (physical : a.PhysicalAt)
    (particle : p.PhysicalAt) (matched : a.MatchedGradientGeometryAt) :
    (a.atDetector p).position =
      (p.projectionBefore - p.projectionAfter) *
        (a.firstGradientMagnitude * a.geometry.firstFactor) /
          (2 * p.mass * p.speed ^ 2) := by
  rw [a.composed_ray_transport_has_the_printed_detector_deflection p
    (ne_of_gt (a.geometry.physical_geometry_has_positive_slit_distance physical.1))
    (ne_of_gt particle.1) (ne_of_gt particle.2)]
  dsimp [firstPrintedDeflection, secondPrintedDeflection]
  have term :
      p.projectionAfter / (2 * p.mass * p.speed ^ 2) *
        a.secondGradientMagnitude * a.geometry.secondFactor =
      p.projectionAfter / (2 * p.mass * p.speed ^ 2) *
        (a.firstGradientMagnitude * a.geometry.firstFactor) := by
    rw [mul_assoc, ← matched]
  rw [term]
  ring

theorem matched_fields_refocus_exactly_the_unchanged_projection
    (a : Apparatus) (p : ParticleRay) (physical : a.PhysicalAt)
    (particle : p.PhysicalAt) (matched : a.MatchedGradientGeometryAt) :
    (a.atDetector p).position = 0 ↔ p.projectionBefore = p.projectionAfter := by
  rw [a.matched_gradient_geometry_computes_the_projection_difference p
    physical particle matched]
  have coefficient := mul_pos physical.2.1
    (a.geometry.physical_geometry_has_positive_deflection_factors physical.1).1
  have denominator : (2 * p.mass * p.speed ^ 2) ≠ 0 := by
    exact ne_of_gt (mul_pos (mul_pos (by norm_num) particle.1) (sq_pos_of_pos particle.2))
  simp [div_eq_zero_iff, denominator, ne_of_gt coefficient, sub_eq_zero]

theorem matched_fields_transmit_each_unchanged_positive_speed_ray
    (a : Apparatus) (p : ParticleRay) (physical : a.PhysicalAt)
    (particle : p.PhysicalAt) (matched : a.MatchedGradientGeometryAt) :
    a.acceptance p.unchanged = 1 := by
  have zero := (a.matched_fields_refocus_exactly_the_unchanged_projection
    p.unchanged physical particle matched).2 rfl
  simp [acceptance, AcceptedAt, zero, physical.2.2.2]

theorem aperture_acceptance_is_a_bounded_indicator (a : Apparatus) (p : ParticleRay) :
    0 ≤ a.acceptance p ∧ a.acceptance p ≤ 1 := by
  unfold acceptance
  split_ifs <;> norm_num

theorem a_resolved_projection_change_misses_the_actual_detector
    (a : Apparatus) (p : ParticleRay)
    (resolved : a.detectorHalfWidth < |(a.atDetector p).position|) :
    a.acceptance p = 0 := by
  simp [acceptance, AcceptedAt, not_le.mpr resolved]

end Apparatus

/-- Speed and magnetic projections before/after the selected transition.
An arbitrary measure allows continuous beams as well as finite controls. -/
abbrev Packet := Real × (Real × Real)

structure BeamData where
  apparatus : Apparatus
  molecularMass : Real
  sourceMeasure : Measure Packet
  transmission : Packet -> Real
  transitionProbability : Packet -> Real
  detectorGain : Real
  baselineBackground : Real
  drivenBackground : Real

namespace BeamData

def ray (data : BeamData) (packet : Packet) : ParticleRay :=
  ⟨data.molecularMass, packet.1, packet.2.1, packet.2.2⟩

def referenceIntensity (data : BeamData) : Real := ∫ _packet, (1 : Real) ∂data.sourceMeasure

def baselineDensity (data : BeamData) (packet : Packet) : Real :=
  data.transmission packet * data.apparatus.acceptance (data.ray packet).unchanged

def drivenDensity (data : BeamData) (packet : Packet) : Real :=
  data.transmission packet *
    ((1 - data.transitionProbability packet) *
        data.apparatus.acceptance (data.ray packet).unchanged +
      data.transitionProbability packet * data.apparatus.acceptance (data.ray packet))

def rejectedTransitionDensity (data : BeamData) (packet : Packet) : Real :=
  data.transmission packet * data.transitionProbability packet *
    (1 - data.apparatus.acceptance (data.ray packet))

/-- Predicted mean flux, not a finite-run integer detection count. -/
def baselineIntensity (data : BeamData) : Real :=
  ∫ packet, data.baselineDensity packet ∂data.sourceMeasure

/-- The transition probability weights the mean detected flux of the same beam. -/
def drivenIntensity (data : BeamData) : Real :=
  ∫ packet, data.drivenDensity packet ∂data.sourceMeasure

def baselineSignal (data : BeamData) : Real :=
  data.detectorGain * data.baselineIntensity + data.baselineBackground

def drivenSignal (data : BeamData) : Real :=
  data.detectorGain * data.drivenIntensity + data.drivenBackground

def PhysicalAt (data : BeamData) : Prop :=
  data.apparatus.PhysicalAt ∧ 0 < data.molecularMass ∧
    IsFiniteMeasure data.sourceMeasure ∧ 0 < data.referenceIntensity ∧
      (∀ᵐ packet ∂data.sourceMeasure, 0 < packet.1 ∧
        0 ≤ data.transmission packet ∧ data.transmission packet ≤ 1 ∧
          0 ≤ data.transitionProbability packet ∧ data.transitionProbability packet ≤ 1)

def IntegralDomainAt (data : BeamData) : Prop :=
  Integrable data.baselineDensity data.sourceMeasure ∧
    Integrable data.drivenDensity data.sourceMeasure ∧
      Integrable data.rejectedTransitionDensity data.sourceMeasure

def ControlledDetectorAt (data : BeamData) : Prop :=
  0 < data.detectorGain ∧ data.drivenBackground = data.baselineBackground

def responsivePackets (data : BeamData) : Set Packet :=
  {packet | 0 < data.transmission packet ∧ 0 < data.transitionProbability packet ∧
    data.apparatus.detectorHalfWidth < |(data.apparatus.atDetector (data.ray packet)).position|}

def ResponsivePopulationAt (data : BeamData) : Prop :=
  0 < data.sourceMeasure data.responsivePackets

theorem actual_refocusing_makes_baseline_acceptance_one
    (data : BeamData) (physical : data.PhysicalAt)
    (matched : data.apparatus.MatchedGradientGeometryAt) :
    ∀ᵐ packet ∂data.sourceMeasure,
      data.apparatus.acceptance (data.ray packet).unchanged = 1 := by
  filter_upwards [physical.2.2.2.2] with packet domain
  exact data.apparatus.matched_fields_transmit_each_unchanged_positive_speed_ray
    (data.ray packet) physical.1 ⟨physical.2.1, domain.1⟩ matched

theorem the_actual_readout_loss_is_the_rejected_transition_integral
    (data : BeamData) (physical : data.PhysicalAt)
    (matched : data.apparatus.MatchedGradientGeometryAt)
    (integrable : data.IntegralDomainAt) :
    data.baselineIntensity - data.drivenIntensity =
      ∫ packet, data.rejectedTransitionDensity packet ∂data.sourceMeasure := by
  rw [baselineIntensity, drivenIntensity, ← integral_sub integrable.1 integrable.2.1]
  apply integral_congr_ae
  filter_upwards [data.actual_refocusing_makes_baseline_acceptance_one physical matched]
    with packet accepted
  dsimp [baselineDensity, drivenDensity, rejectedTransitionDensity]
  rw [accepted]
  ring

theorem a_populated_resolved_transition_has_strictly_positive_loss
    (data : BeamData) (physical : data.PhysicalAt)
    (integrable : data.IntegralDomainAt) (population : data.ResponsivePopulationAt) :
    0 < ∫ packet, data.rejectedTransitionDensity packet ∂data.sourceMeasure := by
  have nonnegative : 0 ≤ᵐ[data.sourceMeasure] data.rejectedTransitionDensity := by
    filter_upwards [physical.2.2.2.2] with packet domain
    exact mul_nonneg (mul_nonneg domain.2.1 domain.2.2.2.1)
      (sub_nonneg.mpr (data.apparatus.aperture_acceptance_is_a_bounded_indicator
        (data.ray packet)).2)
  have support : data.responsivePackets ⊆ Function.support data.rejectedTransitionDensity := by
    intro packet responsive
    have missed := data.apparatus.a_resolved_projection_change_misses_the_actual_detector
      (data.ray packet) responsive.2.2
    apply ne_of_gt
    dsimp [rejectedTransitionDensity]
    rw [missed]
    simpa using mul_pos responsive.1 responsive.2.1
  exact (integral_pos_iff_support_of_nonneg_ae nonnegative integrable.2.2).2
    (lt_of_lt_of_le population (measure_mono support))

theorem populated_resolved_transitions_lower_the_controlled_detector_signal
    (data : BeamData) (physical : data.PhysicalAt)
    (matched : data.apparatus.MatchedGradientGeometryAt)
    (integrable : data.IntegralDomainAt)
    (population : data.ResponsivePopulationAt) (detector : data.ControlledDetectorAt) :
    data.drivenIntensity < data.baselineIntensity ∧ data.drivenSignal < data.baselineSignal := by
  have loss := data.the_actual_readout_loss_is_the_rejected_transition_integral
    physical matched integrable
  have positive := data.a_populated_resolved_transition_has_strictly_positive_loss
    physical integrable population
  have counts : data.drivenIntensity < data.baselineIntensity := by linarith
  refine ⟨counts, ?_⟩
  dsimp [drivenSignal, baselineSignal]
  rw [detector.2]
  have positive := mul_pos detector.1 (sub_pos.mpr counts)
  nlinarith

def UniformBaselineTransmissionAt (data : BeamData) (efficiency : Real) : Prop :=
  0 < efficiency ∧ efficiency ≤ 1 ∧
    (∀ᵐ packet ∂data.sourceMeasure, data.transmission packet = efficiency)

def referenceVelocityMean (data : BeamData) (test : Real -> Real) : Real :=
  (∫ packet, test packet.1 ∂data.sourceMeasure) / data.referenceIntensity

def baselineVelocityMean (data : BeamData) (test : Real -> Real) : Real :=
  (∫ packet, data.baselineDensity packet * test packet.1 ∂data.sourceMeasure) /
    data.baselineIntensity

def BaselineVelocityLawPreservedAt (data : BeamData) : Prop :=
  0 < data.baselineIntensity ∧
    ∀ test : Real -> Real, Integrable (fun packet : Packet => test packet.1) data.sourceMeasure ->
      data.baselineVelocityMean test = data.referenceVelocityMean test

theorem uniform_transmission_computes_the_actual_baseline_flux
    (data : BeamData) (physical : data.PhysicalAt)
    (matched : data.apparatus.MatchedGradientGeometryAt)
    (efficiency : Real) (uniform : data.UniformBaselineTransmissionAt efficiency) :
    data.baselineIntensity = efficiency * data.referenceIntensity := by
  dsimp [baselineIntensity, referenceIntensity]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [data.actual_refocusing_makes_baseline_acceptance_one physical matched,
    uniform.2.2] with packet accepted weight
  simp [baselineDensity, accepted, weight]

theorem uniform_baseline_loss_preserves_the_actual_velocity_law
    (data : BeamData) (physical : data.PhysicalAt)
    (matched : data.apparatus.MatchedGradientGeometryAt)
    (efficiency : Real) (uniform : data.UniformBaselineTransmissionAt efficiency) :
    data.BaselineVelocityLawPreservedAt := by
  have flux := data.uniform_transmission_computes_the_actual_baseline_flux
    physical matched efficiency uniform
  refine ⟨?_, ?_⟩
  · rw [flux]
    exact mul_pos uniform.1 physical.2.2.2.1
  intro test _integrable
  have numerator : (∫ packet, data.baselineDensity packet * test packet.1 ∂data.sourceMeasure) =
      efficiency * ∫ packet, test packet.1 ∂data.sourceMeasure := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [data.actual_refocusing_makes_baseline_acceptance_one physical matched,
      uniform.2.2] with packet accepted weight
    simp [baselineDensity, accepted, weight]
  dsimp [baselineVelocityMean, referenceVelocityMean]
  rw [numerator, flux]
  field_simp [ne_of_gt uniform.1, ne_of_gt physical.2.2.2.1]

end BeamData


namespace BeamData

theorem zero_transition_probability_preserves_the_actual_beam_intensity
    (data : BeamData)
    (absent : ∀ᵐ packet ∂data.sourceMeasure, data.transitionProbability packet = 0) :
    data.drivenIntensity = data.baselineIntensity := by
  apply integral_congr_ae
  filter_upwards [absent] with packet zero
  simp [drivenDensity, baselineDensity, zero]

theorem a_controlled_signal_drop_excludes_an_almost_everywhere_absent_transition
    (data : BeamData) (detector : data.ControlledDetectorAt)
    (drop : data.drivenSignal < data.baselineSignal) :
    ¬(∀ᵐ packet ∂data.sourceMeasure, data.transitionProbability packet = 0) := by
  intro absent
  have equality := data.zero_transition_probability_preserves_the_actual_beam_intensity absent
  dsimp [drivenSignal, baselineSignal] at drop
  rw [equality, detector.2] at drop
  exact (lt_irrefl _) drop

def drivenVelocityMean (data : BeamData) (test : Real -> Real) : Real :=
  (∫ packet, data.drivenDensity packet * test packet.1 ∂data.sourceMeasure) /
    data.drivenIntensity

end BeamData

namespace Countermodels

def apparatusGeometry : Geometry :=
  ⟨0, 1, 0, 1, 1, 0⟩

def matchedApparatus : Apparatus :=
  ⟨apparatusGeometry, 1, 2, 1 / 4⟩

def equalGradients : Apparatus :=
  { matchedApparatus with secondGradientMagnitude := 1 }

def slowRay : ParticleRay := ⟨1, 1, 1, -1⟩
def fastRay : ParticleRay := ⟨1, 3, 1, -1⟩
def slowPacket : Packet := (1, 1, -1)
def fastPacket : Packet := (3, 1, -1)

theorem the_control_geometry_has_actual_positive_unequal_geometric_factors :
    apparatusGeometry.PhysicalAt ∧
      apparatusGeometry.firstFactor = 2 ∧ apparatusGeometry.secondFactor = 1 := by
  norm_num [apparatusGeometry, Geometry.PhysicalAt, Geometry.firstFactor,
    Geometry.secondFactor, Geometry.slitDistance, Geometry.postSlitDistance]

theorem the_unequal_gradients_match_the_actual_geometry :
    matchedApparatus.PhysicalAt ∧ matchedApparatus.MatchedGradientGeometryAt := by
  norm_num [matchedApparatus, Apparatus.PhysicalAt, Apparatus.MatchedGradientGeometryAt,
    apparatusGeometry, Geometry.PhysicalAt, Geometry.firstFactor, Geometry.secondFactor,
    Geometry.slitDistance, Geometry.postSlitDistance]

theorem equal_gradient_magnitudes_do_not_establish_refocusing :
    (equalGradients.PhysicalAt ∧ slowRay.PhysicalAt ∧
      equalGradients.firstGradientMagnitude = equalGradients.secondGradientMagnitude) ∧
        ¬(equalGradients.atDetector slowRay.unchanged).position = 0 := by
  norm_num [equalGradients, matchedApparatus, apparatusGeometry,
    Apparatus.PhysicalAt, Geometry.PhysicalAt, ParticleRay.PhysicalAt,
    ParticleRay.unchanged, slowRay, Apparatus.atDetector, Apparatus.atSlit, drift,
    magnet, Apparatus.collimatedInitialSlope, Apparatus.firstCurvature,
    Apparatus.secondCurvature, Geometry.slitDistance]
  change ¬(0 + 1 / 2 + 0 : Real) = 0
  norm_num

theorem a_changed_projection_need_not_miss_a_finite_detector :
    (matchedApparatus.PhysicalAt ∧ matchedApparatus.MatchedGradientGeometryAt ∧
      fastRay.PhysicalAt ∧ fastRay.projectionBefore ≠ fastRay.projectionAfter ∧
        (matchedApparatus.atDetector fastRay).position = 2 / 9) ∧
      ¬(matchedApparatus.acceptance fastRay = 0) := by
  refine ⟨⟨the_unequal_gradients_match_the_actual_geometry.1,
    the_unequal_gradients_match_the_actual_geometry.2, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [fastRay, ParticleRay.PhysicalAt]
  · norm_num [fastRay]
  · norm_num [matchedApparatus, apparatusGeometry, fastRay, Apparatus.atDetector,
      Apparatus.atSlit, drift, magnet, Apparatus.collimatedInitialSlope,
      Apparatus.firstCurvature, Apparatus.secondCurvature, Geometry.slitDistance]
    change (0 + 1 / 18 + 1 / 18 + 1 / 9 : Real) = 2 / 9
    norm_num
  · norm_num [matchedApparatus, apparatusGeometry, fastRay, Apparatus.acceptance,
      Apparatus.AcceptedAt, Apparatus.atDetector, Apparatus.atSlit, drift, magnet,
      Apparatus.collimatedInitialSlope, Apparatus.firstCurvature, Apparatus.secondCurvature,
      Geometry.slitDistance]
    change |(0 + 1 / 18 + 1 / 18 + 1 / 9 : Real)| ≤ 1 / 4
    norm_num

def twoSpeedMeasure : Measure Packet := Measure.dirac slowPacket + Measure.dirac fastPacket

theorem the_two_speed_integral_uses_both_actual_packets (f : Packet -> Real) :
    (∫ packet, f packet ∂twoSpeedMeasure) = f slowPacket + f fastPacket := by
  rw [twoSpeedMeasure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp))]
  simp

theorem every_two_speed_integrand_is_integrable (f : Packet -> Real) :
    Integrable f twoSpeedMeasure :=
  (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

def partlyResolvedBeam : BeamData where
  apparatus := matchedApparatus
  molecularMass := 1
  sourceMeasure := twoSpeedMeasure
  transmission := fun _ => 1
  transitionProbability := fun _ => 1 / 2
  detectorGain := 1
  baselineBackground := 0
  drivenBackground := 0

theorem the_two_speed_beam_is_inhabited_physical_and_integrable :
    partlyResolvedBeam.PhysicalAt ∧ partlyResolvedBeam.IntegralDomainAt ∧
      partlyResolvedBeam.apparatus.MatchedGradientGeometryAt ∧
        partlyResolvedBeam.ControlledDetectorAt := by
  refine ⟨⟨the_unequal_gradients_match_the_actual_geometry.1, by norm_num [partlyResolvedBeam],
    ?_, ?_, ?_⟩, ⟨every_two_speed_integrand_is_integrable _,
      every_two_speed_integrand_is_integrable _, every_two_speed_integrand_is_integrable _⟩,
    the_unequal_gradients_match_the_actual_geometry.2, ?_⟩
  · dsimp [partlyResolvedBeam, twoSpeedMeasure]
    infer_instance
  · norm_num [BeamData.referenceIntensity, partlyResolvedBeam,
      the_two_speed_integral_uses_both_actual_packets]
    norm_num [twoSpeedMeasure, measureReal_def]
  · norm_num [partlyResolvedBeam, twoSpeedMeasure, ae_add_measure_iff, ae_dirac_eq,
      slowPacket, fastPacket]
  · norm_num [BeamData.ControlledDetectorAt, partlyResolvedBeam]

theorem the_actual_aperture_distinguishes_slow_and_fast_changed_rays :
    matchedApparatus.acceptance slowRay = 0 ∧ matchedApparatus.acceptance fastRay = 1 := by
  norm_num [matchedApparatus, apparatusGeometry, fastRay, slowRay, Apparatus.acceptance,
    Apparatus.AcceptedAt, Apparatus.atDetector, Apparatus.atSlit, drift, magnet,
    Apparatus.collimatedInitialSlope, Apparatus.firstCurvature, Apparatus.secondCurvature,
    Geometry.slitDistance]
  change (1 : Real) / 4 < |(0 + 1 / 2 + 1 / 2 + 1 : Real)| ∧
    |(0 + 1 / 18 + 1 / 18 + 1 / 9 : Real)| ≤ 1 / 4
  norm_num

theorem the_beam_integrates_its_actual_baseline_driven_and_rejected_weights :
    partlyResolvedBeam.referenceIntensity = 2 ∧ partlyResolvedBeam.baselineIntensity = 2 ∧
      partlyResolvedBeam.drivenIntensity = 3 / 2 ∧
        (∫ packet, partlyResolvedBeam.rejectedTransitionDensity packet
          ∂partlyResolvedBeam.sourceMeasure) = 1 / 2 := by
  norm_num [BeamData.referenceIntensity, BeamData.baselineIntensity, BeamData.drivenIntensity,
    partlyResolvedBeam, the_two_speed_integral_uses_both_actual_packets,
    BeamData.baselineDensity, BeamData.drivenDensity, BeamData.rejectedTransitionDensity,
    BeamData.ray, slowPacket, fastPacket, matchedApparatus, apparatusGeometry,
    ParticleRay.unchanged, Apparatus.acceptance, Apparatus.AcceptedAt,
    Apparatus.atDetector, Apparatus.atSlit, drift, magnet, Apparatus.collimatedInitialSlope,
    Apparatus.firstCurvature, Apparatus.secondCurvature, Geometry.slitDistance]
  norm_num [twoSpeedMeasure, measureReal_def]
  change (1 / 2 + 0 + 1 : Real) = 3 / 2
  norm_num

theorem the_resolved_subset_of_the_actual_beam_has_positive_source_measure :
    partlyResolvedBeam.ResponsivePopulationAt := by
  have member : slowPacket ∈ partlyResolvedBeam.responsivePackets := by
    norm_num [BeamData.responsivePackets, partlyResolvedBeam, BeamData.ray, slowPacket,
      matchedApparatus, apparatusGeometry, Apparatus.atDetector, Apparatus.atSlit, drift,
      magnet, Apparatus.collimatedInitialSlope, Apparatus.firstCurvature,
      Apparatus.secondCurvature, Geometry.slitDistance]
    change (1 : Real) / 4 < |(1 + 1 : Real)|
    norm_num
  change 0 < (Measure.dirac slowPacket + Measure.dirac fastPacket)
    partlyResolvedBeam.responsivePackets
  rw [Measure.add_apply]
  have first : (Measure.dirac slowPacket) partlyResolvedBeam.responsivePackets = 1 := by
    simp [member]
  rw [first]
  positivity

theorem the_generic_readout_deduction_applies_to_the_partly_resolved_beam :
    partlyResolvedBeam.drivenIntensity < partlyResolvedBeam.baselineIntensity ∧
      partlyResolvedBeam.drivenSignal < partlyResolvedBeam.baselineSignal :=
  partlyResolvedBeam.populated_resolved_transitions_lower_the_controlled_detector_signal
    the_two_speed_beam_is_inhabited_physical_and_integrable.1
    the_two_speed_beam_is_inhabited_physical_and_integrable.2.2.1
    the_two_speed_beam_is_inhabited_physical_and_integrable.2.1
    the_resolved_subset_of_the_actual_beam_has_positive_source_measure
    the_two_speed_beam_is_inhabited_physical_and_integrable.2.2.2

theorem the_resonant_loss_changes_the_actual_detected_velocity_mean :
    (partlyResolvedBeam.PhysicalAt ∧ partlyResolvedBeam.baselineVelocityMean id = 2 ∧
      partlyResolvedBeam.drivenVelocityMean id = 7 / 3) ∧
        ¬(partlyResolvedBeam.drivenVelocityMean id = partlyResolvedBeam.baselineVelocityMean id) := by
  have baseline := the_beam_integrates_its_actual_baseline_driven_and_rejected_weights.2.1
  have driven := the_beam_integrates_its_actual_baseline_driven_and_rejected_weights.2.2.1
  have values : partlyResolvedBeam.baselineVelocityMean id = 2 ∧
      partlyResolvedBeam.drivenVelocityMean id = 7 / 3 := by
    unfold BeamData.baselineVelocityMean BeamData.drivenVelocityMean
    rw [baseline, driven]
    norm_num [partlyResolvedBeam, the_two_speed_integral_uses_both_actual_packets,
      BeamData.baselineDensity, BeamData.drivenDensity, BeamData.ray, slowPacket, fastPacket,
      matchedApparatus, apparatusGeometry, ParticleRay.unchanged, Apparatus.acceptance,
      Apparatus.AcceptedAt, Apparatus.atDetector, Apparatus.atSlit, drift, magnet,
      Apparatus.collimatedInitialSlope, Apparatus.firstCurvature, Apparatus.secondCurvature,
      Geometry.slitDistance]
    change (2 : Real) = 2 ∧ (1 / 2 + 0 + 3 : Real) / (3 / 2) = 7 / 3
    norm_num
  refine ⟨⟨the_two_speed_beam_is_inhabited_physical_and_integrable.1, values.1, values.2⟩, ?_⟩
  rw [values.1, values.2]
  norm_num

/-- A finite control near the reported 95 percent baseline, not a fitted
experimental efficiency or a claim that the paper states an exact fraction. -/
def uniformBaselineLoss : BeamData :=
  { partlyResolvedBeam with transmission := fun _ => 19 / 20 }

theorem a_uniform_baseline_loss_preserves_velocity_shape_but_not_total_intensity :
    (uniformBaselineLoss.PhysicalAt ∧
      uniformBaselineLoss.apparatus.MatchedGradientGeometryAt ∧
        uniformBaselineLoss.BaselineVelocityLawPreservedAt ∧
          uniformBaselineLoss.baselineIntensity = 19 / 10) ∧
      ¬(uniformBaselineLoss.baselineIntensity = uniformBaselineLoss.referenceIntensity) := by
  have physical : uniformBaselineLoss.PhysicalAt := by
    refine ⟨the_unequal_gradients_match_the_actual_geometry.1, by norm_num [uniformBaselineLoss, partlyResolvedBeam],
      ?_, ?_, ?_⟩
    · dsimp [uniformBaselineLoss, partlyResolvedBeam, twoSpeedMeasure]
      infer_instance
    · norm_num [BeamData.referenceIntensity, uniformBaselineLoss, partlyResolvedBeam,
        the_two_speed_integral_uses_both_actual_packets]
      norm_num [twoSpeedMeasure, measureReal_def]
    · norm_num [uniformBaselineLoss, partlyResolvedBeam, twoSpeedMeasure,
        ae_add_measure_iff, ae_dirac_eq, slowPacket, fastPacket]
  have uniform : uniformBaselineLoss.UniformBaselineTransmissionAt (19 / 20) := by
    norm_num [BeamData.UniformBaselineTransmissionAt, uniformBaselineLoss]
  have matched : uniformBaselineLoss.apparatus.MatchedGradientGeometryAt :=
    the_unequal_gradients_match_the_actual_geometry.2
  have law := uniformBaselineLoss.uniform_baseline_loss_preserves_the_actual_velocity_law
    physical matched (19 / 20) uniform
  have flux := uniformBaselineLoss.uniform_transmission_computes_the_actual_baseline_flux
    physical matched (19 / 20) uniform
  have reference : uniformBaselineLoss.referenceIntensity = 2 := by
    norm_num [BeamData.referenceIntensity, uniformBaselineLoss, partlyResolvedBeam,
      the_two_speed_integral_uses_both_actual_packets]
    norm_num [twoSpeedMeasure, measureReal_def]
  rw [reference] at flux
  refine ⟨⟨physical, matched, law, by linarith⟩, ?_⟩
  rw [reference]
  linarith

def backgroundDriftWithoutTransitions : BeamData :=
  { partlyResolvedBeam with
    transitionProbability := fun _ => 0
    baselineBackground := 1
    drivenBackground := 0 }

theorem a_detector_signal_drop_alone_does_not_establish_quantum_transitions :
    (backgroundDriftWithoutTransitions.drivenSignal <
        backgroundDriftWithoutTransitions.baselineSignal ∧
      0 < backgroundDriftWithoutTransitions.detectorGain ∧
        backgroundDriftWithoutTransitions.drivenIntensity =
          backgroundDriftWithoutTransitions.baselineIntensity ∧
            0 < backgroundDriftWithoutTransitions.baselineIntensity) ∧
      ¬(¬(∀ᵐ packet ∂backgroundDriftWithoutTransitions.sourceMeasure,
        backgroundDriftWithoutTransitions.transitionProbability packet = 0)) := by
  have zero : ∀ᵐ packet ∂backgroundDriftWithoutTransitions.sourceMeasure,
      backgroundDriftWithoutTransitions.transitionProbability packet = 0 := by
    simp [backgroundDriftWithoutTransitions]
  have same := backgroundDriftWithoutTransitions.zero_transition_probability_preserves_the_actual_beam_intensity zero
  have baseline : backgroundDriftWithoutTransitions.baselineIntensity = 2 :=
    the_beam_integrates_its_actual_baseline_driven_and_rejected_weights.2.1
  refine ⟨⟨?_, by norm_num [backgroundDriftWithoutTransitions, partlyResolvedBeam],
    same, by rw [baseline]; norm_num⟩, ?_⟩
  · dsimp [BeamData.drivenSignal, BeamData.baselineSignal]
    rw [same]
    norm_num [backgroundDriftWithoutTransitions]
  · exact not_not_intro zero

def unresolvedOnlyBeam : BeamData :=
  { partlyResolvedBeam with sourceMeasure := Measure.dirac fastPacket }

theorem a_positive_populated_probability_does_not_supply_resolved_detector_loss :
    (unresolvedOnlyBeam.PhysicalAt ∧
      (∀ᵐ packet ∂unresolvedOnlyBeam.sourceMeasure,
        unresolvedOnlyBeam.transitionProbability packet = 1 / 2) ∧
      unresolvedOnlyBeam.baselineIntensity = 1 ∧ unresolvedOnlyBeam.drivenIntensity = 1) ∧
      ¬(unresolvedOnlyBeam.drivenIntensity < unresolvedOnlyBeam.baselineIntensity) := by
  have physical : unresolvedOnlyBeam.PhysicalAt := by
    refine ⟨the_unequal_gradients_match_the_actual_geometry.1, by norm_num [unresolvedOnlyBeam, partlyResolvedBeam],
      ?_, ?_, ?_⟩
    · dsimp [unresolvedOnlyBeam]
      infer_instance
    · norm_num [BeamData.referenceIntensity, unresolvedOnlyBeam]
    · norm_num [unresolvedOnlyBeam, partlyResolvedBeam, ae_dirac_eq, fastPacket]
  have values : unresolvedOnlyBeam.baselineIntensity = 1 ∧ unresolvedOnlyBeam.drivenIntensity = 1 := by
    norm_num [BeamData.baselineIntensity, BeamData.drivenIntensity,
      unresolvedOnlyBeam, partlyResolvedBeam, BeamData.baselineDensity, BeamData.drivenDensity,
      BeamData.ray, fastPacket, matchedApparatus, apparatusGeometry, ParticleRay.unchanged,
      Apparatus.acceptance, Apparatus.AcceptedAt, Apparatus.atDetector, Apparatus.atSlit, drift,
      magnet, Apparatus.collimatedInitialSlope, Apparatus.firstCurvature,
      Apparatus.secondCurvature, Geometry.slitDistance]
  refine ⟨⟨physical, ?_, values.1, values.2⟩, ?_⟩
  · simp [unresolvedOnlyBeam, partlyResolvedBeam]
  · rw [values.1, values.2]
    exact lt_irrefl _

def unpopulatedResponse : BeamData :=
  { unresolvedOnlyBeam with
    transitionProbability := fun packet => if packet.1 = 1 then 1 else 0 }

theorem an_unpopulated_resolvable_transition_does_not_reduce_an_inhabited_beam :
    (unpopulatedResponse.PhysicalAt ∧
      unpopulatedResponse.transitionProbability slowPacket = 1 ∧
      matchedApparatus.acceptance slowRay = 0 ∧
      unpopulatedResponse.referenceIntensity = 1 ∧
      unpopulatedResponse.drivenIntensity = unpopulatedResponse.baselineIntensity) ∧
      ¬unpopulatedResponse.ResponsivePopulationAt := by
  have absent : ∀ᵐ packet ∂unpopulatedResponse.sourceMeasure,
      unpopulatedResponse.transitionProbability packet = 0 := by
    norm_num [unpopulatedResponse, unresolvedOnlyBeam, ae_dirac_eq, fastPacket]
  have physical : unpopulatedResponse.PhysicalAt := by
    refine ⟨the_unequal_gradients_match_the_actual_geometry.1, by norm_num [unpopulatedResponse, unresolvedOnlyBeam, partlyResolvedBeam],
      ?_, ?_, ?_⟩
    · dsimp [unpopulatedResponse, unresolvedOnlyBeam]
      infer_instance
    · norm_num [BeamData.referenceIntensity, unpopulatedResponse, unresolvedOnlyBeam]
    · norm_num [unpopulatedResponse, unresolvedOnlyBeam, partlyResolvedBeam, ae_dirac_eq, fastPacket]
  refine ⟨⟨physical, by norm_num [unpopulatedResponse, slowPacket],
    the_actual_aperture_distinguishes_slow_and_fast_changed_rays.1,
    by norm_num [BeamData.referenceIntensity, unpopulatedResponse, unresolvedOnlyBeam],
    unpopulatedResponse.zero_transition_probability_preserves_the_actual_beam_intensity absent⟩, ?_⟩
  have notMember : fastPacket ∉ unpopulatedResponse.responsivePackets := by
    norm_num [BeamData.responsivePackets, unpopulatedResponse, fastPacket]
  change ¬0 < (Measure.dirac fastPacket) unpopulatedResponse.responsivePackets
  simp [notMember]

def firstMagnetOnly : Apparatus := { equalGradients with secondGradientMagnitude := 0 }
def secondMagnetOnly : Apparatus := { equalGradients with firstGradientMagnitude := 0 }

theorem equal_separate_weakening_does_not_universally_establish_matched_geometry :
    (equalGradients.PhysicalAt ∧ slowRay.PhysicalAt ∧
      firstMagnetOnly.acceptance slowRay.unchanged = 0 ∧
      secondMagnetOnly.acceptance slowRay.unchanged = 0 ∧
      firstMagnetOnly.acceptance slowRay.unchanged =
        secondMagnetOnly.acceptance slowRay.unchanged) ∧
      ¬(equalGradients.acceptance slowRay.unchanged = 1) := by
  have physical := equal_gradient_magnitudes_do_not_establish_refocusing.1
  have values : firstMagnetOnly.acceptance slowRay.unchanged = 0 ∧
      secondMagnetOnly.acceptance slowRay.unchanged = 0 ∧
      equalGradients.acceptance slowRay.unchanged = 0 := by
    norm_num [firstMagnetOnly, secondMagnetOnly, equalGradients, matchedApparatus,
      apparatusGeometry, ParticleRay.unchanged, slowRay, Apparatus.acceptance,
      Apparatus.AcceptedAt, Apparatus.atDetector, Apparatus.atSlit, drift, magnet,
      Apparatus.collimatedInitialSlope, Apparatus.firstCurvature, Apparatus.secondCurvature,
      Geometry.slitDistance]
    change (1 : Real) / 4 < |(0 + 1 / 2 + 1 / 2 : Real)| ∧
      (1 : Real) / 4 < |(-((1 : Real) / 2) + 0 : Real)| ∧
      (1 : Real) / 4 < |(0 + 1 / 2 + 0 : Real)|
    norm_num
  refine ⟨⟨physical.1, physical.2.1, values.1, values.2.1, by rw [values.1, values.2.1]⟩, ?_⟩
  rw [values.2.2]
  norm_num


theorem matched_baseline_velocity_statistics_do_not_survive_resonant_selection :
    (partlyResolvedBeam.PhysicalAt ∧ partlyResolvedBeam.BaselineVelocityLawPreservedAt ∧
      partlyResolvedBeam.baselineVelocityMean id = 2 ∧ partlyResolvedBeam.drivenVelocityMean id = 7 / 3) ∧
      ¬(partlyResolvedBeam.drivenVelocityMean id = partlyResolvedBeam.baselineVelocityMean id) := by
  obtain ⟨values, different⟩ := the_resonant_loss_changes_the_actual_detected_velocity_mean
  refine ⟨⟨values.1, ?_, values.2.1, values.2.2⟩, different⟩
  exact partlyResolvedBeam.uniform_baseline_loss_preserves_the_actual_velocity_law
    values.1 the_unequal_gradients_match_the_actual_geometry.2 1
    (by simp [BeamData.UniformBaselineTransmissionAt, partlyResolvedBeam])

end Countermodels

/-- Separate observed readings and deterministic error bounds. No statistical
coverage or finite-run equality with a model mean is implicit in these data. -/
structure SignalObservation where
  baselineReading : Real
  drivenReading : Real
  baselineError : Real
  drivenError : Real

namespace SignalObservation

def AccurateFor (observation : SignalObservation) (data : BeamData) : Prop :=
  0 ≤ observation.baselineError ∧ 0 ≤ observation.drivenError ∧
    |observation.baselineReading - data.baselineSignal| ≤ observation.baselineError ∧
      |observation.drivenReading - data.drivenSignal| ≤ observation.drivenError

def ResolvedMeanLossAt (observation : SignalObservation) (data : BeamData) : Prop :=
  observation.baselineError + observation.drivenError <
    data.baselineSignal - data.drivenSignal

def ResolvedObservedLossAt (observation : SignalObservation) : Prop :=
  observation.baselineError + observation.drivenError <
    observation.baselineReading - observation.drivenReading

theorem a_mean_loss_larger_than_the_error_budget_forces_observed_ordering
    (observation : SignalObservation) (data : BeamData)
    (accurate : observation.AccurateFor data)
    (margin : observation.ResolvedMeanLossAt data) :
    observation.drivenReading < observation.baselineReading := by
  obtain ⟨lowerBaseline, _upperBaseline⟩ := abs_le.mp accurate.2.2.1
  obtain ⟨_lowerDriven, upperDriven⟩ := abs_le.mp accurate.2.2.2
  unfold ResolvedMeanLossAt at margin
  linarith

theorem a_resolved_observed_loss_implies_a_mean_signal_loss
    (observation : SignalObservation) (data : BeamData)
    (accurate : observation.AccurateFor data)
    (resolved : observation.ResolvedObservedLossAt) :
    data.drivenSignal < data.baselineSignal := by
  obtain ⟨_lowerBaseline, upperBaseline⟩ := abs_le.mp accurate.2.2.1
  obtain ⟨lowerDriven, _upperDriven⟩ := abs_le.mp accurate.2.2.2
  unfold ResolvedObservedLossAt at resolved
  linarith

theorem a_controlled_resolved_observed_loss_excludes_absent_transitions
    (observation : SignalObservation) (data : BeamData)
    (accurate : observation.AccurateFor data)
    (resolved : observation.ResolvedObservedLossAt)
    (detector : data.ControlledDetectorAt) :
    ¬(∀ᵐ packet ∂data.sourceMeasure, data.transitionProbability packet = 0) :=
  data.a_controlled_signal_drop_excludes_an_almost_everywhere_absent_transition
    detector (observation.a_resolved_observed_loss_implies_a_mean_signal_loss data accurate resolved)

end SignalObservation

namespace Countermodels

def unresolvedMeanLossReading : SignalObservation := ⟨7 / 4, 7 / 4, 1 / 4, 1 / 4⟩

theorem a_positive_mean_signal_loss_need_not_order_every_admissible_reading :
    (partlyResolvedBeam.PhysicalAt ∧
      partlyResolvedBeam.drivenSignal < partlyResolvedBeam.baselineSignal ∧
      unresolvedMeanLossReading.AccurateFor partlyResolvedBeam) ∧
      ¬(unresolvedMeanLossReading.drivenReading < unresolvedMeanLossReading.baselineReading) := by
  have values : partlyResolvedBeam.baselineSignal = 2 ∧ partlyResolvedBeam.drivenSignal = 3 / 2 := by
    unfold BeamData.baselineSignal BeamData.drivenSignal
    rw [the_beam_integrates_its_actual_baseline_driven_and_rejected_weights.2.1,
      the_beam_integrates_its_actual_baseline_driven_and_rejected_weights.2.2.1]
    norm_num [partlyResolvedBeam]
  refine ⟨⟨the_two_speed_beam_is_inhabited_physical_and_integrable.1,
    the_generic_readout_deduction_applies_to_the_partly_resolved_beam.2, ?_⟩, ?_⟩
  · unfold SignalObservation.AccurateFor
    rw [values.1, values.2]
    norm_num [unresolvedMeanLossReading]
  · exact lt_irrefl _

def controlledBeamWithoutTransitions : BeamData :=
  { backgroundDriftWithoutTransitions with baselineBackground := 0 }

def unresolvedObservedLossReading : SignalObservation := ⟨21 / 10, 19 / 10, 1 / 10, 1 / 10⟩

theorem an_unresolved_observed_drop_does_not_establish_transitions_even_with_controlled_background :
    (controlledBeamWithoutTransitions.PhysicalAt ∧
      controlledBeamWithoutTransitions.ControlledDetectorAt ∧
      unresolvedObservedLossReading.AccurateFor controlledBeamWithoutTransitions ∧
      unresolvedObservedLossReading.drivenReading < unresolvedObservedLossReading.baselineReading) ∧
      ¬(¬(∀ᵐ packet ∂controlledBeamWithoutTransitions.sourceMeasure,
        controlledBeamWithoutTransitions.transitionProbability packet = 0)) := by
  have absent : ∀ᵐ packet ∂controlledBeamWithoutTransitions.sourceMeasure,
      controlledBeamWithoutTransitions.transitionProbability packet = 0 := by
    simp [controlledBeamWithoutTransitions, backgroundDriftWithoutTransitions]
  have physical : controlledBeamWithoutTransitions.PhysicalAt := by
    rcases the_two_speed_beam_is_inhabited_physical_and_integrable.1 with
      ⟨apparatusPhysical, massPositive, finite, positiveSource, packetDomain⟩
    refine ⟨apparatusPhysical, massPositive, finite, positiveSource, ?_⟩
    filter_upwards [packetDomain] with packet domain
    exact ⟨domain.1, domain.2.1, domain.2.2.1, le_refl 0, by norm_num [controlledBeamWithoutTransitions, backgroundDriftWithoutTransitions]⟩
  have baseline : controlledBeamWithoutTransitions.baselineIntensity = 2 :=
    the_beam_integrates_its_actual_baseline_driven_and_rejected_weights.2.1
  have driven := controlledBeamWithoutTransitions.zero_transition_probability_preserves_the_actual_beam_intensity absent
  have values : controlledBeamWithoutTransitions.baselineSignal = 2 ∧
      controlledBeamWithoutTransitions.drivenSignal = 2 := by
    unfold BeamData.baselineSignal BeamData.drivenSignal
    rw [driven, baseline]
    norm_num [controlledBeamWithoutTransitions, backgroundDriftWithoutTransitions, partlyResolvedBeam]
  refine ⟨⟨physical, ?_, ?_, ?_⟩, not_not_intro absent⟩
  · norm_num [BeamData.ControlledDetectorAt, controlledBeamWithoutTransitions,
      backgroundDriftWithoutTransitions, partlyResolvedBeam]
  · unfold SignalObservation.AccurateFor
    rw [values.1, values.2]
    norm_num [unresolvedObservedLossReading]
  · norm_num [unresolvedObservedLossReading]

end Countermodels

end
end BeamRefocusing

/-!
Population-weighted magnetic-multiplet readout. The initial data describe an
incoherent mixture of magnetic sublevels, not an arbitrary coherent state.
Each final sublevel has its own Majorana probability, moment projection,
ray transport, and finite-aperture acceptance. This is the full-population
model; the preceding binary BeamData remains a selected-channel diagnostic.
-/

namespace MultipletBeam

set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped BigOperators
open MagneticSublevels BeamRefocusing

noncomputable section

structure Data (twiceSpin : Nat) where
  apparatus : Apparatus
  molecularMass : Real
  signedMoment : Real
  sourceMeasure : Measure Real
  initialPopulation : Real -> Sublevel twiceSpin -> Real
  transmission : Real -> Sublevel twiceSpin -> Real
  auxiliaryProbability : Real -> Real
  detectorGain : Real
  baselineBackground : Real
  drivenBackground : Real

namespace Data

variable {twiceSpin : Nat}

def ray (data : Data twiceSpin) (speed : Real)
    (initial final : Sublevel twiceSpin) : ParticleRay :=
  ⟨data.molecularMass, speed,
    magneticProjection twiceSpin data.signedMoment initial,
    magneticProjection twiceSpin data.signedMoment final⟩

def transition (data : Data twiceSpin) (speed : Real)
    (initial final : Sublevel twiceSpin) : Real :=
  fromAuxiliaryProbability twiceSpin (data.auxiliaryProbability speed) initial final

def referenceIntensity (data : Data twiceSpin) : Real :=
  ∫ _speed, (1 : Real) ∂data.sourceMeasure

def baselineDensity (data : Data twiceSpin) (speed : Real) : Real :=
  ∑ initial, data.initialPopulation speed initial * data.transmission speed initial *
    data.apparatus.acceptance (data.ray speed initial initial)

def drivenDensity (data : Data twiceSpin) (speed : Real) : Real :=
  ∑ initial, data.initialPopulation speed initial * data.transmission speed initial *
    ∑ final, data.transition speed initial final * data.apparatus.acceptance (data.ray speed initial final)

def rejectedTransitionDensity (data : Data twiceSpin) (speed : Real) : Real :=
  ∑ initial, data.initialPopulation speed initial * data.transmission speed initial *
    ∑ final, data.transition speed initial final * (1 - data.apparatus.acceptance (data.ray speed initial final))

def baselineIntensity (data : Data twiceSpin) : Real := ∫ speed, data.baselineDensity speed ∂data.sourceMeasure
def drivenIntensity (data : Data twiceSpin) : Real := ∫ speed, data.drivenDensity speed ∂data.sourceMeasure
def baselineSignal (data : Data twiceSpin) : Real :=
  data.detectorGain * data.baselineIntensity + data.baselineBackground
def drivenSignal (data : Data twiceSpin) : Real :=
  data.detectorGain * data.drivenIntensity + data.drivenBackground

def ChannelDomainAt (data : Data twiceSpin) (speed : Real) : Prop :=
  0 < speed ∧ (∀ initial, 0 ≤ data.initialPopulation speed initial) ∧
    (∑ initial, data.initialPopulation speed initial) = 1 ∧
      (∀ initial, 0 ≤ data.transmission speed initial ∧ data.transmission speed initial ≤ 1) ∧
        0 ≤ data.auxiliaryProbability speed ∧ data.auxiliaryProbability speed ≤ 1

def PhysicalAt (data : Data twiceSpin) : Prop :=
  data.apparatus.PhysicalAt ∧ 0 < data.molecularMass ∧ 0 < twiceSpin ∧ data.signedMoment ≠ 0 ∧
    IsFiniteMeasure data.sourceMeasure ∧ 0 < data.referenceIntensity ∧
      (∀ᵐ speed ∂data.sourceMeasure, data.ChannelDomainAt speed)

def NormalizedTransitionsAt (data : Data twiceSpin) : Prop :=
  ∀ᵐ speed ∂data.sourceMeasure, ∀ initial, ∑ final, data.transition speed initial final = 1

def IntegralDomainAt (data : Data twiceSpin) : Prop :=
  Integrable data.baselineDensity data.sourceMeasure ∧
    Integrable data.drivenDensity data.sourceMeasure ∧
      Integrable data.rejectedTransitionDensity data.sourceMeasure

def ControlledDetectorAt (data : Data twiceSpin) : Prop :=
  0 < data.detectorGain ∧ data.drivenBackground = data.baselineBackground

def responsiveSpeeds (data : Data twiceSpin) : Set Real :=
  {speed | ∃ initial final,
    0 < data.initialPopulation speed initial ∧ 0 < data.transmission speed initial ∧
      0 < data.transition speed initial final ∧
        data.apparatus.detectorHalfWidth < |(data.apparatus.atDetector (data.ray speed initial final)).position|}

def ResponsivePopulationAt (data : Data twiceSpin) : Prop := 0 < data.sourceMeasure data.responsiveSpeeds

theorem the_source_spins_have_actual_normalized_multiplet_transitions
    (data : Data twiceSpin) (sourceSpin : SourceNuclearSpinAt twiceSpin)
    (physical : data.PhysicalAt) : data.NormalizedTransitionsAt := by
  filter_upwards [physical.2.2.2.2.2.2] with speed domain
  intro initial
  exact the_three_source_nuclear_spins_have_normalized_transition_rows
    twiceSpin sourceSpin (data.auxiliaryProbability speed) domain.2.2.2.2.1 domain.2.2.2.2.2 initial

theorem every_multiplet_channel_has_nonnegative_probability
    (data : Data twiceSpin) (speed : Real) (initial final : Sublevel twiceSpin) :
    0 ≤ data.transition speed initial final :=
  the_polynomial_transition_probability_is_nonnegative _ _ _ _ _

theorem every_unchanged_sublevel_refocuses
    (data : Data twiceSpin) (physical : data.PhysicalAt)
    (matched : data.apparatus.MatchedGradientGeometryAt) (speed : Real) (positiveSpeed : 0 < speed)
    (initial : Sublevel twiceSpin) :
    data.apparatus.acceptance (data.ray speed initial initial) = 1 := by
  exact data.apparatus.matched_fields_transmit_each_unchanged_positive_speed_ray
    (data.ray speed initial initial) physical.1 ⟨physical.2.1, positiveSpeed⟩ matched

theorem normalized_rows_give_the_population_weighted_loss_identity
    (data : Data twiceSpin) (physical : data.PhysicalAt)
    (matched : data.apparatus.MatchedGradientGeometryAt) (speed : Real) (positiveSpeed : 0 < speed)
    (normalized : ∀ initial, ∑ final, data.transition speed initial final = 1) :
    data.baselineDensity speed - data.drivenDensity speed = data.rejectedTransitionDensity speed := by
  have rejected (initial : Sublevel twiceSpin) :
      (∑ final, data.transition speed initial final * (1 - data.apparatus.acceptance (data.ray speed initial final))) =
        1 - ∑ final, data.transition speed initial final * data.apparatus.acceptance (data.ray speed initial final) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, normalized initial]
  unfold baselineDensity drivenDensity rejectedTransitionDensity
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro initial _member
  rw [data.every_unchanged_sublevel_refocuses physical matched speed positiveSpeed initial, rejected initial]
  ring

theorem the_actual_signal_loss_sums_over_all_initial_and_final_sublevels
    (data : Data twiceSpin) (physical : data.PhysicalAt)
    (matched : data.apparatus.MatchedGradientGeometryAt)
    (normalized : data.NormalizedTransitionsAt) (integrable : data.IntegralDomainAt) :
    data.baselineIntensity - data.drivenIntensity =
      ∫ speed, data.rejectedTransitionDensity speed ∂data.sourceMeasure := by
  rw [baselineIntensity, drivenIntensity, ← integral_sub integrable.1 integrable.2.1]
  apply integral_congr_ae
  filter_upwards [physical.2.2.2.2.2.2, normalized] with speed domain rows
  exact data.normalized_rows_give_the_population_weighted_loss_identity physical matched speed domain.1 rows

theorem every_rejected_population_density_is_nonnegative
    (data : Data twiceSpin) (speed : Real) (domain : data.ChannelDomainAt speed) :
    0 ≤ data.rejectedTransitionDensity speed := by
  apply Finset.sum_nonneg
  intro initial _member
  apply mul_nonneg (mul_nonneg (domain.2.1 initial) (domain.2.2.2.1 initial).1)
  apply Finset.sum_nonneg
  intro final _member
  exact mul_nonneg (data.every_multiplet_channel_has_nonnegative_probability speed initial final)
    (sub_nonneg.mpr (data.apparatus.aperture_acceptance_is_a_bounded_indicator (data.ray speed initial final)).2)

theorem an_actually_populated_resolved_channel_has_positive_density
    (data : Data twiceSpin) (speed : Real) (domain : data.ChannelDomainAt speed)
    (responsive : speed ∈ data.responsiveSpeeds) :
    0 < data.rejectedTransitionDensity speed := by
  obtain ⟨initial, final, population, transmission, probability, resolved⟩ := responsive
  have missed := data.apparatus.a_resolved_projection_change_misses_the_actual_detector
    (data.ray speed initial final) resolved
  have channelNonnegative (target : Sublevel twiceSpin) :
      0 ≤ data.transition speed initial target * (1 - data.apparatus.acceptance (data.ray speed initial target)) :=
    mul_nonneg (data.every_multiplet_channel_has_nonnegative_probability speed initial target)
      (sub_nonneg.mpr (data.apparatus.aperture_acceptance_is_a_bounded_indicator (data.ray speed initial target)).2)
  have channelPositive : 0 < data.transition speed initial final *
      (1 - data.apparatus.acceptance (data.ray speed initial final)) := by simpa [missed] using probability
  have sumPositive := lt_of_lt_of_le channelPositive
    (Finset.single_le_sum (fun target _member => channelNonnegative target) (Finset.mem_univ final))
  apply lt_of_lt_of_le (mul_pos (mul_pos population transmission) sumPositive)
  apply Finset.single_le_sum _ (Finset.mem_univ initial)
  intro level _member
  apply mul_nonneg (mul_nonneg (domain.2.1 level) (domain.2.2.2.1 level).1)
  apply Finset.sum_nonneg
  intro target _member
  exact mul_nonneg (data.every_multiplet_channel_has_nonnegative_probability speed level target)
    (sub_nonneg.mpr (data.apparatus.aperture_acceptance_is_a_bounded_indicator (data.ray speed level target)).2)

theorem a_populated_resolved_multiplet_lowers_the_controlled_signal
    (data : Data twiceSpin) (physical : data.PhysicalAt)
    (matched : data.apparatus.MatchedGradientGeometryAt) (normalized : data.NormalizedTransitionsAt)
    (integrable : data.IntegralDomainAt) (population : data.ResponsivePopulationAt)
    (detector : data.ControlledDetectorAt) :
    data.drivenIntensity < data.baselineIntensity ∧ data.drivenSignal < data.baselineSignal := by
  have nonnegative : 0 ≤ᵐ[data.sourceMeasure] data.rejectedTransitionDensity := by
    filter_upwards [physical.2.2.2.2.2.2] with speed domain
    exact data.every_rejected_population_density_is_nonnegative speed domain
  have support : data.responsiveSpeeds ≤ᵐ[data.sourceMeasure] Function.support data.rejectedTransitionDensity := by
    filter_upwards [physical.2.2.2.2.2.2] with speed domain responsive
    exact ne_of_gt (data.an_actually_populated_resolved_channel_has_positive_density speed domain responsive)
  have positive := (integral_pos_iff_support_of_nonneg_ae nonnegative integrable.2.2).2
    (lt_of_lt_of_le population (measure_mono_ae support))
  have loss := data.the_actual_signal_loss_sums_over_all_initial_and_final_sublevels physical matched normalized integrable
  have intensity : data.drivenIntensity < data.baselineIntensity := by linarith
  refine ⟨intensity, ?_⟩
  dsimp [drivenSignal, baselineSignal]
  rw [detector.2]
  have gainLoss := mul_pos detector.1 (sub_pos.mpr intensity)
  nlinarith

def PopulatedReorientationAbsentAt (data : Data twiceSpin) (speed : Real) : Prop :=
  ∀ initial final, initial ≠ final ->
    data.initialPopulation speed initial * data.transition speed initial final = 0

theorem absent_populated_reorientation_has_zero_rejected_density
    (data : Data twiceSpin) (physical : data.PhysicalAt)
    (matched : data.apparatus.MatchedGradientGeometryAt) (speed : Real) (positiveSpeed : 0 < speed)
    (absent : data.PopulatedReorientationAbsentAt speed) :
    data.rejectedTransitionDensity speed = 0 := by
  unfold rejectedTransitionDensity
  apply Finset.sum_eq_zero
  intro initial _member
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro final _member
  by_cases same : initial = final
  · subst final
    rw [data.every_unchanged_sublevel_refocuses physical matched speed positiveSpeed initial]
    ring
  · calc
      _ = data.transmission speed initial *
          (data.initialPopulation speed initial * data.transition speed initial final) *
            (1 - data.apparatus.acceptance (data.ray speed initial final)) := by ring
      _ = 0 := by rw [absent initial final same]; ring

theorem a_controlled_multiplet_signal_drop_requires_populated_reorientation
    (data : Data twiceSpin) (physical : data.PhysicalAt)
    (matched : data.apparatus.MatchedGradientGeometryAt) (normalized : data.NormalizedTransitionsAt)
    (integrable : data.IntegralDomainAt) (detector : data.ControlledDetectorAt)
    (drop : data.drivenSignal < data.baselineSignal) :
    ¬(∀ᵐ speed ∂data.sourceMeasure, data.PopulatedReorientationAbsentAt speed) := by
  intro absent
  have zero : (∫ speed, data.rejectedTransitionDensity speed ∂data.sourceMeasure) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [physical.2.2.2.2.2.2, absent] with speed domain noChange
    exact data.absent_populated_reorientation_has_zero_rejected_density physical matched speed domain.1 noChange
  have loss := data.the_actual_signal_loss_sums_over_all_initial_and_final_sublevels physical matched normalized integrable
  rw [zero, sub_eq_zero] at loss
  dsimp [drivenSignal, baselineSignal] at drop
  rw [detector.2, loss] at drop
  exact (lt_irrefl _ drop)

def UniformBaselineTransmissionAt (data : Data twiceSpin) (efficiency : Real) : Prop :=
  0 < efficiency ∧ efficiency ≤ 1 ∧
    (∀ᵐ speed ∂data.sourceMeasure, ∀ initial, data.transmission speed initial = efficiency)

def referenceVelocityMean (data : Data twiceSpin) (test : Real -> Real) : Real :=
  (∫ speed, test speed ∂data.sourceMeasure) / data.referenceIntensity

def baselineVelocityMean (data : Data twiceSpin) (test : Real -> Real) : Real :=
  (∫ speed, data.baselineDensity speed * test speed ∂data.sourceMeasure) / data.baselineIntensity

def BaselineVelocityLawPreservedAt (data : Data twiceSpin) : Prop :=
  0 < data.baselineIntensity ∧
    ∀ test : Real -> Real, Integrable test data.sourceMeasure ->
      data.baselineVelocityMean test = data.referenceVelocityMean test

theorem uniform_transmission_computes_the_multiplet_baseline_density
    (data : Data twiceSpin) (physical : data.PhysicalAt)
    (matched : data.apparatus.MatchedGradientGeometryAt)
    (efficiency : Real) (uniform : data.UniformBaselineTransmissionAt efficiency) :
    ∀ᵐ speed ∂data.sourceMeasure, data.baselineDensity speed = efficiency := by
  filter_upwards [physical.2.2.2.2.2.2, uniform.2.2] with speed domain transmission
  unfold baselineDensity
  simp only [data.every_unchanged_sublevel_refocuses physical matched speed domain.1,
    transmission, mul_one, ← Finset.sum_mul, domain.2.2.1, one_mul]

theorem uniform_transmission_computes_the_multiplet_baseline_flux
    (data : Data twiceSpin) (physical : data.PhysicalAt)
    (matched : data.apparatus.MatchedGradientGeometryAt)
    (efficiency : Real) (uniform : data.UniformBaselineTransmissionAt efficiency) :
    data.baselineIntensity = efficiency * data.referenceIntensity := by
  dsimp [baselineIntensity, referenceIntensity]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [data.uniform_transmission_computes_the_multiplet_baseline_density physical matched efficiency uniform]
    with speed density
  simpa using density

theorem an_incoherent_normalized_population_preserves_the_uniform_baseline_velocity_law
    (data : Data twiceSpin) (physical : data.PhysicalAt)
    (matched : data.apparatus.MatchedGradientGeometryAt)
    (efficiency : Real) (uniform : data.UniformBaselineTransmissionAt efficiency) :
    data.BaselineVelocityLawPreservedAt := by
  have flux := data.uniform_transmission_computes_the_multiplet_baseline_flux physical matched efficiency uniform
  refine ⟨?_, ?_⟩
  · rw [flux]
    exact mul_pos uniform.1 physical.2.2.2.2.2.1
  intro test _integrable
  have numerator : (∫ speed, data.baselineDensity speed * test speed ∂data.sourceMeasure) =
      efficiency * ∫ speed, test speed ∂data.sourceMeasure := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [data.uniform_transmission_computes_the_multiplet_baseline_density physical matched efficiency uniform]
      with speed density
    rw [density]
  dsimp [baselineVelocityMean, referenceVelocityMean]
  rw [numerator, flux]
  field_simp [ne_of_gt uniform.1]

def channelIntensity (data : Data twiceSpin) (initial final : Sublevel twiceSpin) : Real :=
  ∫ speed, data.initialPopulation speed initial * data.transmission speed initial *
    data.transition speed initial final ∂data.sourceMeasure

/-- The same reading data used by the selected-channel diagnostic, now
compared with the actual population-weighted multiplet means. -/
def ObservationAccurateAt (data : Data twiceSpin) (observation : SignalObservation) : Prop :=
  0 ≤ observation.baselineError ∧ 0 ≤ observation.drivenError ∧
    |observation.baselineReading - data.baselineSignal| ≤ observation.baselineError ∧
      |observation.drivenReading - data.drivenSignal| ≤ observation.drivenError

def ObservationResolvesMeanLossAt (data : Data twiceSpin) (observation : SignalObservation) : Prop :=
  observation.baselineError + observation.drivenError < data.baselineSignal - data.drivenSignal

theorem a_resolved_multiplet_mean_loss_orders_accurate_readings
    (data : Data twiceSpin) (observation : SignalObservation)
    (accurate : data.ObservationAccurateAt observation)
    (margin : data.ObservationResolvesMeanLossAt observation) :
    observation.drivenReading < observation.baselineReading := by
  obtain ⟨lowerBaseline, _upperBaseline⟩ := abs_le.mp accurate.2.2.1
  obtain ⟨_lowerDriven, upperDriven⟩ := abs_le.mp accurate.2.2.2
  unfold ObservationResolvesMeanLossAt at margin
  linarith

theorem a_resolved_observed_loss_requires_a_multiplet_mean_loss
    (data : Data twiceSpin) (observation : SignalObservation)
    (accurate : data.ObservationAccurateAt observation)
    (resolved : observation.ResolvedObservedLossAt) :
    data.drivenSignal < data.baselineSignal := by
  obtain ⟨_lowerBaseline, upperBaseline⟩ := abs_le.mp accurate.2.2.1
  obtain ⟨lowerDriven, _upperDriven⟩ := abs_le.mp accurate.2.2.2
  unfold SignalObservation.ResolvedObservedLossAt at resolved
  linarith

theorem a_controlled_resolved_multiplet_readout_requires_populated_reorientation
    (data : Data twiceSpin) (observation : SignalObservation)
    (physical : data.PhysicalAt) (matched : data.apparatus.MatchedGradientGeometryAt)
    (normalized : data.NormalizedTransitionsAt) (integrable : data.IntegralDomainAt)
    (detector : data.ControlledDetectorAt) (accurate : data.ObservationAccurateAt observation)
    (resolved : observation.ResolvedObservedLossAt) :
    ¬(∀ᵐ speed ∂data.sourceMeasure, data.PopulatedReorientationAbsentAt speed) :=
  data.a_controlled_multiplet_signal_drop_requires_populated_reorientation
    physical matched normalized integrable detector
    (data.a_resolved_observed_loss_requires_a_multiplet_mean_loss observation accurate resolved)

end Data

namespace Countermodels

noncomputable def sourcePulse (speed : Real) : ResonanceFormulaReadout where
  staticFieldMagnitude := 1000
  oscillatingFieldAmplitude := 2
  angularMomentumMagnitude := 3 / 2
  planckConstant := 1
  magneticMoment := 3
  signedMagneticMoment := 3
  larmorFrequency := 2000
  driveFrequency := 2000
  interactionTime := 5 / (8 * speed)
  transitionProbability := 1 / 2

theorem the_common_source_pulse_has_the_target_larmor_frequency
    (speed : Real) (positive : 0 < speed) :
    (sourcePulse speed).EquationOneLarmorFrequencyAt := by
  norm_num [sourcePulse, ResonanceFormulaReadout.EquationOneLarmorFrequencyAt,
    ResonanceFormulaReadout.PhysicalFieldFrequencyDomainAt]
  positivity

theorem the_two_speeds_receive_the_same_auxiliary_probability_from_one_field_history :
    (sourcePulse 1).EquationTwoWeakOscillatingTransitionAt ∧
      (sourcePulse 5).EquationTwoWeakOscillatingTransitionAt ∧
        (sourcePulse 1).interactionTime * 1 = 5 / 8 ∧
          (sourcePulse 5).interactionTime * 5 = 5 / 8 := by
  have root : Real.sqrt (1 / 1000000 : Real) = 1 / 1000 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have quarter : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (show (0 : Real) ≤ 2 by norm_num)]
  have shifted : Real.sin (5 * Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi, neg_sq]
    exact quarter
  refine ⟨?_, ?_, by norm_num [sourcePulse], by norm_num [sourcePulse]⟩
  · norm_num [sourcePulse, ResonanceFormulaReadout.EquationTwoWeakOscillatingTransitionAt,
      ResonanceFormulaReadout.PhysicalFieldFrequencyDomainAt,
      ResonanceFormulaReadout.equationTwoDeltaValueAt,
      ResonanceFormulaReadout.equationTwoFrequencyRatioValueAt,
      ResonanceFormulaReadout.equationTwoDetuningFactorValueAt, root]
    rw [show Real.pi * (5 / 8) * 2000 * (1 / 1000) = 5 * Real.pi / 4 by ring]
    exact shifted.symm
  · norm_num [sourcePulse, ResonanceFormulaReadout.EquationTwoWeakOscillatingTransitionAt,
      ResonanceFormulaReadout.PhysicalFieldFrequencyDomainAt,
      ResonanceFormulaReadout.equationTwoDeltaValueAt,
      ResonanceFormulaReadout.equationTwoFrequencyRatioValueAt,
      ResonanceFormulaReadout.equationTwoDetuningFactorValueAt, root]
    rw [show Real.pi * (1 / 8) * 2000 * (1 / 1000) = Real.pi / 4 by ring]
    exact quarter.symm

theorem the_auxiliary_half_spin_has_a_different_moment_but_the_same_ratio :
    (sourcePulse 1).spinHalfReference.EquationOneLarmorFrequencyAt ∧
      (sourcePulse 1).spinHalfReference.angularMomentumMagnitude = 1 / 2 ∧
        (sourcePulse 1).spinHalfReference.magneticMoment = 1 ∧
          (sourcePulse 1).spinHalfReference.magneticMoment ≠ (sourcePulse 1).magneticMoment := by
  refine ⟨(sourcePulse 1).the_spin_half_reference_has_the_same_larmor_frequency
    (the_common_source_pulse_has_the_target_larmor_frequency 1 (by norm_num)), ?_⟩
  norm_num [sourcePulse, ResonanceFormulaReadout.spinHalfReference]

def beam (speed : Real) (prepared : Fin 4) : Data 3 where
  apparatus := BeamRefocusing.Countermodels.matchedApparatus
  molecularMass := 1
  signedMoment := 3
  sourceMeasure := Measure.dirac speed
  initialPopulation := fun _ initial => if initial = prepared then 1 else 0
  transmission := fun _ _ => 1
  auxiliaryProbability := fun _ => 1 / 2
  detectorGain := 1
  baselineBackground := 0
  drivenBackground := 0

theorem the_constructed_beam_uses_the_source_pulse_moment_and_auxiliary_probability
    (speed : Real) (prepared : Fin 4) :
    (beam speed prepared).signedMoment = (sourcePulse speed).signedMagneticMoment ∧
      (beam speed prepared).auxiliaryProbability speed = (sourcePulse speed).transitionProbability :=
  ⟨rfl, rfl⟩

theorem the_beam_has_an_actual_normalized_initial_population
    (speed : Real) (prepared : Fin 4) (positive : 0 < speed) :
    (beam speed prepared).ChannelDomainAt speed := by
  refine ⟨positive, ?_, ?_, ?_, by norm_num [beam], by norm_num [beam]⟩
  · intro initial
    dsimp [beam]
    split_ifs <;> norm_num
  · simp [beam]
  · intro initial
    norm_num [beam]

theorem the_finite_multiplet_beam_is_physical_and_integrable
    (speed : Real) (prepared : Fin 4) (positive : 0 < speed) :
    (beam speed prepared).PhysicalAt ∧ (beam speed prepared).IntegralDomainAt ∧
      (beam speed prepared).NormalizedTransitionsAt ∧
        (beam speed prepared).apparatus.MatchedGradientGeometryAt ∧
          (beam speed prepared).ControlledDetectorAt := by
  have physical : (beam speed prepared).PhysicalAt := by
    refine ⟨BeamRefocusing.Countermodels.the_unequal_gradients_match_the_actual_geometry.1,
      by norm_num [beam], by norm_num, by norm_num [beam], ?_, ?_, ?_⟩
    · dsimp [beam]
      infer_instance
    · simp [Data.referenceIntensity, beam]
    · simpa only [beam, ae_dirac_eq] using the_beam_has_an_actual_normalized_initial_population speed prepared positive
  refine ⟨physical, ?_, ?_, BeamRefocusing.Countermodels.the_unequal_gradients_match_the_actual_geometry.2,
    by norm_num [Data.ControlledDetectorAt, beam]⟩
  · exact ⟨integrable_dirac (by simp), integrable_dirac (by simp), integrable_dirac (by simp)⟩
  · exact (beam speed prepared).the_source_spins_have_actual_normalized_multiplet_transitions
      (by simp [SourceNuclearSpinAt]) physical

theorem the_actual_ray_deflection_is_set_by_the_two_sublevels
    (speed : Real) (prepared initial final : Fin 4) (positive : 0 < speed) :
    ((beam speed prepared).apparatus.atDetector ((beam speed prepared).ray speed initial final)).position =
      2 * ((final.val : Real) - initial.val) / speed ^ 2 := by
  have physical := (the_finite_multiplet_beam_is_physical_and_integrable speed prepared positive).1
  rw [Apparatus.matched_gradient_geometry_computes_the_projection_difference
    _ _ physical.1 ⟨by norm_num [Data.ray, beam], positive⟩
    BeamRefocusing.Countermodels.the_unequal_gradients_match_the_actual_geometry.2]
  norm_num [Data.ray, beam, magneticProjection, magneticQuantumNumber,
    BeamRefocusing.Countermodels.matchedApparatus, BeamRefocusing.Countermodels.apparatusGeometry,
    Geometry.firstFactor, Geometry.slitDistance, Geometry.postSlitDistance]
  ring

theorem the_slow_beam_detector_accepts_exactly_unchanged_sublevels
    (prepared initial final : Fin 4) :
    (beam 1 prepared).apparatus.acceptance ((beam 1 prepared).ray 1 initial final) =
      if initial = final then 1 else 0 := by
  unfold Apparatus.acceptance Apparatus.AcceptedAt
  rw [the_actual_ray_deflection_is_set_by_the_two_sublevels 1 prepared initial final (by norm_num)]
  fin_cases initial <;> fin_cases final <;>
    norm_num [beam, BeamRefocusing.Countermodels.matchedApparatus]

theorem the_fast_beam_detector_accepts_every_final_sublevel
    (prepared initial final : Fin 4) :
    (beam 5 prepared).apparatus.acceptance ((beam 5 prepared).ray 5 initial final) = 1 := by
  unfold Apparatus.acceptance Apparatus.AcceptedAt
  rw [the_actual_ray_deflection_is_set_by_the_two_sublevels 5 prepared initial final (by norm_num)]
  fin_cases initial <;> fin_cases final <;>
    norm_num [beam, BeamRefocusing.Countermodels.matchedApparatus]

theorem the_half_auxiliary_probability_fills_the_actual_spin_three_half_matrix
    (speed : Real) (prepared initial final : Fin 4) :
    (beam speed prepared).transition speed initial final = spinThreeHalfEntry (1 / 2) (1 / 2) initial final := by
  convert spin_three_half_probabilities_depend_on_the_auxiliary_probability
    (1 / 2) (by norm_num) (by norm_num) initial final using 1
  norm_num

theorem the_dirac_beam_integral_uses_its_actual_speed
    (speed : Real) (prepared : Fin 4) (integrand : Real -> Real) :
    (∫ velocity, integrand velocity ∂(beam speed prepared).sourceMeasure) = integrand speed := by
  simp [beam]

theorem the_slow_beam_densities_include_every_final_sublevel (prepared : Fin 4) :
    (beam 1 prepared).baselineDensity 1 = 1 ∧ (beam 1 prepared).drivenDensity 1 = 1 / 8 := by
  have diagonal (initial : Fin 4) : spinThreeHalfEntry (1 / 2) (1 / 2) initial initial = 1 / 8 := by
    fin_cases initial <;> norm_num [spinThreeHalfEntry]
  constructor
  · unfold Data.baselineDensity
    simp only [the_slow_beam_detector_accepts_exactly_unchanged_sublevels, ite_true]
    simp [beam]
  · unfold Data.drivenDensity
    simp only [the_half_auxiliary_probability_fills_the_actual_spin_three_half_matrix,
      the_slow_beam_detector_accepts_exactly_unchanged_sublevels, mul_ite, mul_one, mul_zero]
    simp [beam]
    simpa only [one_div] using diagonal prepared

theorem the_fast_beam_densities_include_every_final_sublevel (prepared : Fin 4) :
    (beam 5 prepared).baselineDensity 5 = 1 ∧ (beam 5 prepared).drivenDensity 5 = 1 := by
  have rows (initial : Fin 4) : ∑ final, (beam 5 prepared).transition 5 initial final = 1 :=
    the_three_source_nuclear_spins_have_normalized_transition_rows 3
      (by simp [SourceNuclearSpinAt]) (1 / 2) (by norm_num) (by norm_num) initial
  constructor
  · unfold Data.baselineDensity
    simp only [the_fast_beam_detector_accepts_every_final_sublevel]
    simp [beam]
  · unfold Data.drivenDensity
    simp only [the_fast_beam_detector_accepts_every_final_sublevel, mul_one, rows]
    simp [beam]

set_option backward.isDefEq.respectTransparency false in
theorem the_slow_beam_loss_is_neither_auxiliary_nor_full_reversal_probability :
    (beam 1 0).baselineSignal = 1 ∧ (beam 1 0).drivenSignal = 1 / 8 ∧
      (beam 1 0).channelIntensity 0 3 = 1 / 8 ∧
        (beam 1 0).baselineSignal - (beam 1 0).drivenSignal = 7 / 8 ∧
          (beam 1 0).auxiliaryProbability 1 = 1 / 2 := by
  have baseline : (beam 1 0).baselineIntensity = 1 := by
    rw [Data.baselineIntensity, the_dirac_beam_integral_uses_its_actual_speed]
    exact (the_slow_beam_densities_include_every_final_sublevel 0).1
  have driven : (beam 1 0).drivenIntensity = 1 / 8 := by
    rw [Data.drivenIntensity, the_dirac_beam_integral_uses_its_actual_speed]
    exact (the_slow_beam_densities_include_every_final_sublevel 0).2
  have channel : (beam 1 0).channelIntensity 0 3 = 1 / 8 := by
    rw [Data.channelIntensity, the_dirac_beam_integral_uses_its_actual_speed,
      the_half_auxiliary_probability_fills_the_actual_spin_three_half_matrix]
    norm_num [beam, spinThreeHalfEntry]
  simp only [Data.baselineSignal, Data.drivenSignal, baseline, driven, channel]
  norm_num [beam]

theorem a_fast_reorienting_multiplet_need_not_lower_the_detector_signal :
    (beam 5 0).baselineIntensity = 1 ∧ (beam 5 0).drivenIntensity = 1 ∧
      (beam 5 0).channelIntensity 0 3 = 1 / 8 ∧
        ¬((beam 5 0).drivenSignal < (beam 5 0).baselineSignal) := by
  have baseline : (beam 5 0).baselineIntensity = 1 := by
    rw [Data.baselineIntensity, the_dirac_beam_integral_uses_its_actual_speed]
    exact (the_fast_beam_densities_include_every_final_sublevel 0).1
  have driven : (beam 5 0).drivenIntensity = 1 := by
    rw [Data.drivenIntensity, the_dirac_beam_integral_uses_its_actual_speed]
    exact (the_fast_beam_densities_include_every_final_sublevel 0).2
  have channel : (beam 5 0).channelIntensity 0 3 = 1 / 8 := by
    rw [Data.channelIntensity, the_dirac_beam_integral_uses_its_actual_speed,
      the_half_auxiliary_probability_fills_the_actual_spin_three_half_matrix]
    norm_num [beam, spinThreeHalfEntry]
  simp only [baseline, driven, channel, Data.drivenSignal, Data.baselineSignal]
  norm_num [beam]

theorem the_same_multiplet_loss_does_not_identify_a_particular_populated_pair :
    (beam 1 0).baselineSignal = (beam 1 1).baselineSignal ∧
      (beam 1 0).drivenSignal = (beam 1 1).drivenSignal ∧
        (beam 1 0).drivenSignal < (beam 1 0).baselineSignal ∧
          (beam 1 0).channelIntensity 0 3 = 1 / 8 ∧
            (beam 1 1).channelIntensity 0 3 = 0 := by
  have first := the_slow_beam_loss_is_neither_auxiliary_nor_full_reversal_probability
  have baseline : (beam 1 1).baselineIntensity = 1 := by
    rw [Data.baselineIntensity, the_dirac_beam_integral_uses_its_actual_speed]
    exact (the_slow_beam_densities_include_every_final_sublevel 1).1
  have driven : (beam 1 1).drivenIntensity = 1 / 8 := by
    rw [Data.drivenIntensity, the_dirac_beam_integral_uses_its_actual_speed]
    exact (the_slow_beam_densities_include_every_final_sublevel 1).2
  have absent : (beam 1 1).channelIntensity 0 3 = 0 := by
    rw [Data.channelIntensity, the_dirac_beam_integral_uses_its_actual_speed]
    norm_num [beam]
  refine ⟨?_, ?_, ?_, first.2.2.1, absent⟩
  · rw [first.1, Data.baselineSignal, baseline]
    norm_num [beam]
  · rw [first.2.1, Data.drivenSignal, driven]
    norm_num [beam]
  · rw [first.1, first.2.1]
    norm_num

def unresolvedMultipletMeanReading : SignalObservation := ⟨9 / 16, 9 / 16, 7 / 16, 7 / 16⟩

theorem a_multiplet_mean_loss_need_not_order_accurate_readings :
    ((beam 1 0).PhysicalAt ∧ (beam 1 0).ControlledDetectorAt ∧
      (beam 1 0).drivenSignal < (beam 1 0).baselineSignal ∧
      (beam 1 0).ObservationAccurateAt unresolvedMultipletMeanReading) ∧
      ¬(unresolvedMultipletMeanReading.drivenReading < unresolvedMultipletMeanReading.baselineReading) := by
  have data := the_finite_multiplet_beam_is_physical_and_integrable 1 0 (by norm_num)
  have values := the_slow_beam_loss_is_neither_auxiliary_nor_full_reversal_probability
  refine ⟨⟨data.1, data.2.2.2.2, ?_, ?_⟩, by norm_num [unresolvedMultipletMeanReading]⟩
  · rw [values.1, values.2.1]
    norm_num
  · unfold Data.ObservationAccurateAt
    rw [values.1, values.2.1]
    norm_num [unresolvedMultipletMeanReading]

def zeroPulseBeam : Data 3 := { beam 1 0 with auxiliaryProbability := fun _ => 0 }

def unresolvedMultipletObservedReading : SignalObservation := ⟨11 / 10, 9 / 10, 1 / 10, 1 / 10⟩

theorem the_zero_pulse_has_a_physical_multiplet_and_no_populated_reorientation :
    zeroPulseBeam.PhysicalAt ∧ zeroPulseBeam.ControlledDetectorAt ∧
      zeroPulseBeam.baselineSignal = 1 ∧ zeroPulseBeam.drivenSignal = 1 ∧
        (∀ᵐ speed ∂zeroPulseBeam.sourceMeasure, zeroPulseBeam.PopulatedReorientationAbsentAt speed) := by
  have data := the_finite_multiplet_beam_is_physical_and_integrable 1 0 (by norm_num)
  have rows (speed : Real) (initial final : Fin 4) :
      zeroPulseBeam.transition speed initial final = if initial = final then 1 else 0 := by
    unfold Data.transition
    change fromAuxiliaryProbability 3 0 initial final = _
    rw [spin_three_half_probabilities_depend_on_the_auxiliary_probability 0 (by norm_num) (by norm_num)]
    fin_cases initial <;> fin_cases final <;> norm_num [spinThreeHalfEntry]
  have baseline : zeroPulseBeam.baselineIntensity = 1 := by
    change (beam 1 0).baselineIntensity = 1
    rw [Data.baselineIntensity, the_dirac_beam_integral_uses_its_actual_speed]
    exact (the_slow_beam_densities_include_every_final_sublevel 0).1
  have driven : zeroPulseBeam.drivenIntensity = 1 := by
    change (∫ speed, zeroPulseBeam.drivenDensity speed ∂Measure.dirac (1 : Real)) = 1
    rw [integral_dirac]
    have density : zeroPulseBeam.drivenDensity 1 = zeroPulseBeam.baselineDensity 1 := by
      simp [Data.drivenDensity, Data.baselineDensity, rows]
    rw [density]
    exact (the_slow_beam_densities_include_every_final_sublevel 0).1
  refine ⟨?_, by norm_num [Data.ControlledDetectorAt, zeroPulseBeam, beam], ?_, ?_, ?_⟩
  · refine ⟨data.1.1, data.1.2.1, data.1.2.2.1, data.1.2.2.2.1,
      data.1.2.2.2.2.1, data.1.2.2.2.2.2.1, ?_⟩
    simp only [zeroPulseBeam, beam, ae_dirac_eq]
    refine ⟨by norm_num, ?_, ?_, ?_, by norm_num, by norm_num⟩
    · intro initial
      change 0 ≤ if initial = 0 then (1 : Real) else 0
      split_ifs <;> norm_num
    · simp
    · intro initial
      norm_num
  · rw [Data.baselineSignal, baseline]
    norm_num [zeroPulseBeam, beam]
  · rw [Data.drivenSignal, driven]
    norm_num [zeroPulseBeam, beam]
  · apply Filter.Eventually.of_forall
    intro speed initial final different
    rw [rows, if_neg different]
    ring

theorem an_unresolved_multiplet_observed_drop_need_not_be_reorientation :
    (zeroPulseBeam.PhysicalAt ∧ zeroPulseBeam.ControlledDetectorAt ∧
      zeroPulseBeam.ObservationAccurateAt unresolvedMultipletObservedReading ∧
      unresolvedMultipletObservedReading.drivenReading < unresolvedMultipletObservedReading.baselineReading) ∧
      ¬(¬(∀ᵐ speed ∂zeroPulseBeam.sourceMeasure, zeroPulseBeam.PopulatedReorientationAbsentAt speed)) := by
  have data := the_zero_pulse_has_a_physical_multiplet_and_no_populated_reorientation
  refine ⟨⟨data.1, data.2.1, ?_, by norm_num [unresolvedMultipletObservedReading]⟩, ?_⟩
  · unfold Data.ObservationAccurateAt
    rw [data.2.2.1, data.2.2.2.1]
    norm_num [unresolvedMultipletObservedReading]
  · exact fun notAbsent => notAbsent data.2.2.2.2

end Countermodels

end

end MultipletBeam

namespace MolecularRegime

open MagneticSublevels

universe uSpectator

noncomputable section
set_option backward.isDefEq.respectTransparency false

/- Source p. 529: the high-field inference concerns the moment inferred from
frequency/field. These are adjacent nuclear gaps, not the probability of an
arbitrary initial/final transition in the full Majorana rotation. -/
structure EnergySpectrum (N : Nat) (Spectator : Type uSpectator) where
  planckConstant : Real
  signedGyromagneticRatio : Real
  spectatorEnergy : Real -> Spectator -> Real
  interactionEnergy : Real -> Sublevel N -> Spectator -> Real

namespace EnergySpectrum

variable {N : Nat} {Spectator : Type uSpectator}

def PhysicalAt (data : EnergySpectrum N Spectator) (field : Real) : Prop :=
  0 < N ∧ 0 < data.planckConstant ∧ data.signedGyromagneticRatio ≠ 0 ∧ 0 < field

def energy (data : EnergySpectrum N Spectator) (field : Real)
    (level : Sublevel N) (spectator : Spectator) : Real :=
  -data.planckConstant * data.signedGyromagneticRatio * field * magneticQuantumNumber N level +
    data.spectatorEnergy field spectator + data.interactionEnergy field level spectator

def interactionGap (data : EnergySpectrum N Spectator) (field : Real)
    (branch : Fin N) (spectator : Spectator) : Real :=
  data.interactionEnergy field branch.succ spectator -
    data.interactionEnergy field branch.castSucc spectator

/-- Oriented gap in cycles per unit time, using h rather than hbar. -/
def gapFrequency (data : EnergySpectrum N Spectator) (field : Real)
    (branch : Fin N) (spectator : Spectator) : Real :=
  (data.energy field branch.succ spectator - data.energy field branch.castSucc spectator) /
    data.planckConstant

def positiveFrequency (data : EnergySpectrum N Spectator) (field : Real)
    (branch : Fin N) (spectator : Spectator) : Real :=
  |data.gapFrequency field branch spectator|

def actualMomentMagnitude (data : EnergySpectrum N Spectator) : Real :=
  ((N : Real) / 2) * data.planckConstant * |data.signedGyromagneticRatio|

def inferredMomentMagnitude (data : EnergySpectrum N Spectator) (field : Real)
    (branch : Fin N) (spectator : Spectator) : Real :=
  ((N : Real) / 2) * data.planckConstant * data.positiveFrequency field branch spectator / field

def UniformInteractionGapBoundAt (data : EnergySpectrum N Spectator) (field budget : Real) : Prop :=
  0 <= budget ∧ ∀ branch spectator,
    |data.interactionGap field branch spectator| <= data.planckConstant * budget

def MomentErrorBoundAt (data : EnergySpectrum N Spectator) (field budget : Real) : Prop :=
  ∀ branch spectator,
    |data.inferredMomentMagnitude field branch spectator - data.actualMomentMagnitude| <=
      ((N : Real) / 2) * data.planckConstant * budget / field

theorem adjacent_magnetic_sublevels_have_unit_spacing (branch : Fin N) :
    magneticQuantumNumber N branch.castSucc - magneticQuantumNumber N branch.succ = 1 := by
  simp [magneticQuantumNumber, Nat.cast_add]

theorem the_actual_adjacent_gap_retains_the_interaction_correction
    (data : EnergySpectrum N Spectator) (field : Real) (branch : Fin N) (spectator : Spectator)
    (planck : data.planckConstant ≠ 0) :
    data.gapFrequency field branch spectator = data.signedGyromagneticRatio * field +
      data.interactionGap field branch spectator / data.planckConstant := by
  dsimp [gapFrequency, energy, interactionGap, magneticQuantumNumber]
  push_cast
  field_simp
  ring

theorem the_interaction_gap_controls_the_oriented_ratio_error
    (data : EnergySpectrum N Spectator) (field budget : Real)
    (physical : data.PhysicalAt field) (controlled : data.UniformInteractionGapBoundAt field budget)
    (branch : Fin N) (spectator : Spectator) :
    |data.gapFrequency field branch spectator / field - data.signedGyromagneticRatio| <= budget / field := by
  have planck := physical.2.1
  have positiveField := physical.2.2.2
  have error : data.gapFrequency field branch spectator / field - data.signedGyromagneticRatio =
      (data.interactionGap field branch spectator / data.planckConstant) / field := by
    rw [data.the_actual_adjacent_gap_retains_the_interaction_correction field branch spectator (ne_of_gt planck)]
    field_simp
    ring
  have residual : |data.interactionGap field branch spectator / data.planckConstant| <= budget := by
    rw [abs_div, abs_of_pos planck]
    apply (div_le_iff₀ planck).2
    simpa [mul_comm] using controlled.2 branch spectator
  rw [error, abs_div, abs_of_pos positiveField]
  exact div_le_div_of_nonneg_right residual (le_of_lt positiveField)

theorem the_positive_frequency_controls_the_magnitude_ratio_error
    (data : EnergySpectrum N Spectator) (field budget : Real)
    (physical : data.PhysicalAt field) (controlled : data.UniformInteractionGapBoundAt field budget)
    (branch : Fin N) (spectator : Spectator) :
    |data.positiveFrequency field branch spectator / field - abs data.signedGyromagneticRatio| <= budget / field := by
  have original := data.the_interaction_gap_controls_the_oriented_ratio_error field budget physical controlled branch spectator
  have magnitude := (abs_abs_sub_abs_le_abs_sub
    (data.gapFrequency field branch spectator / field) data.signedGyromagneticRatio).trans original
  simpa [positiveFrequency, abs_div, abs_of_pos physical.2.2.2] using magnitude

theorem the_known_nuclear_spin_converts_the_ratio_bound_to_a_moment_bound
    (data : EnergySpectrum N Spectator) (field budget : Real)
    (physical : data.PhysicalAt field) (controlled : data.UniformInteractionGapBoundAt field budget) :
    data.MomentErrorBoundAt field budget := by
  intro branch spectator
  have coefficient : 0 <= ((N : Real) / 2) * data.planckConstant :=
    mul_nonneg (by positivity) (le_of_lt physical.2.1)
  have difference : data.inferredMomentMagnitude field branch spectator - data.actualMomentMagnitude =
      (((N : Real) / 2) * data.planckConstant) *
        (data.positiveFrequency field branch spectator / field - abs data.signedGyromagneticRatio) := by
    dsimp [inferredMomentMagnitude, actualMomentMagnitude]
    ring
  rw [difference, abs_mul, abs_of_nonneg coefficient]
  have bound := mul_le_mul_of_nonneg_left
    (data.the_positive_frequency_controls_the_magnitude_ratio_error field budget physical controlled branch spectator) coefficient
  simpa [mul_div_assoc] using bound

theorem the_physical_moment_magnitude_is_strictly_positive
    (data : EnergySpectrum N Spectator) (field : Real) (physical : data.PhysicalAt field) :
    0 < data.actualMomentMagnitude := by
  dsimp [actualMomentMagnitude]
  exact mul_pos (mul_pos (div_pos (by exact_mod_cast physical.1) (by norm_num)) physical.2.1)
    (abs_pos.mpr physical.2.2.1)

theorem the_relative_moment_error_is_controlled_by_the_internal_to_zeeman_ratio
    (data : EnergySpectrum N Spectator) (field budget : Real)
    (physical : data.PhysicalAt field) (controlled : data.UniformInteractionGapBoundAt field budget)
    (branch : Fin N) (spectator : Spectator) :
    |data.inferredMomentMagnitude field branch spectator - data.actualMomentMagnitude| /
      data.actualMomentMagnitude <= budget / (abs data.signedGyromagneticRatio * field) := by
  have magnitude := data.the_physical_moment_magnitude_is_strictly_positive field physical
  have bound := div_le_div_of_nonneg_right
    (data.the_known_nuclear_spin_converts_the_ratio_bound_to_a_moment_bound field budget physical controlled branch spectator)
    (le_of_lt magnitude)
  have scale : ((((N : Real) / 2) * data.planckConstant * budget / field) / data.actualMomentMagnitude) =
      budget / (abs data.signedGyromagneticRatio * field) := by
    have spin : (N : Real) ≠ 0 := ne_of_gt (by exact_mod_cast physical.1)
    have h := ne_of_gt physical.2.1
    have gyro := abs_ne_zero.mpr physical.2.2.1
    have fieldNonzero := ne_of_gt physical.2.2.2
    dsimp [actualMomentMagnitude]
    field_simp
  exact scale ▸ bound

theorem a_valid_high_field_threshold_supplies_the_requested_relative_moment_precision
    (data : EnergySpectrum N Spectator) (field budget epsilon : Real)
    (physical : data.PhysicalAt field) (controlled : data.UniformInteractionGapBoundAt field budget)
    (positiveError : 0 < epsilon)
    (dominates : budget / (abs data.signedGyromagneticRatio * epsilon) < field) :
    ∀ branch spectator,
      |data.inferredMomentMagnitude field branch spectator - data.actualMomentMagnitude| /
        data.actualMomentMagnitude < epsilon := by
  intro branch spectator
  apply lt_of_le_of_lt
    (data.the_relative_moment_error_is_controlled_by_the_internal_to_zeeman_ratio field budget physical controlled branch spectator)
  have gyro := abs_pos.mpr physical.2.2.1
  apply (div_lt_iff₀ (mul_pos gyro physical.2.2.2)).2
  have threshold := (div_lt_iff₀ (mul_pos gyro positiveError)).1 dominates
  nlinarith

end EnergySpectrum

/- First-order suppression refers to the moment operator restricted to a
nonempty electronic sector. It does not erase couplings to other sectors. -/
structure ElectronicSector where
  dimension : Nat
  projector : Matrix (Fin dimension) (Fin dimension) Complex
  momentOperator : Matrix (Fin dimension) (Fin dimension) Complex

def ElectronicSector.FirstOrderNeutralAt (data : ElectronicSector) : Prop :=
  data.projector.IsHermitian ∧ data.projector * data.projector = data.projector ∧
    data.projector ≠ 0 ∧ data.momentOperator.IsHermitian ∧
      data.projector * data.momentOperator * data.projector = 0

def mixedElectronicSector : ElectronicSector where
  dimension := 2
  projector := !![1, 0; 0, 0]
  momentOperator := !![0, 1; 1, 0]

theorem a_nonempty_first_order_neutral_sector_retains_couplings_to_other_states :
    mixedElectronicSector.FirstOrderNeutralAt ∧
      ¬mixedElectronicSector.momentOperator * mixedElectronicSector.projector = 0 := by
  let projector : Matrix (Fin 2) (Fin 2) Complex := !![1, 0; 0, 0]
  let moment : Matrix (Fin 2) (Fin 2) Complex := !![0, 1; 1, 0]
  change (projector.IsHermitian ∧ projector * projector = projector ∧ projector ≠ 0 ∧
    moment.IsHermitian ∧ projector * moment * projector = 0) ∧ ¬moment * projector = 0
  have projectionHermitian : projector.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projector, Matrix.conjTranspose]
  have momentHermitian : moment.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [moment, Matrix.conjTranspose]
  have nonzero : projector ≠ 0 := by
    intro zero
    have entry := congrArg (fun matrix => matrix 0 0) zero
    norm_num [projector] at entry
  refine ⟨⟨projectionHermitian, ?_, nonzero, momentHermitian, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [projector, moment, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [projector, moment, Matrix.mul_apply, Fin.sum_univ_two]
  · intro zero
    have entry := congrArg (fun matrix => matrix 1 0) zero
    norm_num [projector, moment, Matrix.mul_apply, Fin.sum_univ_two] at entry

structure HighFieldCase (N : Nat) (Spectator : Type uSpectator) where
  spectrum : EnergySpectrum N Spectator
  populatedSpectator : Spectator
  electronicSector : ElectronicSector
  field : Real
  frequencyBudget : Real
  relativeTolerance : Real
  validField : Real -> Prop

namespace HighFieldCase

variable {N : Nat} {Spectator : Type uSpectator}

def SetupAt (data : HighFieldCase N Spectator) : Prop :=
  data.spectrum.PhysicalAt data.field ∧ data.validField data.field ∧
    data.electronicSector.FirstOrderNeutralAt ∧ 0 < data.relativeTolerance ∧
      data.frequencyBudget / (abs data.spectrum.signedGyromagneticRatio * data.relativeTolerance) < data.field

def InteractionCalculationAt (data : HighFieldCase N Spectator) : Prop :=
  data.spectrum.UniformInteractionGapBoundAt data.field data.frequencyBudget

def RelativeMomentPrecisionAt (data : HighFieldCase N Spectator) : Prop :=
  ∀ branch spectator,
    |data.spectrum.inferredMomentMagnitude data.field branch spectator - data.spectrum.actualMomentMagnitude| /
      data.spectrum.actualMomentMagnitude < data.relativeTolerance

def EstablishedAt (data : HighFieldCase N Spectator) : Prop :=
  data.SetupAt ∧ data.InteractionCalculationAt ∧ data.RelativeMomentPrecisionAt

theorem electronic_suppression_and_controlled_gap_calculations_establish_moment_precision
    (data : HighFieldCase N Spectator) (setup : data.SetupAt) (calculation : data.InteractionCalculationAt) :
    data.EstablishedAt := by
  refine ⟨setup, calculation, ?_⟩
  exact data.spectrum.a_valid_high_field_threshold_supplies_the_requested_relative_moment_precision
    data.field data.frequencyBudget data.relativeTolerance setup.1 calculation setup.2.2.2.1 setup.2.2.2.2

theorem the_established_precision_retains_a_populated_spectator_and_valid_regime
    (data : HighFieldCase N Spectator) (established : data.EstablishedAt) :
    data.validField data.field ∧ ∀ branch,
      |data.spectrum.inferredMomentMagnitude data.field branch data.populatedSpectator - data.spectrum.actualMomentMagnitude| /
        data.spectrum.actualMomentMagnitude < data.relativeTolerance :=
  ⟨established.1.2.1, fun branch => established.2.2 branch data.populatedSpectator⟩

def UnboundedValidFieldsAt (data : HighFieldCase N Spectator) : Prop :=
  ∀ threshold : Real, ∃ field, data.validField field ∧ threshold < field

def UniformFieldFamilyCalculationAt (data : HighFieldCase N Spectator) : Prop :=
  ∀ field, data.validField field ->
    data.spectrum.UniformInteractionGapBoundAt field data.frequencyBudget

/-- The source's arbitrary-precision extrapolation requires both a uniform
interaction bound and access to large enough fields within the valid regime. -/
theorem a_uniform_interaction_bound_and_unbounded_valid_fields_allow_any_relative_precision
    (data : HighFieldCase N Spectator) (setup : data.SetupAt)
    (available : data.UnboundedValidFieldsAt) (calculation : data.UniformFieldFamilyCalculationAt)
    (epsilon : Real) (positive : 0 < epsilon) :
    ∃ field, ({ data with field := field, relativeTolerance := epsilon } : HighFieldCase N Spectator).EstablishedAt := by
  obtain ⟨field, valid, large⟩ := available
    (max 0 (data.frequencyBudget / (abs data.spectrum.signedGyromagneticRatio * epsilon)))
  have positiveField := lt_of_le_of_lt (le_max_left 0 _) large
  have dominates := lt_of_le_of_lt (le_max_right 0 _) large
  refine ⟨field, ?_⟩
  apply electronic_suppression_and_controlled_gap_calculations_establish_moment_precision
  · exact ⟨⟨setup.1.1, setup.1.2.1, setup.1.2.2.1, positiveField⟩,
      valid, setup.2.2.1, positive, dominates⟩
  · exact calculation field valid

end HighFieldCase

/- In this rotating-frame diagnostic every frequency is angular. A small
detuning/carrier ratio does not imply a small detuning/Rabi-rate ratio. -/
namespace PulseDiagnostic

def idealPulse : CoherentTwoState.Operator :=
  CoherentTwoState.pulseMatrix 1 0 (3 * Real.pi / 2)

def shiftedPulse : CoherentTwoState.Operator :=
  CoherentTwoState.pulseMatrix (3 / 5) (4 / 5) (5 * Real.pi / 2)

def driveAngularRate : Real := 3
def duration : Real := Real.pi

/-- Units with hbar = 1, so h = 2*pi. The internal energy has an actual
adjacent gap of four, rather than a named shift unrelated to the spectrum. -/
def shiftedSpectrum : EnergySpectrum 1 Unit where
  planckConstant := 2 * Real.pi
  signedGyromagneticRatio := 1 / (2 * Real.pi)
  spectatorEnergy := fun _ _ => 0
  interactionEnergy := fun _ level _ => -4 * magneticQuantumNumber 1 level

def unperturbedSpectrum : EnergySpectrum 1 Unit :=
  { shiftedSpectrum with interactionEnergy := fun _ _ _ => 0 }

def angularDetuning (spectrum : EnergySpectrum 1 Unit) (field : Real) : Real :=
  2 * Real.pi * spectrum.gapFrequency field 0 () - field

def effectiveAngularRate (spectrum : EnergySpectrum 1 Unit) (field : Real) : Real :=
  Real.sqrt (driveAngularRate ^ 2 + angularDetuning spectrum field ^ 2)

def pulseFromSpectrum (spectrum : EnergySpectrum 1 Unit) (field : Real) : CoherentTwoState.Operator :=
  CoherentTwoState.pulseMatrix
    (driveAngularRate / effectiveAngularRate spectrum field)
    (angularDetuning spectrum field / effectiveAngularRate spectrum field)
    (effectiveAngularRate spectrum field * duration / 2)

theorem both_nuclear_spectra_are_physical (field : Real) (positive : 0 < field) :
    shiftedSpectrum.PhysicalAt field ∧ unperturbedSpectrum.PhysicalAt field := by
  have piNonzero := Real.pi_ne_zero
  constructor <;>
    norm_num [EnergySpectrum.PhysicalAt, shiftedSpectrum, unperturbedSpectrum,
      Real.pi_pos, piNonzero, positive]

theorem the_actual_internal_energy_gap_has_a_field_independent_bound (field : Real) :
    shiftedSpectrum.UniformInteractionGapBoundAt field (4 / (2 * Real.pi)) := by
  have piNonzero := Real.pi_ne_zero
  refine ⟨by positivity, ?_⟩
  intro branch spectator
  fin_cases branch
  norm_num [EnergySpectrum.interactionGap, shiftedSpectrum, magneticQuantumNumber, Real.pi_ne_zero]
  field_simp
  norm_num

theorem the_actual_spectra_determine_the_two_rotating_frame_detunings (field : Real) :
    angularDetuning shiftedSpectrum field = 4 ∧ angularDetuning unperturbedSpectrum field = 0 := by
  have piNonzero := Real.pi_ne_zero
  constructor <;>
    dsimp [angularDetuning, EnergySpectrum.gapFrequency, EnergySpectrum.energy,
      shiftedSpectrum, unperturbedSpectrum, magneticQuantumNumber] <;>
    norm_num <;> field_simp <;> ring

theorem the_two_spectra_produce_the_actual_pulses (field : Real) :
    pulseFromSpectrum shiftedSpectrum field = shiftedPulse ∧
      pulseFromSpectrum unperturbedSpectrum field = idealPulse := by
  have values := the_actual_spectra_determine_the_two_rotating_frame_detunings field
  have root25 : Real.sqrt 25 = 5 := by
    rw [show (25 : Real) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have root9 : Real.sqrt 9 = 3 := by
    rw [show (9 : Real) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [pulseFromSpectrum, effectiveAngularRate, values.1, values.2, driveAngularRate,
    duration, shiftedPulse, idealPulse, root25, root9]

theorem the_measured_positive_frequency_has_the_actual_relative_moment_error
    (field : Real) (positive : 0 < field) :
    shiftedSpectrum.actualMomentMagnitude = 1 / 2 ∧
      |shiftedSpectrum.inferredMomentMagnitude field 0 () - shiftedSpectrum.actualMomentMagnitude| /
        shiftedSpectrum.actualMomentMagnitude = 4 / field := by
  have piPositive := Real.pi_pos
  have piNonzero := Real.pi_ne_zero
  have physical := (both_nuclear_spectra_are_physical field positive).1
  have gyroPositive : 0 < (1 : Real) / (2 * Real.pi) := by positivity
  have moment : shiftedSpectrum.actualMomentMagnitude = 1 / 2 := by
    simp only [EnergySpectrum.actualMomentMagnitude, shiftedSpectrum, Nat.cast_one, abs_of_pos gyroPositive]
    field_simp
  have frequency : shiftedSpectrum.gapFrequency field 0 () = (field + 4) / (2 * Real.pi) := by
    dsimp [EnergySpectrum.gapFrequency, EnergySpectrum.energy, shiftedSpectrum, magneticQuantumNumber]
    norm_num
    field_simp
    ring
  have frequencyPositive : 0 < (field + 4) / (2 * Real.pi) := by positivity
  have difference : shiftedSpectrum.inferredMomentMagnitude field 0 () - shiftedSpectrum.actualMomentMagnitude =
      2 / field := by
    rw [moment]
    simp only [EnergySpectrum.inferredMomentMagnitude, EnergySpectrum.positiveFrequency,
      frequency, abs_of_pos frequencyPositive]
    dsimp [shiftedSpectrum]
    norm_num
    field_simp
    ring
  refine ⟨moment, ?_⟩
  rw [difference, moment, abs_of_pos (div_pos (by norm_num) positive)]
  ring

theorem both_effective_pulses_are_actual_schrodinger_solutions :
    CoherentTwoState.SolvesSchrodingerAt (CoherentTwoState.rotatingGenerator 1 0 3)
      (fun time => (CoherentTwoState.pulseMatrix 1 0 (3 * time / 2)).mulVec CoherentTwoState.lowerState) ∧
      CoherentTwoState.SolvesSchrodingerAt (CoherentTwoState.rotatingGenerator (3 / 5) (4 / 5) 5)
        (fun time => (CoherentTwoState.pulseMatrix (3 / 5) (4 / 5) (5 * time / 2)).mulVec CoherentTwoState.lowerState) := by
  exact ⟨CoherentTwoState.pulse_solves_schrodinger 1 0 3 (by norm_num) _,
    CoherentTwoState.pulse_solves_schrodinger (3 / 5) (4 / 5) 5 (by norm_num) _⟩

theorem the_same_drive_and_duration_give_distinct_actual_transition_probabilities :
    CoherentTwoState.NonvacuousCoherentTransitionAt idealPulse CoherentTwoState.lowerState
      (idealPulse.mulVec CoherentTwoState.lowerState) 1 ∧
      CoherentTwoState.NonvacuousCoherentTransitionAt shiftedPulse CoherentTwoState.lowerState
        (shiftedPulse.mulVec CoherentTwoState.lowerState) (9 / 25) := by
  have firstSine : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi]
    simp
  have secondSine : Real.sin (5 * Real.pi / 2) = 1 := by
    rw [show 5 * Real.pi / 2 = (Real.pi / 2 + Real.pi) + Real.pi by ring,
      Real.sin_add_pi, Real.sin_add_pi]
    simp
  constructor
  · refine ⟨CoherentTwoState.pulse_is_unitary 1 0 _ (by norm_num),
      CoherentTwoState.lower_state_is_normalized, rfl, ?_⟩
    rw [idealPulse, CoherentTwoState.single_pulse_transition_probability, firstSine]
    norm_num
  · refine ⟨CoherentTwoState.pulse_is_unitary (3 / 5) (4 / 5) _ (by norm_num),
      CoherentTwoState.lower_state_is_normalized, rfl, ?_⟩
    rw [shiftedPulse, CoherentTwoState.single_pulse_transition_probability, secondSine]
    norm_num

theorem arbitrarily_small_relative_carrier_shift_does_not_control_transition_probability
    (epsilon : Real) (positive : 0 < epsilon) :
    ∃ carrier : Real, shiftedSpectrum.PhysicalAt carrier ∧
      shiftedSpectrum.UniformInteractionGapBoundAt carrier (4 / (2 * Real.pi)) ∧
      |shiftedSpectrum.inferredMomentMagnitude carrier 0 () - shiftedSpectrum.actualMomentMagnitude| /
        shiftedSpectrum.actualMomentMagnitude < epsilon ∧
      CoherentTwoState.NonvacuousCoherentTransitionAt (pulseFromSpectrum unperturbedSpectrum carrier) CoherentTwoState.lowerState
        ((pulseFromSpectrum unperturbedSpectrum carrier).mulVec CoherentTwoState.lowerState) 1 ∧
      CoherentTwoState.NonvacuousCoherentTransitionAt (pulseFromSpectrum shiftedSpectrum carrier) CoherentTwoState.lowerState
        ((pulseFromSpectrum shiftedSpectrum carrier).mulVec CoherentTwoState.lowerState) (9 / 25) ∧
      ¬|CoherentTwoState.transitionProbability ((pulseFromSpectrum unperturbedSpectrum carrier).mulVec CoherentTwoState.lowerState) -
          CoherentTwoState.transitionProbability ((pulseFromSpectrum shiftedSpectrum carrier).mulVec CoherentTwoState.lowerState)| < 1 / 2 := by
  let carrier := 4 / epsilon + 1
  have positiveCarrier : 0 < carrier := by dsimp [carrier]; positivity
  have pulses := the_same_drive_and_duration_give_distinct_actual_transition_probabilities
  refine ⟨carrier, (both_nuclear_spectra_are_physical carrier positiveCarrier).1,
    the_actual_internal_energy_gap_has_a_field_independent_bound carrier, ?_, ?_⟩
  · rw [(the_measured_positive_frequency_has_the_actual_relative_moment_error carrier positiveCarrier).2]
    apply (div_lt_iff₀ positiveCarrier).2
    dsimp [carrier]
    have product : epsilon * (4 / epsilon + 1) = 4 + epsilon := by field_simp
    rw [product]
    linarith
  · rw [(the_two_spectra_produce_the_actual_pulses carrier).1,
      (the_two_spectra_produce_the_actual_pulses carrier).2]
    refine ⟨pulses.1, pulses.2, ?_⟩
    rw [← pulses.1.2.2.2, ← pulses.2.2.2.2]
    norm_num

end PulseDiagnostic

namespace RegimeCountermodels

def boundedCase : HighFieldCase 1 Unit where
  spectrum := PulseDiagnostic.shiftedSpectrum
  populatedSpectator := ()
  electronicSector := mixedElectronicSector
  field := 1000
  frequencyBudget := 4 / (2 * Real.pi)
  relativeTolerance := 1 / 200
  validField := fun field => 0 < field ∧ field <= 1000

theorem the_bounded_field_regime_has_a_genuine_controlled_precision_result :
    boundedCase.EstablishedAt ∧ boundedCase.UniformFieldFamilyCalculationAt := by
  have gyroPositive : 0 < (1 : Real) / (2 * Real.pi) := by positivity
  have piNonzero := Real.pi_ne_zero
  have threshold : (4 / (2 * Real.pi)) / ((1 / (2 * Real.pi)) * (1 / 200)) = (800 : Real) := by
    field_simp
    norm_num
  constructor
  · apply boundedCase.electronic_suppression_and_controlled_gap_calculations_establish_moment_precision
    · refine ⟨(PulseDiagnostic.both_nuclear_spectra_are_physical 1000 (by norm_num)).1,
        by norm_num [boundedCase],
        a_nonempty_first_order_neutral_sector_retains_couplings_to_other_states.1,
        by norm_num [boundedCase], ?_⟩
      change (4 / (2 * Real.pi)) / (abs (1 / (2 * Real.pi)) * (1 / 200)) < 1000
      rw [abs_of_pos gyroPositive, threshold]
      norm_num
    · exact PulseDiagnostic.the_actual_internal_energy_gap_has_a_field_independent_bound 1000
  · intro field _valid
    exact PulseDiagnostic.the_actual_internal_energy_gap_has_a_field_independent_bound field

theorem selected_high_field_precision_does_not_supply_arbitrary_precision_in_the_valid_regime :
    (boundedCase.EstablishedAt ∧ boundedCase.UniformFieldFamilyCalculationAt) ∧
      ¬(∀ epsilon : Real, 0 < epsilon -> ∃ field,
        ({ boundedCase with field := field, relativeTolerance := epsilon } : HighFieldCase 1 Unit).EstablishedAt) := by
  refine ⟨the_bounded_field_regime_has_a_genuine_controlled_precision_result, ?_⟩
  intro arbitrary
  obtain ⟨field, established⟩ := arbitrary (1 / 251) (by norm_num)
  have physical : PulseDiagnostic.shiftedSpectrum.PhysicalAt field := established.1.1
  have valid : 0 < field ∧ field <= 1000 := established.1.2.1
  have precise := established.2.2 0 ()
  change |PulseDiagnostic.shiftedSpectrum.inferredMomentMagnitude field 0 () -
      PulseDiagnostic.shiftedSpectrum.actualMomentMagnitude| /
      PulseDiagnostic.shiftedSpectrum.actualMomentMagnitude < 1 / 251 at precise
  rw [(PulseDiagnostic.the_measured_positive_frequency_has_the_actual_relative_moment_error field physical.2.2.2).2] at precise
  have threshold := (div_lt_iff₀ valid.1).1 precise
  nlinarith [valid.2]

end RegimeCountermodels


end
end MolecularRegime

/-! The total-molecular-force and joint-state readout reconstruction of
pp. 528-530. Adiabatic force identification, the secular approximation,
spectator control, and preparation calculations are separate inputs. -/
namespace MolecularForce

open MeasureTheory MagneticSublevels MolecularRegime BeamRefocusing
open scoped BigOperators

noncomputable section

universe u v

/-- An actual expectation over discrete spectral branches. The type of
spectators need not be finite; each PMF has countable support. -/
def average {State : Type u} (population : PMF State) (observable : State -> Real) : Real :=
  letI : MeasurableSpace State := ⊤
  ∫ state, observable state ∂population.toMeasure

theorem average_const {State : Type u} (population : PMF State) (value : Real) :
    average population (fun _ => value) = value := by
  letI : MeasurableSpace State := ⊤
  simp [average]

theorem average_mul_const {State : Type u} (population : PMF State)
    (observable : State -> Real) (value : Real) :
    average population (fun state => observable state * value) =
      average population observable * value := by
  letI : MeasurableSpace State := ⊤
  exact integral_mul_const value observable

set_option backward.isDefEq.respectTransparency false in
theorem average_congr_on_support {State : Type u} (population : PMF State)
    (first second : State -> Real)
    (same : ∀ state ∈ population.support, first state = second state) :
    average population first = average population second := by
  letI : MeasurableSpace State := ⊤
  apply integral_congr_ae
  rw [Filter.EventuallyEq, ae_iff]
  apply (population.toMeasure_apply_eq_zero_iff (by trivial)).2
  exact Set.disjoint_left.mpr (fun state supported different => different (same state supported))

theorem average_map {State : Type u} {Image : Type v} (population : PMF State)
    (readout : State -> Image) (observable : Image -> Real) :
    average (population.map readout) observable =
      average population (fun state => observable (readout state)) := by
  letI : MeasurableSpace State := ⊤
  letI : MeasurableSpace Image := ⊤
  have measurableReadout : Measurable readout := fun _ _ => trivial
  have measurableObservable : Measurable observable := fun _ _ => trivial
  change (∫ state, observable state ∂(population.map readout).toMeasure) = _
  rw [← PMF.toMeasure_map readout population measurableReadout]
  exact integral_map_of_stronglyMeasurable measurableReadout measurableObservable.stronglyMeasurable

theorem average_finite {State : Type u} [Fintype State]
    (population : PMF State) (observable : State -> Real) :
    average population observable = ∑ state, (population state).toReal * observable state := by
  letI : MeasurableSpace State := ⊤
  simpa only [average, smul_eq_mul] using population.integral_eq_sum observable

theorem average_pure {State : Type u} (state : State) (observable : State -> Real) :
    average (PMF.pure state) observable = observable state := by
  letI : MeasurableSpace State := ⊤
  simp [average, PMF.toMeasure_pure, integral_dirac]

def AverageDefinedAt {State : Type u} (population : PMF State) (observable : State -> Real) : Prop :=
  letI : MeasurableSpace State := ⊤
  Integrable observable population.toMeasure

theorem bounded_branch_observables_have_genuine_probability_averages
    {State : Type u} (population : PMF State) (observable : State -> Real)
    (bounds : ∀ state, 0 ≤ observable state ∧ observable state ≤ 1) :
    AverageDefinedAt population observable ∧ 0 ≤ average population observable ∧
      average population observable ≤ 1 := by
  letI : MeasurableSpace State := ⊤
  have measurable : Measurable observable := fun _ _ => trivial
  have defined : Integrable observable population.toMeasure := by
    apply Integrable.of_bound measurable.aestronglyMeasurable 1
    exact ae_of_all _ (fun state => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (bounds state).1] using (bounds state).2)
  refine ⟨defined, integral_nonneg (fun state => (bounds state).1), ?_⟩
  have bound := integral_mono defined (integrable_const (1 : Real)) (fun state => (bounds state).2)
  simpa [average] using bound

def EnergySlopeAt {N : Nat} {Spectator : Type u}
    (spectrum : EnergySpectrum N Spectator) (field : Real)
    (level : Sublevel N) (spectator : Spectator) (projection : Real) : Prop :=
  HasDerivAt (fun applied => spectrum.energy applied level spectator) (-projection) field

theorem differentiating_the_actual_spectrum_retains_both_corrections
    {N : Nat} {Spectator : Type u} (spectrum : EnergySpectrum N Spectator)
    (field : Real) (level : Sublevel N) (spectator : Spectator)
    (spectatorSlope interactionSlope : Real)
    (spectatorDerivative : HasDerivAt (fun applied => spectrum.spectatorEnergy applied spectator)
      spectatorSlope field)
    (interactionDerivative : HasDerivAt (fun applied => spectrum.interactionEnergy applied level spectator)
      interactionSlope field) :
    EnergySlopeAt spectrum field level spectator
      (spectrum.planckConstant * spectrum.signedGyromagneticRatio * magneticQuantumNumber N level -
        spectatorSlope - interactionSlope) := by
  unfold EnergySlopeAt
  convert (((((hasDerivAt_id field).const_mul
      (-spectrum.planckConstant * spectrum.signedGyromagneticRatio)).mul_const
        (magneticQuantumNumber N level)).add spectatorDerivative).add interactionDerivative) using 1
  dsimp [EnergySpectrum.energy]
  ring

/-- The physical force law is a separate input; an energy derivative by
itself is not an identification of the force acting on the beam. -/
def AdiabaticForceAt {N : Nat} {Spectator : Type u}
    (spectrum : EnergySpectrum N Spectator) (fieldProfile : Real -> Real)
    (position : Real) (level : Sublevel N) (spectator : Spectator) (force : Real) : Prop :=
  HasDerivAt (fun coordinate => spectrum.energy (fieldProfile coordinate) level spectator)
    (-force) position

theorem the_adiabatic_force_law_and_energy_slope_determine_the_transverse_force
    {N : Nat} {Spectator : Type u} (spectrum : EnergySpectrum N Spectator)
    (fieldProfile : Real -> Real) (position gradient : Real)
    (level : Sublevel N) (spectator : Spectator) (projection force : Real)
    (slope : EnergySlopeAt spectrum (fieldProfile position) level spectator projection)
    (fieldDerivative : HasDerivAt fieldProfile gradient position)
    (forceLaw : AdiabaticForceAt spectrum fieldProfile position level spectator force) :
    force = projection * gradient := by
  have derivative := slope.comp position fieldDerivative
  have unique := forceLaw.unique derivative
  nlinarith

/-- The source and outgoing joint-state distributions are kept separate
from slit transmission and detector acceptance. No finite spectator cutoff
or spectator-independent preparation is imposed. -/
structure Data {N : Nat} {Spectator : Type u}
    (beam : MultipletBeam.Data N) (spectrum : EnergySpectrum N Spectator) where
  firstField : Real
  secondField : Real
  firstSpectatorSlope : Spectator -> Real
  secondSpectatorSlope : Spectator -> Real
  firstInteractionSlope : Sublevel N -> Spectator -> Real
  secondInteractionSlope : Sublevel N -> Spectator -> Real
  firstForce : Sublevel N -> Spectator -> Real
  secondForce : Sublevel N -> Spectator -> Real
  spectatorPopulation : Real -> Sublevel N -> PMF Spectator
  transmission : Real -> Sublevel N -> Spectator -> Real
  jointTransition : Real -> Sublevel N -> Spectator -> PMF (Sublevel N × Spectator)

namespace Data

variable {N : Nat} {Spectator : Type u}
variable {beam : MultipletBeam.Data N} {spectrum : EnergySpectrum N Spectator}

def firstFieldProfile (data : Data beam spectrum) (coordinate : Real) : Real :=
  data.firstField + beam.apparatus.firstGradientMagnitude * coordinate

def secondFieldProfile (data : Data beam spectrum) (coordinate : Real) : Real :=
  data.secondField - beam.apparatus.secondGradientMagnitude * coordinate

def firstProjection (data : Data beam spectrum) (level : Sublevel N) (spectator : Spectator) : Real :=
  spectrum.planckConstant * spectrum.signedGyromagneticRatio * magneticQuantumNumber N level -
    data.firstSpectatorSlope spectator - data.firstInteractionSlope level spectator

def secondProjection (data : Data beam spectrum) (level : Sublevel N) (spectator : Spectator) : Real :=
  spectrum.planckConstant * spectrum.signedGyromagneticRatio * magneticQuantumNumber N level -
    data.secondSpectatorSlope spectator - data.secondInteractionSlope level spectator

def SlopeCalculationsAt (data : Data beam spectrum) : Prop :=
  (∀ spectator, HasDerivAt (fun field => spectrum.spectatorEnergy field spectator)
    (data.firstSpectatorSlope spectator) data.firstField) ∧
  (∀ spectator, HasDerivAt (fun field => spectrum.spectatorEnergy field spectator)
    (data.secondSpectatorSlope spectator) data.secondField) ∧
  (∀ level spectator, HasDerivAt (fun field => spectrum.interactionEnergy field level spectator)
    (data.firstInteractionSlope level spectator) data.firstField) ∧
  (∀ level spectator, HasDerivAt (fun field => spectrum.interactionEnergy field level spectator)
    (data.secondInteractionSlope level spectator) data.secondField)

def AdiabaticForceLawsAt (data : Data beam spectrum) : Prop :=
  (∀ level spectator, AdiabaticForceAt spectrum data.firstFieldProfile 0 level spectator
    (data.firstForce level spectator)) ∧
  (∀ level spectator, AdiabaticForceAt spectrum data.secondFieldProfile 0 level spectator
    (data.secondForce level spectator))

def ray (data : Data beam spectrum) (speed : Real) (initial : Sublevel N)
    (spectator : Spectator) (outcome : Sublevel N × Spectator) : ParticleRay where
  mass := beam.molecularMass
  speed := speed
  projectionBefore := data.firstForce initial spectator / beam.apparatus.firstGradientMagnitude
  projectionAfter := -data.secondForce outcome.1 outcome.2 / beam.apparatus.secondGradientMagnitude

theorem the_spectral_calculations_determine_both_actual_forces
    (data : Data beam spectrum) (slopes : data.SlopeCalculationsAt)
    (laws : data.AdiabaticForceLawsAt) (level : Sublevel N) (spectator : Spectator) :
    data.firstForce level spectator = data.firstProjection level spectator *
      beam.apparatus.firstGradientMagnitude ∧
    data.secondForce level spectator = data.secondProjection level spectator *
      (-beam.apparatus.secondGradientMagnitude) := by
  constructor
  · apply the_adiabatic_force_law_and_energy_slope_determine_the_transverse_force spectrum
      data.firstFieldProfile 0 _ level spectator _ _ ?_ ?_ (laws.1 level spectator)
    · simpa [firstFieldProfile, firstProjection] using
        differentiating_the_actual_spectrum_retains_both_corrections spectrum data.firstField
          level spectator _ _ (slopes.1 spectator) (slopes.2.2.1 level spectator)
    · change HasDerivAt (fun coordinate : Real =>
        data.firstField + beam.apparatus.firstGradientMagnitude * coordinate)
          beam.apparatus.firstGradientMagnitude 0
      simpa only [mul_one, id_eq] using ((hasDerivAt_id (0 : Real)).const_mul
        beam.apparatus.firstGradientMagnitude).const_add data.firstField
  · apply the_adiabatic_force_law_and_energy_slope_determine_the_transverse_force spectrum
      data.secondFieldProfile 0 _ level spectator _ _ ?_ ?_ (laws.2 level spectator)
    · simpa [secondFieldProfile, secondProjection] using
        differentiating_the_actual_spectrum_retains_both_corrections spectrum data.secondField
          level spectator _ _ (slopes.2.1 spectator) (slopes.2.2.2 level spectator)
    · simpa [secondFieldProfile] using
        (hasDerivAt_const (0 : Real) data.secondField).sub
          ((hasDerivAt_id (0 : Real)).const_mul beam.apparatus.secondGradientMagnitude)

theorem the_force_readout_ray_uses_the_actual_spectral_projections
    (data : Data beam spectrum) (physical : beam.apparatus.PhysicalAt)
    (slopes : data.SlopeCalculationsAt) (laws : data.AdiabaticForceLawsAt)
    (speed : Real) (initial : Sublevel N) (spectator : Spectator)
    (outcome : Sublevel N × Spectator) :
    (data.ray speed initial spectator outcome).projectionBefore = data.firstProjection initial spectator ∧
      (data.ray speed initial spectator outcome).projectionAfter = data.secondProjection outcome.1 outcome.2 := by
  have first := (data.the_spectral_calculations_determine_both_actual_forces slopes laws initial spectator).1
  have second := (data.the_spectral_calculations_determine_both_actual_forces slopes laws outcome.1 outcome.2).2
  dsimp [ray]
  rw [first, second]
  constructor <;> field_simp [ne_of_gt physical.2.1, ne_of_gt physical.2.2.1]

def NuclearMomentCalibrationAt (_data : Data beam spectrum) : Prop :=
  beam.signedMoment = ((N : Real) / 2) * spectrum.planckConstant * spectrum.signedGyromagneticRatio

def FieldIndependentInteractionSlopesAt (data : Data beam spectrum) : Prop :=
  ∀ level spectator,
    data.firstInteractionSlope level spectator = 0 ∧ data.secondInteractionSlope level spectator = 0

def StaticSpectatorMatchingAt (data : Data beam spectrum) : Prop :=
  ∀ spectator, data.firstSpectatorSlope spectator = data.secondSpectatorSlope spectator

/-- Exact conditions inside the selected secular, constant-gradient
adiabatic model. A high-field moment-error bound alone supplies none of the
force-law, zero-slope, or spectator-transport conditions. -/
def SecularForceSetupAt (data : Data beam spectrum) : Prop :=
  spectrum.PhysicalAt data.firstField ∧ spectrum.PhysicalAt data.secondField ∧
    data.AdiabaticForceLawsAt ∧ data.FieldIndependentInteractionSlopesAt

def ForceCalculationAt (data : Data beam spectrum) : Prop :=
  data.NuclearMomentCalibrationAt ∧ data.SlopeCalculationsAt ∧ data.StaticSpectatorMatchingAt

def JointSpectatorControlAt (data : Data beam spectrum) (speed : Real) : Prop :=
  ∀ initial spectator, spectator ∈ (data.spectatorPopulation speed initial).support ->
    ∀ outcome, outcome ∈ (data.jointTransition speed initial spectator).support ->
      data.firstSpectatorSlope spectator = data.secondSpectatorSlope outcome.2

/-- The target nuclear transition law must be the actual marginal for
each populated spectator branch, not an average auxiliary probability. -/
def NuclearMarginalCalculationAt (data : Data beam spectrum) (speed : Real) : Prop :=
  ∀ initial spectator, spectator ∈ (data.spectatorPopulation speed initial).support ->
    ∀ final, ((data.jointTransition speed initial spectator).map Prod.fst final).toReal =
      beam.transition speed initial final

def PreparedTransmissionCalculationAt (data : Data beam spectrum) (speed : Real) : Prop :=
  ∀ initial, average (data.spectatorPopulation speed initial) (data.transmission speed initial) =
    beam.transmission speed initial

def TransmissionDomainAt (data : Data beam spectrum) (speed : Real) : Prop :=
  ∀ initial spectator, 0 ≤ data.transmission speed initial spectator ∧
    data.transmission speed initial spectator ≤ 1

def JointReadoutCalculationAt (data : Data beam spectrum) : Prop :=
  ∀ᵐ speed ∂beam.sourceMeasure,
    data.TransmissionDomainAt speed ∧ data.PreparedTransmissionCalculationAt speed ∧
      data.NuclearMarginalCalculationAt speed ∧ data.JointSpectatorControlAt speed

def transitionAcceptance (data : Data beam spectrum) (speed : Real)
    (initial : Sublevel N) (spectator : Spectator) : Real :=
  average (data.jointTransition speed initial spectator)
    (fun outcome => beam.apparatus.acceptance (data.ray speed initial spectator outcome))

def baselineDensity (data : Data beam spectrum) (speed : Real) : Real :=
  ∑ initial, beam.initialPopulation speed initial * average (data.spectatorPopulation speed initial)
    (fun spectator => data.transmission speed initial spectator *
      beam.apparatus.acceptance (data.ray speed initial spectator (initial, spectator)))

def drivenDensity (data : Data beam spectrum) (speed : Real) : Real :=
  ∑ initial, beam.initialPopulation speed initial * average (data.spectatorPopulation speed initial)
    (fun spectator => data.transmission speed initial spectator *
      data.transitionAcceptance speed initial spectator)

def baselineIntensity (data : Data beam spectrum) : Real :=
  ∫ speed, data.baselineDensity speed ∂beam.sourceMeasure

def drivenIntensity (data : Data beam spectrum) : Real :=
  ∫ speed, data.drivenDensity speed ∂beam.sourceMeasure

def baselineSignal (data : Data beam spectrum) : Real :=
  beam.detectorGain * data.baselineIntensity + beam.baselineBackground

def drivenSignal (data : Data beam spectrum) : Real :=
  beam.detectorGain * data.drivenIntensity + beam.drivenBackground

def ConditionalExpectationsDefinedAt (data : Data beam spectrum) (speed : Real) : Prop :=
  ∀ initial,
    AverageDefinedAt (data.spectatorPopulation speed initial)
      (fun spectator => data.transmission speed initial spectator *
        beam.apparatus.acceptance (data.ray speed initial spectator (initial, spectator))) ∧
    AverageDefinedAt (data.spectatorPopulation speed initial)
      (fun spectator => data.transmission speed initial spectator * data.transitionAcceptance speed initial spectator) ∧
    ∀ spectator, AverageDefinedAt (data.jointTransition speed initial spectator)
      (fun outcome => beam.apparatus.acceptance (data.ray speed initial spectator outcome))

theorem the_joint_transition_acceptance_is_a_genuine_bounded_expectation
    (data : Data beam spectrum) (speed : Real) (initial : Sublevel N) (spectator : Spectator) :
    AverageDefinedAt (data.jointTransition speed initial spectator)
        (fun outcome => beam.apparatus.acceptance (data.ray speed initial spectator outcome)) ∧
      0 ≤ data.transitionAcceptance speed initial spectator ∧ data.transitionAcceptance speed initial spectator ≤ 1 :=
  bounded_branch_observables_have_genuine_probability_averages _ _
    (fun outcome => beam.apparatus.aperture_acceptance_is_a_bounded_indicator
      (data.ray speed initial spectator outcome))

theorem bounded_spectator_transmission_gives_defined_conditional_expectations
    (data : Data beam spectrum) (speed : Real) (transmission : data.TransmissionDomainAt speed) :
    data.ConditionalExpectationsDefinedAt speed := by
  have product (first second : Real) (a : 0 ≤ first ∧ first ≤ 1) (b : 0 ≤ second ∧ second ≤ 1) :
      0 ≤ first * second ∧ first * second ≤ 1 := by
    refine ⟨mul_nonneg a.1 b.1, ?_⟩
    simpa only [one_mul] using mul_le_mul a.2 b.2 b.1 (by norm_num : (0 : Real) ≤ 1)
  intro initial
  refine ⟨?_, ?_, fun spectator => (data.the_joint_transition_acceptance_is_a_genuine_bounded_expectation
    speed initial spectator).1⟩
  · exact (bounded_branch_observables_have_genuine_probability_averages _ _
      (fun spectator => product _ _ (transmission initial spectator)
        (beam.apparatus.aperture_acceptance_is_a_bounded_indicator _))).1
  · exact (bounded_branch_observables_have_genuine_probability_averages _ _
      (fun spectator => product _ _ (transmission initial spectator)
        (data.the_joint_transition_acceptance_is_a_genuine_bounded_expectation speed initial spectator).2)).1

theorem the_same_signed_moment_calibrates_the_spectral_nuclear_projection
    (data : Data beam spectrum) (positiveSpin : 0 < N)
    (calibration : data.NuclearMomentCalibrationAt) (level : Sublevel N) :
    spectrum.planckConstant * spectrum.signedGyromagneticRatio * magneticQuantumNumber N level =
      magneticProjection N beam.signedMoment level := by
  have nonzero : (N : Real) / 2 ≠ 0 := by positivity
  dsimp [magneticProjection]
  rw [calibration]
  field_simp

def forceSlopeMismatch (data : Data beam spectrum) (initial : Sublevel N)
    (spectator : Spectator) (outcome : Sublevel N × Spectator) : Real :=
  data.firstSpectatorSlope spectator + data.firstInteractionSlope initial spectator -
    data.secondSpectatorSlope outcome.2 - data.secondInteractionSlope outcome.1 outcome.2

def detectorScale (_data : Data beam spectrum) (speed : Real) : Real :=
  beam.apparatus.firstGradientMagnitude * beam.apparatus.geometry.firstFactor /
    (2 * beam.molecularMass * speed ^ 2)

theorem the_detector_correction_retains_actual_spectator_and_interaction_slopes
    (data : Data beam spectrum) (physical : beam.PhysicalAt)
    (matched : beam.apparatus.MatchedGradientGeometryAt)
    (slopes : data.SlopeCalculationsAt) (laws : data.AdiabaticForceLawsAt)
    (calibration : data.NuclearMomentCalibrationAt)
    (speed : Real) (positiveSpeed : 0 < speed) (initial : Sublevel N)
    (spectator : Spectator) (outcome : Sublevel N × Spectator) :
    (beam.apparatus.atDetector (data.ray speed initial spectator outcome)).position -
        (beam.apparatus.atDetector (beam.ray speed initial outcome.1)).position =
      -(data.forceSlopeMismatch initial spectator outcome * data.detectorScale speed) := by
  have projections := data.the_force_readout_ray_uses_the_actual_spectral_projections
    physical.1 slopes laws speed initial spectator outcome
  rw [beam.apparatus.matched_gradient_geometry_computes_the_projection_difference
    (data.ray speed initial spectator outcome) physical.1 ⟨physical.2.1, positiveSpeed⟩ matched,
    beam.apparatus.matched_gradient_geometry_computes_the_projection_difference
      (beam.ray speed initial outcome.1) physical.1 ⟨physical.2.1, positiveSpeed⟩ matched,
    projections.1, projections.2]
  dsimp [firstProjection, secondProjection, forceSlopeMismatch, detectorScale, ray, MultipletBeam.Data.ray]
  rw [← data.the_same_signed_moment_calibrates_the_spectral_nuclear_projection physical.2.2.1 calibration initial,
    ← data.the_same_signed_moment_calibrates_the_spectral_nuclear_projection physical.2.2.1 calibration outcome.1]
  ring

theorem a_force_slope_budget_bounds_the_actual_detector_position_error
    (data : Data beam spectrum) (physical : beam.PhysicalAt)
    (matched : beam.apparatus.MatchedGradientGeometryAt)
    (slopes : data.SlopeCalculationsAt) (laws : data.AdiabaticForceLawsAt)
    (calibration : data.NuclearMomentCalibrationAt)
    (speed : Real) (positiveSpeed : 0 < speed) (initial : Sublevel N)
    (spectator : Spectator) (outcome : Sublevel N × Spectator)
    (budget : Real) (bound : |data.forceSlopeMismatch initial spectator outcome| ≤ budget) :
    |(beam.apparatus.atDetector (data.ray speed initial spectator outcome)).position -
        (beam.apparatus.atDetector (beam.ray speed initial outcome.1)).position| ≤
      budget * data.detectorScale speed := by
  have geometry := beam.apparatus.geometry.physical_geometry_has_positive_deflection_factors physical.1.1
  have scale : 0 < data.detectorScale speed := by
    unfold detectorScale
    exact div_pos (mul_pos physical.1.2.1 geometry.1)
      (mul_pos (mul_pos (by norm_num) physical.2.1) (sq_pos_of_pos positiveSpeed))
  rw [data.the_detector_correction_retains_actual_spectator_and_interaction_slopes
    physical matched slopes laws calibration speed positiveSpeed initial spectator outcome,
    abs_neg, abs_mul, abs_of_pos scale]
  exact mul_le_mul_of_nonneg_right bound scale.le

theorem a_force_error_budget_preserves_aperture_decisions_only_with_a_margin
    (data : Data beam spectrum) (physical : beam.PhysicalAt)
    (matched : beam.apparatus.MatchedGradientGeometryAt)
    (slopes : data.SlopeCalculationsAt) (laws : data.AdiabaticForceLawsAt)
    (calibration : data.NuclearMomentCalibrationAt)
    (speed : Real) (positiveSpeed : 0 < speed) (initial : Sublevel N)
    (spectator : Spectator) (outcome : Sublevel N × Spectator)
    (budget : Real) (bound : |data.forceSlopeMismatch initial spectator outcome| ≤ budget) :
    (|(beam.apparatus.atDetector (beam.ray speed initial outcome.1)).position| +
        budget * data.detectorScale speed ≤ beam.apparatus.detectorHalfWidth ->
      beam.apparatus.acceptance (data.ray speed initial spectator outcome) = 1) ∧
    (beam.apparatus.detectorHalfWidth + budget * data.detectorScale speed <
        |(beam.apparatus.atDetector (beam.ray speed initial outcome.1)).position| ->
      beam.apparatus.acceptance (data.ray speed initial spectator outcome) = 0) := by
  have error := data.a_force_slope_budget_bounds_the_actual_detector_position_error physical matched
    slopes laws calibration speed positiveSpeed initial spectator outcome budget bound
  have magnitudes := (abs_abs_sub_abs_le_abs_sub
    (beam.apparatus.atDetector (data.ray speed initial spectator outcome)).position
    (beam.apparatus.atDetector (beam.ray speed initial outcome.1)).position).trans error
  have intervals := abs_le.mp magnitudes
  constructor
  · intro margin
    have accepted : beam.apparatus.AcceptedAt (data.ray speed initial spectator outcome) := by
      unfold Apparatus.AcceptedAt
      linarith [intervals.2]
    simp [Apparatus.acceptance, accepted]
  · intro margin
    apply beam.apparatus.a_resolved_projection_change_misses_the_actual_detector
    linarith [intervals.1]

theorem matched_forces_and_conserved_spectator_projection_reduce_the_detector_position
    (data : Data beam spectrum) (physical : beam.PhysicalAt)
    (matched : beam.apparatus.MatchedGradientGeometryAt)
    (setup : data.SecularForceSetupAt) (calculation : data.ForceCalculationAt)
    (speed : Real) (positiveSpeed : 0 < speed) (initial : Sublevel N)
    (spectator : Spectator) (outcome : Sublevel N × Spectator)
    (conserved : data.firstSpectatorSlope spectator = data.secondSpectatorSlope outcome.2) :
    (beam.apparatus.atDetector (data.ray speed initial spectator outcome)).position =
      (beam.apparatus.atDetector (beam.ray speed initial outcome.1)).position := by
  have projections := data.the_force_readout_ray_uses_the_actual_spectral_projections
    physical.1 calculation.2.1 setup.2.2.1 speed initial spectator outcome
  have first : data.firstProjection initial spectator =
      magneticProjection N beam.signedMoment initial - data.firstSpectatorSlope spectator := by
    dsimp [firstProjection]
    rw [(setup.2.2.2 initial spectator).1, sub_zero,
      data.the_same_signed_moment_calibrates_the_spectral_nuclear_projection physical.2.2.1 calculation.1]
  have second : data.secondProjection outcome.1 outcome.2 =
      magneticProjection N beam.signedMoment outcome.1 - data.secondSpectatorSlope outcome.2 := by
    dsimp [secondProjection]
    rw [(setup.2.2.2 outcome.1 outcome.2).2, sub_zero,
      data.the_same_signed_moment_calibrates_the_spectral_nuclear_projection physical.2.2.1 calculation.1]
  rw [beam.apparatus.matched_gradient_geometry_computes_the_projection_difference
    (data.ray speed initial spectator outcome) physical.1 ⟨physical.2.1, positiveSpeed⟩ matched,
    beam.apparatus.matched_gradient_geometry_computes_the_projection_difference
      (beam.ray speed initial outcome.1) physical.1 ⟨physical.2.1, positiveSpeed⟩ matched,
    projections.1, projections.2, first, second, conserved]
  dsimp [ray, MultipletBeam.Data.ray]
  ring

theorem conserved_spectator_projection_reduces_actual_aperture_acceptance
    (data : Data beam spectrum) (physical : beam.PhysicalAt)
    (matched : beam.apparatus.MatchedGradientGeometryAt)
    (setup : data.SecularForceSetupAt) (calculation : data.ForceCalculationAt)
    (speed : Real) (positiveSpeed : 0 < speed) (initial : Sublevel N)
    (spectator : Spectator) (outcome : Sublevel N × Spectator)
    (conserved : data.firstSpectatorSlope spectator = data.secondSpectatorSlope outcome.2) :
    beam.apparatus.acceptance (data.ray speed initial spectator outcome) =
      beam.apparatus.acceptance (beam.ray speed initial outcome.1) := by
  unfold Apparatus.acceptance Apparatus.AcceptedAt
  rw [data.matched_forces_and_conserved_spectator_projection_reduce_the_detector_position
    physical matched setup calculation speed positiveSpeed initial spectator outcome conserved]

theorem the_joint_transition_average_uses_the_source_nuclear_marginal
    (data : Data beam spectrum) (physical : beam.PhysicalAt)
    (matched : beam.apparatus.MatchedGradientGeometryAt)
    (setup : data.SecularForceSetupAt) (calculation : data.ForceCalculationAt)
    (speed : Real) (positiveSpeed : 0 < speed)
    (marginal : data.NuclearMarginalCalculationAt speed)
    (control : data.JointSpectatorControlAt speed)
    (initial : Sublevel N) (spectator : Spectator)
    (populated : spectator ∈ (data.spectatorPopulation speed initial).support) :
    data.transitionAcceptance speed initial spectator =
      ∑ final, beam.transition speed initial final * beam.apparatus.acceptance (beam.ray speed initial final) := by
  have reduced : data.transitionAcceptance speed initial spectator =
      average (data.jointTransition speed initial spectator)
        (fun outcome => beam.apparatus.acceptance (beam.ray speed initial outcome.1)) := by
    apply average_congr_on_support
    intro outcome supported
    exact data.conserved_spectator_projection_reduces_actual_aperture_acceptance physical matched
      setup calculation speed positiveSpeed initial spectator outcome
        (control initial spectator populated outcome supported)
  rw [reduced, ← average_map (data.jointTransition speed initial spectator) Prod.fst
    (fun final => beam.apparatus.acceptance (beam.ray speed initial final)),
    average_finite]
  apply Finset.sum_congr rfl
  intro final _
  rw [marginal initial spectator populated final]

theorem actual_spectator_preparation_reduces_the_baseline_density
    (data : Data beam spectrum) (physical : beam.PhysicalAt)
    (matched : beam.apparatus.MatchedGradientGeometryAt)
    (setup : data.SecularForceSetupAt) (calculation : data.ForceCalculationAt)
    (speed : Real) (positiveSpeed : 0 < speed)
    (preparation : data.PreparedTransmissionCalculationAt speed) :
    data.baselineDensity speed = beam.baselineDensity speed := by
  unfold baselineDensity MultipletBeam.Data.baselineDensity
  apply Finset.sum_congr rfl
  intro initial _
  have unchanged (spectator : Spectator) :
      beam.apparatus.acceptance (data.ray speed initial spectator (initial, spectator)) =
        beam.apparatus.acceptance (beam.ray speed initial initial) :=
    data.conserved_spectator_projection_reduces_actual_aperture_acceptance physical matched
      setup calculation speed positiveSpeed initial spectator (initial, spectator) (calculation.2.2 spectator)
  simp only [unchanged, average_mul_const]
  rw [preparation initial]
  ring

theorem joint_marginals_and_spectator_control_reduce_the_driven_density
    (data : Data beam spectrum) (physical : beam.PhysicalAt)
    (matched : beam.apparatus.MatchedGradientGeometryAt)
    (setup : data.SecularForceSetupAt) (calculation : data.ForceCalculationAt)
    (speed : Real) (positiveSpeed : 0 < speed)
    (preparation : data.PreparedTransmissionCalculationAt speed)
    (marginal : data.NuclearMarginalCalculationAt speed)
    (control : data.JointSpectatorControlAt speed) :
    data.drivenDensity speed = beam.drivenDensity speed := by
  unfold drivenDensity MultipletBeam.Data.drivenDensity
  apply Finset.sum_congr rfl
  intro initial _
  have selected := average_congr_on_support (data.spectatorPopulation speed initial)
    (fun spectator => data.transmission speed initial spectator * data.transitionAcceptance speed initial spectator)
    (fun spectator => data.transmission speed initial spectator *
      ∑ final, beam.transition speed initial final * beam.apparatus.acceptance (beam.ray speed initial final))
    (fun spectator supported => congrArg (data.transmission speed initial spectator * ·)
      (data.the_joint_transition_average_uses_the_source_nuclear_marginal physical matched setup
        calculation speed positiveSpeed marginal control initial spectator supported))
  rw [selected, average_mul_const, preparation]
  ring

theorem force_and_joint_population_controls_reduce_both_measured_densities
    (data : Data beam spectrum) (physical : beam.PhysicalAt)
    (matched : beam.apparatus.MatchedGradientGeometryAt)
    (setup : data.SecularForceSetupAt) (calculation : data.ForceCalculationAt)
    (joint : data.JointReadoutCalculationAt) :
    data.baselineDensity =ᵐ[beam.sourceMeasure] beam.baselineDensity ∧
      data.drivenDensity =ᵐ[beam.sourceMeasure] beam.drivenDensity := by
  constructor
  · filter_upwards [physical.2.2.2.2.2.2, joint] with speed domain inputs
    exact data.actual_spectator_preparation_reduces_the_baseline_density physical matched setup
      calculation speed domain.1 inputs.2.1
  · filter_upwards [physical.2.2.2.2.2.2, joint] with speed domain inputs
    exact data.joint_marginals_and_spectator_control_reduce_the_driven_density physical matched setup
      calculation speed domain.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2

theorem the_molecular_baseline_and_driven_integrals_have_actual_integration_domains
    (data : Data beam spectrum) (physical : beam.PhysicalAt)
    (matched : beam.apparatus.MatchedGradientGeometryAt)
    (setup : data.SecularForceSetupAt) (calculation : data.ForceCalculationAt)
    (joint : data.JointReadoutCalculationAt) (domain : beam.IntegralDomainAt) :
    Integrable data.baselineDensity beam.sourceMeasure ∧ Integrable data.drivenDensity beam.sourceMeasure ∧
      (∀ᵐ speed ∂beam.sourceMeasure, data.ConditionalExpectationsDefinedAt speed) := by
  have densities := data.force_and_joint_population_controls_reduce_both_measured_densities
    physical matched setup calculation joint
  refine ⟨domain.1.congr densities.1.symm, domain.2.1.congr densities.2.symm, ?_⟩
  filter_upwards [joint] with speed inputs
  exact data.bounded_spectator_transmission_gives_defined_conditional_expectations speed inputs.1

theorem the_spectator_resolved_beam_has_the_derived_nuclear_only_mean_signals
    (data : Data beam spectrum) (physical : beam.PhysicalAt)
    (matched : beam.apparatus.MatchedGradientGeometryAt)
    (setup : data.SecularForceSetupAt) (calculation : data.ForceCalculationAt)
    (joint : data.JointReadoutCalculationAt) :
    data.baselineSignal = beam.baselineSignal ∧ data.drivenSignal = beam.drivenSignal := by
  have densities := data.force_and_joint_population_controls_reduce_both_measured_densities
    physical matched setup calculation joint
  have baseline : data.baselineIntensity = beam.baselineIntensity := integral_congr_ae densities.1
  have driven : data.drivenIntensity = beam.drivenIntensity := integral_congr_ae densities.2
  simp [baselineSignal, drivenSignal, MultipletBeam.Data.baselineSignal, MultipletBeam.Data.drivenSignal,
    baseline, driven]

theorem controlled_molecular_signal_loss_requires_populated_nuclear_reorientation
    (data : Data beam spectrum) (physical : beam.PhysicalAt)
    (matched : beam.apparatus.MatchedGradientGeometryAt)
    (setup : data.SecularForceSetupAt) (calculation : data.ForceCalculationAt)
    (joint : data.JointReadoutCalculationAt) (normalized : beam.NormalizedTransitionsAt)
    (domain : beam.IntegralDomainAt) (detector : beam.ControlledDetectorAt)
    (drop : data.drivenSignal < data.baselineSignal) :
    ¬(∀ᵐ speed ∂beam.sourceMeasure, beam.PopulatedReorientationAbsentAt speed) := by
  have signals := data.the_spectator_resolved_beam_has_the_derived_nuclear_only_mean_signals
    physical matched setup calculation joint
  rw [signals.1, signals.2] at drop
  exact beam.a_controlled_multiplet_signal_drop_requires_populated_reorientation
    physical matched normalized domain detector drop

def ObservationAccurateAt (data : Data beam spectrum) (observation : SignalObservation) : Prop :=
  0 ≤ observation.baselineError ∧ 0 ≤ observation.drivenError ∧
    |observation.baselineReading - data.baselineSignal| ≤ observation.baselineError ∧
      |observation.drivenReading - data.drivenSignal| ≤ observation.drivenError

theorem a_resolved_observed_molecular_loss_requires_populated_nuclear_reorientation
    (data : Data beam spectrum) (physical : beam.PhysicalAt)
    (matched : beam.apparatus.MatchedGradientGeometryAt)
    (setup : data.SecularForceSetupAt) (calculation : data.ForceCalculationAt)
    (joint : data.JointReadoutCalculationAt) (normalized : beam.NormalizedTransitionsAt)
    (domain : beam.IntegralDomainAt) (detector : beam.ControlledDetectorAt)
    (observation : SignalObservation) (accurate : data.ObservationAccurateAt observation)
    (resolved : observation.ResolvedObservedLossAt) :
    ¬(∀ᵐ speed ∂beam.sourceMeasure, beam.PopulatedReorientationAbsentAt speed) := by
  have signals := data.the_spectator_resolved_beam_has_the_derived_nuclear_only_mean_signals
    physical matched setup calculation joint
  have nuclearAccuracy : beam.ObservationAccurateAt observation := by
    simpa only [ObservationAccurateAt, MultipletBeam.Data.ObservationAccurateAt,
      signals.1, signals.2] using accurate
  exact beam.a_controlled_resolved_multiplet_readout_requires_populated_reorientation observation
    physical matched normalized domain detector nuclearAccuracy resolved

end Data

namespace Countermodels

set_option backward.isDefEq.respectTransparency false
open PhysicsLogic.Framework

def nuclearProjection (level : Sublevel 2) : Real := magneticQuantumNumber 2 level

def spectatorProjection (spectator : Fin 2) : Real := 2 * magneticQuantumNumber 1 spectator

def totalProjection (level : Sublevel 2) (spectator : Fin 2) : Real :=
  nuclearProjection level + spectatorProjection spectator

def spectrum : EnergySpectrum 2 (Fin 2) where
  planckConstant := 1
  signedGyromagneticRatio := 1
  spectatorEnergy := fun field spectator => -spectatorProjection spectator * field
  interactionEnergy := fun _ _ _ => 0

def withoutSpectator : EnergySpectrum 2 (Fin 2) :=
  { spectrum with spectatorEnergy := fun _ _ => 0 }

theorem both_spin_spectra_are_physical_with_exact_nuclear_gap_control
    (field : Real) (positive : 0 < field) :
    spectrum.PhysicalAt field ∧ withoutSpectator.PhysicalAt field ∧
      spectrum.UniformInteractionGapBoundAt field 0 ∧
      withoutSpectator.UniformInteractionGapBoundAt field 0 := by
  simp [EnergySpectrum.PhysicalAt, spectrum, withoutSpectator, positive,
    EnergySpectrum.UniformInteractionGapBoundAt, EnergySpectrum.interactionGap]

theorem both_spectra_give_the_same_actual_nuclear_frequencies
    (field : Real) (branch : Fin 2) (spectator : Fin 2) :
    spectrum.gapFrequency field branch spectator = field ∧
      withoutSpectator.gapFrequency field branch spectator = field := by
  constructor
  · rw [spectrum.the_actual_adjacent_gap_retains_the_interaction_correction field branch spectator
      (by norm_num [spectrum])]
    simp [spectrum, EnergySpectrum.interactionGap]
  · rw [withoutSpectator.the_actual_adjacent_gap_retains_the_interaction_correction field branch spectator
      (by norm_num [withoutSpectator, spectrum])]
    simp [withoutSpectator, spectrum, EnergySpectrum.interactionGap]

theorem the_positive_frequency_infers_the_exact_intrinsic_nuclear_moment
    (field : Real) (positive : 0 < field) (branch : Fin 2) (spectator : Fin 2) :
    spectrum.actualMomentMagnitude = 1 ∧
      spectrum.inferredMomentMagnitude field branch spectator = 1 := by
  constructor
  · norm_num [EnergySpectrum.actualMomentMagnitude, spectrum]
  · unfold EnergySpectrum.inferredMomentMagnitude EnergySpectrum.positiveFrequency
    rw [(both_spectra_give_the_same_actual_nuclear_frequencies field branch spectator).1,
      abs_of_pos positive]
    norm_num [spectrum, ne_of_gt positive]

theorem the_total_projection_is_derived_from_the_actual_energy
    (field : Real) (level : Sublevel 2) (spectator : Fin 2) :
    EnergySlopeAt spectrum field level spectator (totalProjection level spectator) := by
  have calculated := differentiating_the_actual_spectrum_retains_both_corrections
    spectrum field level spectator (-spectatorProjection spectator) 0
    (by simpa [spectrum] using (hasDerivAt_id field).const_mul (-spectatorProjection spectator))
    (hasDerivAt_const field 0)
  simpa [spectrum, totalProjection, nuclearProjection] using calculated

theorem deleting_spectator_energy_changes_the_actual_force_projection
    (field : Real) (level : Sublevel 2) (spectator : Fin 2) :
    EnergySlopeAt withoutSpectator field level spectator (nuclearProjection level) ∧
      EnergySlopeAt spectrum field level spectator (totalProjection level spectator) ∧
      totalProjection level spectator ≠ nuclearProjection level := by
  refine ⟨?_, the_total_projection_is_derived_from_the_actual_energy field level spectator, ?_⟩
  · have calculated := differentiating_the_actual_spectrum_retains_both_corrections
      withoutSpectator field level spectator 0 0 (hasDerivAt_const field 0) (hasDerivAt_const field 0)
    simpa [withoutSpectator, spectrum, nuclearProjection] using calculated
  · fin_cases spectator <;>
      norm_num [totalProjection, spectatorProjection, magneticQuantumNumber]

def moleculeRay (initial final : Sublevel 2) (before after : Fin 2) : ParticleRay where
  mass := 1
  speed := 1
  projectionBefore := totalProjection initial before
  projectionAfter := totalProjection final after

def nuclearOnlyRay (initial final : Sublevel 2) : ParticleRay where
  mass := 1
  speed := 1
  projectionBefore := nuclearProjection initial
  projectionAfter := nuclearProjection final

theorem every_constructed_ray_uses_the_spectral_energy_slopes
    (field : Real) (initial final : Sublevel 2) (before after : Fin 2) :
    (moleculeRay initial final before after).PhysicalAt ∧
      EnergySlopeAt spectrum field initial before (moleculeRay initial final before after).projectionBefore ∧
      EnergySlopeAt spectrum field final after (moleculeRay initial final before after).projectionAfter := by
  exact ⟨by norm_num [ParticleRay.PhysicalAt, moleculeRay],
    the_total_projection_is_derived_from_the_actual_energy field initial before,
    the_total_projection_is_derived_from_the_actual_energy field final after⟩

theorem matched_transport_retains_both_nuclear_and_spectator_changes
    (apparatus : Apparatus) (initial final : Sublevel 2) (before after : Fin 2)
    (physical : apparatus.PhysicalAt) (matched : apparatus.MatchedGradientGeometryAt) :
    (apparatus.atDetector (moleculeRay initial final before after)).position =
      ((nuclearProjection initial - nuclearProjection final) +
        (spectatorProjection before - spectatorProjection after)) *
          (apparatus.firstGradientMagnitude * apparatus.geometry.firstFactor) / 2 := by
  rw [apparatus.matched_gradient_geometry_computes_the_projection_difference _ physical
    (by norm_num [ParticleRay.PhysicalAt, moleculeRay]) matched]
  dsimp [moleculeRay, totalProjection]
  ring

theorem a_conserved_spectator_cancels_at_the_matched_detector
    (apparatus : Apparatus) (initial final : Sublevel 2) (spectator : Fin 2)
    (physical : apparatus.PhysicalAt) (matched : apparatus.MatchedGradientGeometryAt) :
    (apparatus.atDetector (moleculeRay initial final spectator spectator)).position =
      (apparatus.atDetector (nuclearOnlyRay initial final)).position := by
  rw [matched_transport_retains_both_nuclear_and_spectator_changes apparatus initial final
    spectator spectator physical matched,
    apparatus.matched_gradient_geometry_computes_the_projection_difference _ physical
      (by norm_num [ParticleRay.PhysicalAt, nuclearOnlyRay]) matched]
  dsimp [nuclearOnlyRay]
  ring

def geometry : Geometry := ⟨1, 1, 1, 1, 1, 1⟩
def matchedApparatus : Apparatus := ⟨geometry, 1, 1, 1 / 4⟩
def mismatchedApparatus : Apparatus := ⟨geometry, 1, 2, 1 / 4⟩

/- This deliberately selected spectator-resonant pulse is not the source's
nuclear-resonant drive. It witnesses why frequency and drive identification
cannot be replaced by a magnetic deflection alone. -/
def spectatorGapFrequency (field : Real) (level : Sublevel 2) : Real :=
  (spectrum.energy field level 1 - spectrum.energy field level 0) / spectrum.planckConstant

theorem the_spectator_resonance_is_distinct_from_the_target_nuclear_resonance
    (field : Real) (positive : 0 < field) (level : Sublevel 2) (branch : Fin 2) (spectator : Fin 2) :
    spectatorGapFrequency field level = 2 * field ∧
      spectatorGapFrequency field level ≠ spectrum.gapFrequency field branch spectator := by
  have gap : spectatorGapFrequency field level = 2 * field := by
    norm_num [spectatorGapFrequency, EnergySpectrum.energy, spectrum,
      spectatorProjection, magneticQuantumNumber]
    ring
  refine ⟨gap, ?_⟩
  rw [gap, (both_spectra_give_the_same_actual_nuclear_frequencies field branch spectator).1]
  linarith

def spectatorFlip : CoherentTwoState.Operator := CoherentTwoState.pulseMatrix 1 0 (Real.pi / 2)

theorem a_selected_unitary_pulse_really_flips_the_spectator :
    CoherentTwoState.NonvacuousCoherentTransitionAt spectatorFlip CoherentTwoState.lowerState
      (spectatorFlip.mulVec CoherentTwoState.lowerState) 1 := by
  refine ⟨CoherentTwoState.pulse_is_unitary 1 0 _ (by norm_num),
    CoherentTwoState.lower_state_is_normalized, rfl, ?_⟩
  rw [spectatorFlip, CoherentTwoState.single_pulse_transition_probability]
  norm_num

theorem the_spectator_pulse_has_an_actual_rotating_frame_generator :
    CoherentTwoState.SolvesSchrodingerAt (CoherentTwoState.rotatingGenerator 1 0 1)
      (fun time => (CoherentTwoState.pulseMatrix 1 0 (time / 2)).mulVec CoherentTwoState.lowerState) := by
  simpa using CoherentTwoState.pulse_solves_schrodinger 1 0 1 (by norm_num)
    CoherentTwoState.lowerState

theorem the_apparatuses_are_physical_but_only_one_is_matched :
    matchedApparatus.PhysicalAt ∧ mismatchedApparatus.PhysicalAt ∧
      matchedApparatus.MatchedGradientGeometryAt ∧ ¬mismatchedApparatus.MatchedGradientGeometryAt := by
  norm_num [Apparatus.PhysicalAt, Apparatus.MatchedGradientGeometryAt, Geometry.PhysicalAt,
    Geometry.firstFactor, Geometry.secondFactor, Geometry.slitDistance, Geometry.postSlitDistance,
    geometry, matchedApparatus, mismatchedApparatus]

theorem exact_nuclear_frequency_and_matching_do_not_exclude_a_spectator_only_deflection :
    spectrum.PhysicalAt 1000 ∧ spectrum.UniformInteractionGapBoundAt 1000 0 ∧
      spectrum.inferredMomentMagnitude 1000 0 0 = spectrum.actualMomentMagnitude ∧
      matchedApparatus.MatchedGradientGeometryAt ∧
      (matchedApparatus.atDetector (moleculeRay 1 1 0 1)).position = 3 ∧
      ¬matchedApparatus.AcceptedAt (moleculeRay 1 1 0 1) := by
  have precise := the_positive_frequency_infers_the_exact_intrinsic_nuclear_moment 1000 (by norm_num) 0 0
  have position := matched_transport_retains_both_nuclear_and_spectator_changes matchedApparatus
    1 1 0 1 the_apparatuses_are_physical_but_only_one_is_matched.1
      the_apparatuses_are_physical_but_only_one_is_matched.2.2.1
  norm_num [nuclearProjection, spectatorProjection, magneticQuantumNumber, matchedApparatus,
    geometry, Geometry.firstFactor, Geometry.slitDistance, Geometry.postSlitDistance] at position
  change (matchedApparatus.atDetector (moleculeRay 1 1 0 1)).position = 3 at position
  refine ⟨(both_spin_spectra_are_physical_with_exact_nuclear_gap_control 1000 (by norm_num)).1,
    (both_spin_spectra_are_physical_with_exact_nuclear_gap_control 1000 (by norm_num)).2.2.1,
    precise.2.trans precise.1.symm, the_apparatuses_are_physical_but_only_one_is_matched.2.2.1,
    position, ?_⟩
  unfold Apparatus.AcceptedAt
  rw [position]
  norm_num [matchedApparatus]

theorem cancellation_of_the_endpoint_does_not_preserve_the_selected_initial_ray :
    (matchedApparatus.atDetector (moleculeRay 1 1 0 0)).position =
      (matchedApparatus.atDetector (nuclearOnlyRay 1 1)).position ∧
      matchedApparatus.collimatedInitialSlope (moleculeRay 1 1 0 0) = -1 / 2 ∧
      matchedApparatus.collimatedInitialSlope (nuclearOnlyRay 1 1) = 0 := by
  refine ⟨a_conserved_spectator_cancels_at_the_matched_detector matchedApparatus 1 1 0
    the_apparatuses_are_physical_but_only_one_is_matched.1
    the_apparatuses_are_physical_but_only_one_is_matched.2.2.1, ?_⟩
  norm_num [Apparatus.collimatedInitialSlope, Apparatus.firstCurvature, matchedApparatus,
    geometry, Geometry.slitDistance, moleculeRay, nuclearOnlyRay, totalProjection,
    nuclearProjection, spectatorProjection, magneticQuantumNumber]

def spectatorWeight (_spectator : Fin 2) : Real := 1 / 2

theorem the_spectator_population_is_normalized_and_has_zero_mean_projection :
    (∀ spectator, 0 < spectatorWeight spectator) ∧
      (∑ spectator, spectatorWeight spectator) = 1 ∧
      (∑ spectator, spectatorWeight spectator * spectatorProjection spectator) = 0 := by
  norm_num [spectatorWeight, spectatorProjection, magneticQuantumNumber, Fin.sum_univ_two]

theorem the_mismatched_aperture_resolves_both_spectator_branches :
    (∀ spectator, mismatchedApparatus.acceptance (moleculeRay 1 1 spectator spectator) = 0) ∧
      mismatchedApparatus.acceptance (nuclearOnlyRay 1 1) = 1 := by
  constructor
  · intro spectator
    fin_cases spectator <;>
      norm_num [Apparatus.acceptance, Apparatus.AcceptedAt, Apparatus.atDetector, Apparatus.atSlit,
        Apparatus.collimatedInitialSlope, Apparatus.firstCurvature, Apparatus.secondCurvature,
        Geometry.slitDistance, drift, magnet, mismatchedApparatus, geometry, moleculeRay,
        totalProjection, nuclearProjection, spectatorProjection, magneticQuantumNumber]
  · norm_num [Apparatus.acceptance, Apparatus.AcceptedAt, Apparatus.atDetector, Apparatus.atSlit,
      Apparatus.collimatedInitialSlope, Apparatus.firstCurvature, Apparatus.secondCurvature,
      Geometry.slitDistance, drift, magnet, mismatchedApparatus, geometry, nuclearOnlyRay,
      nuclearProjection, magneticQuantumNumber]

theorem zero_mean_spectator_moment_does_not_justify_averaging_before_aperture_selection :
    (∑ spectator, spectatorWeight spectator * spectatorProjection spectator) = 0 ∧
      (∑ spectator, spectatorWeight spectator *
        mismatchedApparatus.acceptance (moleculeRay 1 1 spectator spectator)) = 0 ∧
      mismatchedApparatus.acceptance (nuclearOnlyRay 1 1) = 1 := by
  refine ⟨the_spectator_population_is_normalized_and_has_zero_mean_projection.2.2, ?_,
    the_mismatched_aperture_resolves_both_spectator_branches.2⟩
  simp [the_mismatched_aperture_resolves_both_spectator_branches.1]

def nuclearBeam : MultipletBeam.Data 2 where
  apparatus := matchedApparatus
  molecularMass := 1
  signedMoment := 1
  sourceMeasure := Measure.dirac 1
  initialPopulation := fun _ initial => if initial = 1 then 1 else 0
  transmission := fun _ _ => 1
  auxiliaryProbability := fun _ => 0
  detectorGain := 1
  baselineBackground := 0
  drivenBackground := 0

def jointBeam (flipSpectator : Bool) : Data nuclearBeam spectrum where
  firstField := 1000
  secondField := 1000
  firstSpectatorSlope := fun spectator => -spectatorProjection spectator
  secondSpectatorSlope := fun spectator => -spectatorProjection spectator
  firstInteractionSlope := fun _ _ => 0
  secondInteractionSlope := fun _ _ => 0
  firstForce := totalProjection
  secondForce := fun level spectator => -totalProjection level spectator
  spectatorPopulation := fun _ _ => PMF.pure 0
  transmission := fun _ _ _ => 1
  jointTransition := fun _ initial spectator =>
    PMF.pure (initial, if flipSpectator then Fin.rev spectator else spectator)

theorem the_zero_drive_nuclear_kernel_is_the_identity
    (speed : Real) (initial final : Sublevel 2) :
    nuclearBeam.transition speed initial final = if initial = final then 1 else 0 := by
  change fromAuxiliaryProbability 2 0 initial final = _
  simp only [fromAuxiliaryProbability, sub_zero, Real.sqrt_one, Real.sqrt_zero,
    the_general_spin_one_kernel_has_all_nine_entries]
  fin_cases initial <;> fin_cases final <;> norm_num [spinOneEntry]

theorem the_nuclear_reference_beam_has_physical_normalized_preparation_and_controlled_detection :
    nuclearBeam.PhysicalAt ∧ nuclearBeam.IntegralDomainAt ∧
      nuclearBeam.apparatus.MatchedGradientGeometryAt ∧ nuclearBeam.ControlledDetectorAt := by
  refine ⟨?_, ⟨integrable_dirac (by simp), integrable_dirac (by simp), integrable_dirac (by simp)⟩,
    the_apparatuses_are_physical_but_only_one_is_matched.2.2.1, by norm_num [MultipletBeam.Data.ControlledDetectorAt, nuclearBeam]⟩
  refine ⟨the_apparatuses_are_physical_but_only_one_is_matched.1, by norm_num [nuclearBeam],
    by norm_num, by norm_num [nuclearBeam], ?_, ?_, ?_⟩
  · dsimp [nuclearBeam]
    infer_instance
  · simp [MultipletBeam.Data.referenceIntensity, nuclearBeam]
  · simp only [nuclearBeam, ae_dirac_eq]
    norm_num [MultipletBeam.Data.ChannelDomainAt, nuclearBeam]
    intro initial
    split_ifs <;> norm_num

theorem the_joint_force_rays_are_the_spectrally_calculated_molecular_rays
    (flipSpectator : Bool) (initial final : Sublevel 2) (before after : Fin 2) :
    (jointBeam flipSpectator).ray 1 initial before (final, after) = moleculeRay initial final before after := by
  norm_num [Data.ray, jointBeam, nuclearBeam, matchedApparatus, moleculeRay]

theorem the_joint_beam_satisfies_the_actual_spectral_force_calculations (flipSpectator : Bool) :
    (jointBeam flipSpectator).ForceCalculationAt := by
  refine ⟨by norm_num [Data.NuclearMomentCalibrationAt, nuclearBeam, spectrum], ?_, fun _ => rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro spectator
    simpa [jointBeam, spectrum] using (hasDerivAt_id (1000 : Real)).const_mul (-spectatorProjection spectator)
  · intro spectator
    simpa [jointBeam, spectrum] using (hasDerivAt_id (1000 : Real)).const_mul (-spectatorProjection spectator)
  · intro level spectator
    exact hasDerivAt_const _ 0
  · intro level spectator
    exact hasDerivAt_const _ 0

theorem the_joint_beam_realizes_adiabatic_forces_in_both_magnets (flipSpectator : Bool) :
    (jointBeam flipSpectator).SecularForceSetupAt := by
  have physical := (both_spin_spectra_are_physical_with_exact_nuclear_gap_control 1000 (by norm_num)).1
  refine ⟨physical, physical, ⟨?_, ?_⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  · intro level spectator
    have slope := the_total_projection_is_derived_from_the_actual_energy
      ((jointBeam flipSpectator).firstFieldProfile 0) level spectator
    have field : HasDerivAt (jointBeam flipSpectator).firstFieldProfile 1 0 := by
      change HasDerivAt (fun coordinate : Real => 1000 + 1 * coordinate) 1 0
      simpa only [one_mul, id_eq] using
        (hasDerivAt_id (0 : Real)).const_add (1000 : Real)
    simpa only [AdiabaticForceAt, jointBeam, mul_one] using slope.comp 0 field
  · intro level spectator
    have slope := the_total_projection_is_derived_from_the_actual_energy
      ((jointBeam flipSpectator).secondFieldProfile 0) level spectator
    have field : HasDerivAt (jointBeam flipSpectator).secondFieldProfile (-1) 0 := by
      change HasDerivAt (fun coordinate : Real => 1000 - 1 * coordinate) (-1) 0
      simpa only [one_mul, id_eq, sub_zero, zero_sub, Pi.sub_apply] using
        (hasDerivAt_const (0 : Real) (1000 : Real)).sub (hasDerivAt_id 0)
    simpa only [AdiabaticForceAt, jointBeam, mul_neg_one] using slope.comp 0 field

theorem both_joint_beams_have_correct_nuclear_marginals_and_preparation
    (flipSpectator : Bool) (speed : Real) :
    (jointBeam flipSpectator).TransmissionDomainAt speed ∧
      (jointBeam flipSpectator).PreparedTransmissionCalculationAt speed ∧
        (jointBeam flipSpectator).NuclearMarginalCalculationAt speed := by
  refine ⟨by intro _ _; norm_num [jointBeam], ?_, ?_⟩
  · intro initial
    exact average_const _ 1
  · intro initial spectator _supported final
    rw [the_zero_drive_nuclear_kernel_is_the_identity]
    simp [jointBeam, PMF.pure_map, PMF.pure_apply, eq_comm]
    split_ifs <;> norm_num

theorem the_unchanged_spectator_model_satisfies_all_joint_readout_controls :
    (jointBeam false).JointReadoutCalculationAt := by
  apply ae_of_all
  intro speed
  have calculated := both_joint_beams_have_correct_nuclear_marginals_and_preparation false speed
  refine ⟨calculated.1, calculated.2.1, calculated.2.2, ?_⟩
  intro initial spectator _populated outcome supported
  have equal : outcome = (initial, spectator) := by
    simpa [jointBeam, PMF.mem_support_pure_iff] using supported
  rw [equal]
  rfl

theorem the_spectator_flip_model_violates_the_actual_joint_control :
    ¬(jointBeam true).JointSpectatorControlAt 1 := by
  intro control
  have impossible := control 1 0 (by simp [jointBeam]) (1, 1) (by simp [jointBeam])
  norm_num [jointBeam, spectatorProjection, magneticQuantumNumber] at impossible

theorem neither_joint_beam_has_any_nuclear_reorientation (speed : Real) :
    nuclearBeam.PopulatedReorientationAbsentAt speed := by
  intro initial final different
  rw [the_zero_drive_nuclear_kernel_is_the_identity, if_neg different]
  simp

theorem the_reference_and_static_spectator_beams_have_unit_mean_signals :
    nuclearBeam.baselineSignal = 1 ∧ nuclearBeam.drivenSignal = 1 ∧
      (jointBeam false).baselineSignal = 1 ∧ (jointBeam false).drivenSignal = 1 := by
  have accepted (initial : Sublevel 2) :
      nuclearBeam.apparatus.acceptance (nuclearBeam.ray 1 initial initial) = 1 := by
    apply nuclearBeam.apparatus.matched_fields_transmit_each_unchanged_positive_speed_ray
      (nuclearBeam.ray 1 initial initial)
      the_nuclear_reference_beam_has_physical_normalized_preparation_and_controlled_detection.1.1
      ⟨by norm_num [MultipletBeam.Data.ray, nuclearBeam], by norm_num [MultipletBeam.Data.ray]⟩
      the_nuclear_reference_beam_has_physical_normalized_preparation_and_controlled_detection.2.2.1
  have baseline : nuclearBeam.baselineSignal = 1 := by
    have density : nuclearBeam.baselineDensity 1 = 1 := by
      unfold MultipletBeam.Data.baselineDensity
      simp only [accepted, mul_one]
      norm_num [nuclearBeam]
    change 1 * (∫ speed, nuclearBeam.baselineDensity speed ∂Measure.dirac 1) + 0 = 1
    rw [integral_dirac, density]
    norm_num
  have driven : nuclearBeam.drivenSignal = 1 := by
    have row (initial : Sublevel 2) : ∑ final, nuclearBeam.transition 1 initial final *
        nuclearBeam.apparatus.acceptance (nuclearBeam.ray 1 initial final) = 1 := by
      simp [the_zero_drive_nuclear_kernel_is_the_identity, accepted]
    have density : nuclearBeam.drivenDensity 1 = 1 := by
      unfold MultipletBeam.Data.drivenDensity
      simp only [row, mul_one]
      norm_num [nuclearBeam]
    change 1 * (∫ speed, nuclearBeam.drivenDensity speed ∂Measure.dirac 1) + 0 = 1
    rw [integral_dirac, density]
    norm_num
  have signals := (jointBeam false).the_spectator_resolved_beam_has_the_derived_nuclear_only_mean_signals
    the_nuclear_reference_beam_has_physical_normalized_preparation_and_controlled_detection.1
    the_nuclear_reference_beam_has_physical_normalized_preparation_and_controlled_detection.2.2.1
    (the_joint_beam_realizes_adiabatic_forces_in_both_magnets false)
    (the_joint_beam_satisfies_the_actual_spectral_force_calculations false)
    the_unchanged_spectator_model_satisfies_all_joint_readout_controls
  exact ⟨baseline, driven, signals.1.trans baseline, signals.2.trans driven⟩

theorem the_spectator_only_flip_lowers_the_actual_joint_beam_signal :
    (jointBeam true).baselineSignal = 1 ∧ (jointBeam true).drivenSignal = 0 := by
  have sameBaseline : (jointBeam true).baselineSignal = (jointBeam false).baselineSignal := rfl
  refine ⟨sameBaseline.trans the_reference_and_static_spectator_beams_have_unit_mean_signals.2.2.1, ?_⟩
  have missed : matchedApparatus.acceptance (moleculeRay 1 1 0 1) = 0 := by
    simp [Apparatus.acceptance, exact_nuclear_frequency_and_matching_do_not_exclude_a_spectator_only_deflection.2.2.2.2.2]
  simp only [Data.drivenSignal, Data.drivenIntensity, nuclearBeam, integral_dirac]
  simp only [Data.drivenDensity, Data.transitionAcceptance, jointBeam, average_pure,
    ↓reduceIte, Fin.rev_zero]
  norm_num [nuclearBeam]
  change matchedApparatus.acceptance ((jointBeam true).ray 1 1 0 (1, 1)) = 0
  rw [the_joint_force_rays_are_the_spectrally_calculated_molecular_rays, missed]

/-- This acts trivially on the nucleus and uses the separately selected
spectator-resonant pulse, not the source's nuclear-resonant drive. -/
def jointSpectatorPulse : Matrix (Sublevel 2 × Fin 2) (Sublevel 2 × Fin 2) Complex :=
  Matrix.kronecker (1 : Matrix (Sublevel 2) (Sublevel 2) Complex) spectatorFlip

theorem the_spectator_only_joint_pulse_is_actually_unitary :
    jointSpectatorPulse.conjTranspose * jointSpectatorPulse = 1 ∧
      jointSpectatorPulse * jointSpectatorPulse.conjTranspose = 1 := by
  have unitary := a_selected_unitary_pulse_really_flips_the_spectator.1
  have right : spectatorFlip * spectatorFlip.conjTranspose = 1 := mul_eq_one_comm.mp unitary
  dsimp [jointSpectatorPulse]
  constructor
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, one_mul, unitary, Matrix.one_kronecker_one]
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, one_mul, right, Matrix.one_kronecker_one]

theorem the_joint_flip_kernel_is_the_actual_born_probability_of_the_unitary_pulse
    (speed : Real) (initial : Sublevel 2) (spectator : Fin 2)
    (outcome : Sublevel 2 × Fin 2) :
    ((jointBeam true).jointTransition speed initial spectator outcome).toReal =
      Complex.normSq (jointSpectatorPulse outcome (initial, spectator)) := by
  rcases outcome with ⟨final, after⟩
  fin_cases initial <;> fin_cases spectator <;> fin_cases final <;> fin_cases after <;>
    norm_num [jointBeam, PMF.pure_apply, jointSpectatorPulse, Matrix.kronecker_apply,
      spectatorFlip, CoherentTwoState.pulseMatrix, CoherentTwoState.su2Matrix,
      Matrix.one_apply, Complex.normSq_apply] <;> norm_num [Fin.rev, Fin.last, Fin.ext_iff]

def equalSpectatorPopulation : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 1 / 2) (by
    norm_num [Fin.sum_univ_two]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

def SourceDirectionAvailableAt (slope : Real) : Prop := -3 / 4 ≤ slope ∧ slope ≤ 1 / 4

open scoped Classical in
def directionFilteredBeam : Data nuclearBeam spectrum :=
  { jointBeam false with
    spectatorPopulation := fun _ _ => equalSpectatorPopulation
    transmission := fun speed initial spectator =>
      if SourceDirectionAvailableAt (matchedApparatus.collimatedInitialSlope
        ((jointBeam false).ray speed initial spectator (initial, spectator))) then 1 else 0 }

theorem the_source_direction_filter_selects_one_of_two_populated_spectator_branches :
    directionFilteredBeam.transmission 1 1 0 = 1 ∧ directionFilteredBeam.transmission 1 1 1 = 0 ∧
      average (directionFilteredBeam.spectatorPopulation 1 1)
        (directionFilteredBeam.transmission 1 1) = 1 / 2 := by
  have first : directionFilteredBeam.transmission 1 1 0 = 1 := by
    dsimp [directionFilteredBeam]
    rw [the_joint_force_rays_are_the_spectrally_calculated_molecular_rays,
      cancellation_of_the_endpoint_does_not_preserve_the_selected_initial_ray.2.1]
    norm_num [SourceDirectionAvailableAt]
  have second : directionFilteredBeam.transmission 1 1 1 = 0 := by
    dsimp [directionFilteredBeam]
    rw [the_joint_force_rays_are_the_spectrally_calculated_molecular_rays]
    norm_num [SourceDirectionAvailableAt, Apparatus.collimatedInitialSlope, Apparatus.firstCurvature,
      matchedApparatus, geometry, Geometry.slitDistance, moleculeRay, totalProjection,
      nuclearProjection, spectatorProjection, magneticQuantumNumber]
  refine ⟨first, second, ?_⟩
  rw [average_finite, Fin.sum_univ_two, first, second]
  norm_num [directionFilteredBeam, equalSpectatorPopulation, PMF.ofFintype_apply]

theorem matching_with_unchanged_spectators_does_not_supply_the_prepared_source_weights :
    directionFilteredBeam.SecularForceSetupAt ∧ directionFilteredBeam.ForceCalculationAt ∧
      directionFilteredBeam.JointSpectatorControlAt 1 ∧
        ¬directionFilteredBeam.PreparedTransmissionCalculationAt 1 := by
  refine ⟨the_joint_beam_realizes_adiabatic_forces_in_both_magnets false,
    the_joint_beam_satisfies_the_actual_spectral_force_calculations false, ?_, ?_⟩
  · intro initial spectator _populated outcome supported
    have equal : outcome = (initial, spectator) := by
      simpa [directionFilteredBeam, jointBeam, PMF.mem_support_pure_iff] using supported
    rw [equal]
    rfl
  · intro preparation
    have incompatible := preparation 1
    rw [the_source_direction_filter_selects_one_of_two_populated_spectator_branches.2.2] at incompatible
    norm_num [nuclearBeam] at incompatible

theorem a_computed_force_error_budget_without_aperture_margin_does_not_preserve_acceptance :
    |(matchedApparatus.atDetector ((jointBeam true).ray 1 1 0 (1, 1))).position -
        (matchedApparatus.atDetector (nuclearBeam.ray 1 1 1)).position| ≤
      2 * (jointBeam true).detectorScale 1 ∧
    matchedApparatus.acceptance (nuclearBeam.ray 1 1 1) = 1 ∧
      matchedApparatus.acceptance ((jointBeam true).ray 1 1 0 (1, 1)) = 0 := by
  have physical := the_nuclear_reference_beam_has_physical_normalized_preparation_and_controlled_detection.1
  refine ⟨(jointBeam true).a_force_slope_budget_bounds_the_actual_detector_position_error
    physical the_apparatuses_are_physical_but_only_one_is_matched.2.2.1
    (the_joint_beam_satisfies_the_actual_spectral_force_calculations true).2.1
    (the_joint_beam_realizes_adiabatic_forces_in_both_magnets true).2.2.1
    (the_joint_beam_satisfies_the_actual_spectral_force_calculations true).1
    1 (by norm_num) 1 0 (1, 1) 2 (by
      norm_num [Data.forceSlopeMismatch, jointBeam, spectatorProjection, magneticQuantumNumber]), ?_, ?_⟩
  · exact nuclearBeam.apparatus.matched_fields_transmit_each_unchanged_positive_speed_ray
      (nuclearBeam.ray 1 1 1) physical.1 ⟨physical.2.1, by norm_num [MultipletBeam.Data.ray]⟩
      the_apparatuses_are_physical_but_only_one_is_matched.2.2.1
  · rw [the_joint_force_rays_are_the_spectrally_calculated_molecular_rays]
    simp [Apparatus.acceptance, exact_nuclear_frequency_and_matching_do_not_exclude_a_spectator_only_deflection.2.2.2.2.2]

end Countermodels

end
end MolecularForce

structure RabiTypes where
  State : Type uState
  SpectatorState : Type uState
  Nucleus : Type uNucleus
  Molecule : Type uMolecule
  Region : Type uRegion
  Field : Type uField
  FieldValue : Type uFieldValue
  AngularMomentum : Type uAngularMomentum
  Frequency : Type uFrequency
  Probability : Type uProbability
  Signal : Type uSignal
  Curve : Type uCurve
  Ratio : Type uRatio
  GFactor : Type uGFactor
  Spin : Type uSpin
  Moment : Type uMoment
  Observation : Type uObservation
  Calibration : Type uCalibration
  Uncertainty : Type uUncertainty
  Quantity : Type uQuantity
  Formula : Type uFormula
  Procedure : Type uProcedure
  Apparatus : Type uApparatus
  Agent : Type uAgent
  Regime : Type uRegime

structure MolecularBeamResonanceFramework (T : RabiTypes) where
  initialMagneticState : T.State
  finalMagneticState : T.State
  li7MagneticSublevelState : MagneticSublevels.Sublevel 3 -> T.State
  selectedLi7InitialSublevel : MagneticSublevels.Sublevel 3
  selectedLi7FinalSublevel : MagneticSublevels.Sublevel 3
  li6Nucleus : T.Nucleus
  li7Nucleus : T.Nucleus
  f19Nucleus : T.Nucleus
  liClMolecule : T.Molecule
  liFMolecule : T.Molecule
  naFMolecule : T.Molecule
  li2Molecule : T.Molecule
  sourceRegion : T.Region
  firstDeflectionRegion : T.Region
  resonanceRegion : T.Region
  secondDeflectionRegion : T.Region
  detectorRegion : T.Region
  firstGradientField : T.Field
  secondGradientField : T.Field
  homogeneousField : T.Field
  oscillatingField : T.Field
  selectedHomogeneousFieldValue : T.FieldValue
  selectedAngularMomentum : T.AngularMomentum
  larmorFrequency : T.Frequency
  driveFrequency : T.Frequency
  transitionProbability : T.Probability
  auxiliaryTransitionProbability : T.Probability
  refocusedSignal : T.Signal
  resonanceMinimumSignal : T.Signal
  li6Curve : T.Curve
  li7Curve : T.Curve
  f19Curve : T.Curve
  li6PrimaryObservation : T.Observation
  li6ConfirmingObservation : T.Observation
  li7PrimaryObservation : T.Observation
  li7ConfirmingObservation : T.Observation
  f19PrimaryObservation : T.Observation
  f19ConfirmingObservation : T.Observation
  li6FrequencyFieldRatio : T.Ratio
  li7FrequencyFieldRatio : T.Ratio
  f19FrequencyFieldRatio : T.Ratio
  directLithiumMomentRatio : T.Ratio
  hyperfineLithiumMomentRatio : T.Ratio
  li6GFactor : T.GFactor
  li7GFactor : T.GFactor
  f19GFactor : T.GFactor
  li6Spin : T.Spin
  li7Spin : T.Spin
  f19Spin : T.Spin
  li6Moment : T.Moment
  li7Moment : T.Moment
  f19Moment : T.Moment
  frequencyCalibration : T.Calibration
  fieldCalibration : T.Calibration
  absoluteMomentUncertainty : T.Uncertainty
  relativeMomentUncertainty : T.Uncertainty
  tentativeShiftLowerUncertainty : T.Uncertainty
  tentativeShiftUpperUncertainty : T.Uncertainty
  uncertaintyFractionValueAt : T.Uncertainty -> Real
  lineMinimumShiftFractionAt : T.Curve -> T.Regime -> Real
  li7MomentQuantity : T.Quantity
  li7MomentFormula : T.Formula
  resonanceProcedure : T.Procedure
  resonanceApparatus : T.Apparatus
  selectedAgent : T.Agent
  selectedRegime : T.Regime
  fieldMagnitudeValue : T.FieldValue -> Real
  oscillatingFieldAmplitudeValue : T.Field -> Real
  angularMomentumMagnitudeValue : T.AngularMomentum -> Real
  planckConstantValue : Real
  momentMagnitudeValue : T.Moment -> Real
  signedMomentValueAt : T.Nucleus -> Real
  frequencyValue : T.Frequency -> Real
  frequencyFieldRatioValue : T.Ratio -> Real
  gFactorValue : T.GFactor -> Real
  spinValue : T.Spin -> Real
  protonSpecificChargeValue : Real
  interactionTimeValue : Real
  probabilityValue : T.Probability -> Real
  beamReadoutDataAt : T.Molecule -> T.Regime -> MultipletBeam.Data 3
  beamBaselineEfficiencyAt : T.Molecule -> T.Regime -> Real
  beamInteractionLengthValueAt : T.Molecule -> T.Regime -> Real
  beamTransitionProbabilityAt : T.Molecule -> T.Regime -> Real ->
    MagneticSublevels.Sublevel 3 -> MagneticSublevels.Sublevel 3 -> T.Probability
  magneticProjectionValueAt : T.State -> T.Molecule -> T.Regime -> Real
  meanSignalValueAt : T.Signal -> T.Molecule -> T.Regime -> Real
  molecularHighFieldCaseAt :
    T.Molecule -> T.Regime -> MolecularRegime.HighFieldCase 3 T.SpectatorState
  molecularEffectiveSpectrumRepresentsAt :
    MolecularRegime.HighFieldCase 3 T.SpectatorState -> T.Molecule -> T.Regime -> Prop
  molecularBeamReadoutAt : (molecule : T.Molecule) -> (regime : T.Regime) ->
    MolecularForce.Data (beamReadoutDataAt molecule regime)
      (molecularHighFieldCaseAt molecule regime).spectrum
  molecularBeamReadoutRepresentsAt : (molecule : T.Molecule) -> (regime : T.Regime) ->
    MolecularForce.Data (beamReadoutDataAt molecule regime)
      (molecularHighFieldCaseAt molecule regime).spectrum -> Prop

  statesDistinctAt : T.State -> T.State -> T.Regime -> Prop
  moleculeCarriesNucleusAt : T.Molecule -> T.Nucleus -> T.Regime -> Prop
  angularMomentumAndMomentPresentAt :
    T.Molecule -> T.Nucleus -> T.AngularMomentum -> T.Regime -> Prop
  homogeneousFieldAppliedAt :
    T.Field -> T.FieldValue -> T.Region -> T.Molecule -> T.Regime -> Prop
  oscillatingFieldAppliedPerpendicularAt :
    T.Field -> T.Field -> T.Region -> T.Molecule -> T.Regime -> Prop
  oscillatingFieldWeakRelativeToAt :
    T.Field -> T.Field -> T.Molecule -> T.Regime -> Prop
  larmorRelationCalculatedAt :
    T.Nucleus -> T.AngularMomentum -> T.FieldValue -> T.Frequency ->
      T.Regime -> Prop
  rotatingFieldTransitionCalculatedAt :
    T.State -> T.State -> T.Field -> T.Frequency -> T.Probability ->
      T.Molecule -> T.Regime -> Prop
  weakOscillatingTransitionCalculatedAt :
    T.State -> T.State -> T.Field -> T.Frequency -> T.Probability ->
      T.Molecule -> T.Regime -> Prop
  calculatedProbabilityRepresentsTransitionAt :
    T.Probability -> T.State -> T.State -> T.Molecule -> T.Regime -> Prop
  onResonanceReorientationCumulativeAt :
    T.Frequency -> T.Frequency -> T.Molecule -> T.Regime -> Prop
  offResonanceNetReorientationSmallAt :
    T.Frequency -> T.Frequency -> T.Molecule -> T.Regime -> Prop
  oscillatingFieldDecomposesIntoCounterRotatingComponentsAt :
    T.Field -> T.Molecule -> T.Regime -> Prop
  pureOscillatingFieldIsSignInsensitiveAt :
    T.Field -> T.Nucleus -> T.Regime -> Prop
  methodMeasuresMomentSignAt : T.Procedure -> T.Nucleus -> T.Regime -> Prop
  angularMomentumKnownAt : T.Nucleus -> T.AngularMomentum -> T.Regime -> Prop
  methodMeasuresAngularMomentumAt :
    T.Procedure -> T.Nucleus -> T.Regime -> Prop

  regionsOccurInOrderAt :
    T.Region -> T.Region -> T.Region -> T.Region -> T.Region ->
      T.Molecule -> T.Regime -> Prop
  controlledTransitionLocalizedToAt :
    T.Region -> T.Molecule -> T.Regime -> Prop
  uncontrolledWeakFieldTransitionsSpoilRefocusingAt :
    T.Molecule -> T.Regime -> Prop
  strongPathFieldSuppressesUncontrolledTransitionsAt :
    T.Field -> T.Molecule -> T.Regime -> Prop

  apparatusAlignedAt : T.Apparatus -> T.Regime -> Prop
  equalSeparateWeakeningCriterionSatisfiedAt :
    T.Field -> T.Field -> T.Apparatus -> T.Regime -> Prop
  baselineRefocusingEstablishedAt :
    T.Signal -> T.Apparatus -> T.Regime -> Prop
  fixedFrequencyFieldScanPerformedAt :
    T.Frequency -> T.Field -> T.Apparatus -> T.Regime -> Prop
  frequencyCalibrationPerformedAt :
    T.Calibration -> T.Frequency -> T.Regime -> Prop
  frequencyStableDuringCurveAt :
    T.Frequency -> T.Observation -> T.Regime -> Prop
  homogeneousFieldCalibrationPerformedAt :
    T.Calibration -> T.Field -> T.Regime -> Prop
  homogeneousFieldReproducibleAt : T.Field -> T.Regime -> Prop
  resonanceMinimumObservedAt :
    T.Observation -> T.Molecule -> T.Signal -> T.Regime -> Prop
  resonanceCurveRecordedAt :
    T.Curve -> T.Observation -> T.Signal -> T.Regime -> Prop
  observationHasFrequencyFieldRatioAt :
    T.Observation -> T.Ratio -> T.Regime -> Prop
  observationAcceptedAt : T.Observation -> T.Regime -> Prop

  frequencyFieldRatioConstantUnderVariationAt :
    T.Ratio -> T.Nucleus -> T.Regime -> Prop
  constantRatioIdentifiesNuclearReorientationAt :
    T.Ratio -> T.Nucleus -> T.Regime -> Prop
  constantRatioExcludesMolecularTransitionAt :
    T.Ratio -> T.Molecule -> T.Regime -> Prop
  sameNuclearRatioAcrossMoleculesAt :
    T.Observation -> T.Observation -> T.Ratio -> T.Nucleus ->
      T.Regime -> Prop
  abundanceAndIntensitySupportLi7AssignmentAt :
    T.Observation -> T.Nucleus -> T.Regime -> Prop
  definiteAssignmentRequiresTwoMoleculesAt : T.Nucleus -> T.Regime -> Prop
  observationAssignedToNucleusAt :
    T.Observation -> T.Nucleus -> T.Regime -> Prop
  gFactorFromRatioCalculatedAt :
    T.Ratio -> T.GFactor -> T.Nucleus -> T.Regime -> Prop
  spinKnownAt : T.Nucleus -> T.Spin -> T.Regime -> Prop
  momentFromGAndSpinCalculatedAt :
    T.GFactor -> T.Spin -> T.Moment -> T.Nucleus -> T.Regime -> Prop
  physicalMomentEstablishedAt :
    T.Nucleus -> T.Moment -> T.Regime -> Prop

  absoluteMomentUncertaintyEstablishedAt :
    T.Moment -> T.Uncertainty -> T.Regime -> Prop
  relativeMomentUncertaintyEstablishedAt :
    T.Moment -> T.Moment -> T.Uncertainty -> T.Regime -> Prop
  unmodeledBroadeningAssumedNotToShiftMinimumAsymmetricallyAt :
    T.Curve -> T.Regime -> Prop
  smallSymmetricWidthSupportsTentativeShiftAssessmentAt :
    T.Curve -> T.Uncertainty -> T.Uncertainty -> T.Regime -> Prop
  simpleModelDescribesDetailedLineShapeAt : T.Curve -> T.Regime -> Prop
  detailedLineShapeInteractionsDeferredAt : T.Curve -> T.Regime -> Prop

  directAndHyperfineRatiosComparedAt :
    T.Ratio -> T.Ratio -> T.Regime -> Prop
  lithiumRatioDiscrepancyObservedAt :
    T.Ratio -> T.Ratio -> T.Regime -> Prop
  physicalEffectProposedAt : T.Regime -> Prop
  experimentalErrorProposedAt : T.Regime -> Prop
  comparisonAlternativesDistinctAt : T.Regime -> Prop
  physicalEffectUniquelySelectedAt : T.Regime -> Prop
  experimentalErrorUniquelySelectedAt : T.Regime -> Prop
  furtherWorkRequiredAt : T.Regime -> Prop
  alphaParticleModelMoreSatisfactoryAt : T.Regime -> Prop
  modelImprovementKnownNonaccidentalAt : T.Regime -> Prop
  otherTheoryDifferencesWithinClaimedAccuracyAt : T.Regime -> Prop

  procedureMeasuresAt :
    T.Procedure -> T.Quantity -> T.Molecule -> T.Regime -> Prop
  apparatusImplementsAt : T.Apparatus -> T.Procedure -> T.Regime -> Prop
  apparatusAccessibleToAt : T.Agent -> T.Apparatus -> T.Regime -> Prop
  procedurePerformedByAt :
    T.Agent -> T.Procedure -> T.Molecule -> T.Regime -> Prop
  momentFormulaAdmissibleAt : T.Formula -> T.Regime -> Prop
  momentFormulaCalculatedAt :
    T.Formula -> T.Observation -> T.Moment -> T.Regime -> Prop

namespace MolecularBeamResonanceFramework

variable {T : RabiTypes}

open MeasureTheory

def selectedResonanceFormulaReadout
    (framework : MolecularBeamResonanceFramework T) :
    ResonanceFormulaReadout where
  staticFieldMagnitude :=
    framework.fieldMagnitudeValue framework.selectedHomogeneousFieldValue
  oscillatingFieldAmplitude :=
    framework.oscillatingFieldAmplitudeValue framework.oscillatingField
  angularMomentumMagnitude :=
    framework.angularMomentumMagnitudeValue framework.selectedAngularMomentum
  planckConstant := framework.planckConstantValue
  magneticMoment := abs (framework.signedMomentValueAt framework.li7Nucleus)
  signedMagneticMoment := framework.signedMomentValueAt framework.li7Nucleus
  larmorFrequency := framework.frequencyValue framework.larmorFrequency
  driveFrequency := framework.frequencyValue framework.driveFrequency
  interactionTime := framework.interactionTimeValue
  transitionProbability :=
    framework.probabilityValue framework.auxiliaryTransitionProbability

def Li7MagneticMultipletInterpretationAt (framework : MolecularBeamResonanceFramework T)
    (molecule : T.Molecule) (regime : T.Regime) : Prop :=
  framework.angularMomentumMagnitudeValue framework.selectedAngularMomentum = 3 / 2 ∧
    framework.spinValue framework.li7Spin = 3 / 2 ∧
      framework.initialMagneticState = framework.li7MagneticSublevelState framework.selectedLi7InitialSublevel ∧
        framework.finalMagneticState = framework.li7MagneticSublevelState framework.selectedLi7FinalSublevel ∧
          framework.selectedLi7InitialSublevel ≠ framework.selectedLi7FinalSublevel ∧
            ∀ level, framework.magneticProjectionValueAt (framework.li7MagneticSublevelState level) molecule regime =
              MagneticSublevels.magneticProjection 3 (framework.signedMomentValueAt framework.li7Nucleus) level

noncomputable def li7TransitionProbability (framework : MolecularBeamResonanceFramework T)
    (initial final : MagneticSublevels.Sublevel 3) : Real :=
  MagneticSublevels.fromAuxiliaryProbability 3
    (framework.probabilityValue framework.auxiliaryTransitionProbability) initial final

/-- The source higher-spin calculation now has actual magnetic sublevels,
moment projections, and a selected entry of the reconstructed Majorana kernel.
It does not identify this entry with the auxiliary spin-half probability. -/
def higherSpinTransitionCalculatedAt (framework : MolecularBeamResonanceFramework T)
    (spin : T.Spin) (field : T.Field) (frequency : T.Frequency)
    (molecule : T.Molecule) (regime : T.Regime) : Prop :=
  spin = framework.li7Spin ∧ field = framework.oscillatingField ∧ frequency = framework.driveFrequency ∧
    framework.Li7MagneticMultipletInterpretationAt molecule regime ∧
      framework.probabilityValue framework.transitionProbability =
        framework.li7TransitionProbability framework.selectedLi7InitialSublevel framework.selectedLi7FinalSublevel

def BeamProjectionInterpretationAt (framework : MolecularBeamResonanceFramework T)
    (initial final : T.State) (molecule : T.Molecule) (regime : T.Regime) : Prop :=
  framework.Li7MagneticMultipletInterpretationAt molecule regime ∧
    (framework.beamReadoutDataAt molecule regime).signedMoment = framework.signedMomentValueAt framework.li7Nucleus ∧
      initial = framework.initialMagneticState ∧ final = framework.finalMagneticState

noncomputable def beamAuxiliaryReadoutAt (framework : MolecularBeamResonanceFramework T)
    (molecule : T.Molecule) (regime : T.Regime) (speed : Real) : ResonanceFormulaReadout :=
  { framework.selectedResonanceFormulaReadout.spinHalfReference with
    interactionTime := framework.beamInteractionLengthValueAt molecule regime / speed
    transitionProbability := (framework.beamReadoutDataAt molecule regime).auxiliaryProbability speed }

/-- The same field history and interaction length set the auxiliary pulse at
each populated speed. The full target matrix is computed in MultipletBeam. -/
def BeamTransitionProbabilityInterpretationAt (framework : MolecularBeamResonanceFramework T)
    (molecule : T.Molecule) (regime : T.Regime) : Prop :=
  0 < framework.beamInteractionLengthValueAt molecule regime ∧
    ∀ᵐ speed ∂(framework.beamReadoutDataAt molecule regime).sourceMeasure,
      (framework.beamAuxiliaryReadoutAt molecule regime speed).EquationOneLarmorFrequencyAt ∧
        (framework.beamAuxiliaryReadoutAt molecule regime speed).EquationTwoWeakOscillatingTransitionAt ∧
          ∀ initial final,
            framework.calculatedProbabilityRepresentsTransitionAt
              (framework.beamTransitionProbabilityAt molecule regime speed initial final)
              (framework.li7MagneticSublevelState initial) (framework.li7MagneticSublevelState final)
              molecule regime ∧
            framework.probabilityValue (framework.beamTransitionProbabilityAt molecule regime speed initial final) =
              (framework.beamReadoutDataAt molecule regime).transition speed initial final

theorem the_velocity_resolved_source_formula_normalizes_the_actual_target_matrix
    (framework : MolecularBeamResonanceFramework T) (molecule : T.Molecule) (regime : T.Regime)
    (formula : framework.BeamTransitionProbabilityInterpretationAt molecule regime) :
    (framework.beamReadoutDataAt molecule regime).NormalizedTransitionsAt := by
  filter_upwards [formula.2] with speed calculated
  have bounds := (framework.beamAuxiliaryReadoutAt molecule regime speed)
    |>.equation_two_derives_admissible_transition_probability calculated.2.1
  exact MagneticSublevels.the_three_source_nuclear_spins_have_normalized_transition_rows 3
    (by simp [MagneticSublevels.SourceNuclearSpinAt])
    ((framework.beamReadoutDataAt molecule regime).auxiliaryProbability speed) bounds.2.1 bounds.2.2

def firstGradientDeflectsByProjectionAt (framework : MolecularBeamResonanceFramework T)
    (field : T.Field) (molecule : T.Molecule) (region : T.Region) (regime : T.Regime) : Prop :=
  field = framework.firstGradientField ∧ region = framework.firstDeflectionRegion ∧
    (framework.beamReadoutDataAt molecule regime).PhysicalAt

def oppositeGradientFieldsMatchedForRefocusingAt (framework : MolecularBeamResonanceFramework T)
    (first second : T.Field) (molecule : T.Molecule) (regime : T.Regime) : Prop :=
  first = framework.firstGradientField ∧ second = framework.secondGradientField ∧
    (framework.beamReadoutDataAt molecule regime).apparatus.MatchedGradientGeometryAt

def unchangedProjectionRefocusesAt (framework : MolecularBeamResonanceFramework T)
    (initial : T.State) (molecule : T.Molecule) (first second : T.Field)
    (signal : T.Signal) (regime : T.Regime) : Prop :=
  initial = framework.initialMagneticState ∧ first = framework.firstGradientField ∧
    second = framework.secondGradientField ∧
      framework.meanSignalValueAt signal molecule regime =
        (framework.beamReadoutDataAt molecule regime).baselineSignal ∧
      (∀ᵐ speed ∂(framework.beamReadoutDataAt molecule regime).sourceMeasure, ∀ level,
        ((framework.beamReadoutDataAt molecule regime).apparatus.atDetector
          ((framework.beamReadoutDataAt molecule regime).ray speed level level)).position = 0)

def refocusingPreservesVelocityDistributionAt (framework : MolecularBeamResonanceFramework T)
    (molecule : T.Molecule) (first second : T.Field) (regime : T.Regime) : Prop :=
  first = framework.firstGradientField ∧ second = framework.secondGradientField ∧
    (framework.beamReadoutDataAt molecule regime).BaselineVelocityLawPreservedAt

def transitionChangesMagneticProjectionAt (framework : MolecularBeamResonanceFramework T)
    (initial final : T.State) (molecule : T.Molecule) (regime : T.Regime) : Prop :=
  framework.BeamProjectionInterpretationAt initial final molecule regime ∧
    framework.magneticProjectionValueAt initial molecule regime ≠
      framework.magneticProjectionValueAt final molecule regime

/-- Failure of exact point refocusing is distinct from exclusion by a finite
detector aperture; the latter enters the measured rejected-transition weight. -/
def changedProjectionFailsRefocusingAt (framework : MolecularBeamResonanceFramework T)
    (initial final : T.State) (molecule : T.Molecule) (second : T.Field)
    (regime : T.Regime) : Prop :=
  second = framework.secondGradientField ∧
    framework.BeamProjectionInterpretationAt initial final molecule regime ∧
      (∀ᵐ speed ∂(framework.beamReadoutDataAt molecule regime).sourceMeasure,
        ((framework.beamReadoutDataAt molecule regime).apparatus.atDetector
          ((framework.beamReadoutDataAt molecule regime).ray speed
            framework.selectedLi7InitialSublevel framework.selectedLi7FinalSublevel)).position ≠ 0)

def failedRefocusingLowersDetectorSignalAt (framework : MolecularBeamResonanceFramework T)
    (molecule : T.Molecule) (baseline driven : T.Signal) (regime : T.Regime) : Prop :=
  framework.meanSignalValueAt baseline molecule regime =
      (framework.beamReadoutDataAt molecule regime).baselineSignal ∧
    framework.meanSignalValueAt driven molecule regime =
      (framework.beamReadoutDataAt molecule regime).drivenSignal ∧
    framework.meanSignalValueAt driven molecule regime < framework.meanSignalValueAt baseline molecule regime

/-- A lower calibrated mean requires some populated off-diagonal transition,
not a uniquely identified pair. Finite readings and a field-scan minimum
remain separate observational inputs. -/
def detectorMinimumIndicatesSomeMultipletTransitionAt (framework : MolecularBeamResonanceFramework T)
    (signal : T.Signal) (molecule : T.Molecule)
    (regime : T.Regime) : Prop :=
  framework.meanSignalValueAt signal molecule regime =
      (framework.beamReadoutDataAt molecule regime).drivenSignal ∧
    framework.BeamTransitionProbabilityInterpretationAt molecule regime ∧
    ¬(∀ᵐ speed ∂(framework.beamReadoutDataAt molecule regime).sourceMeasure,
      (framework.beamReadoutDataAt molecule regime).PopulatedReorientationAbsentAt speed)

/-! ## Foundation adapters -/

def toOperationalAccessContext
    (framework : MolecularBeamResonanceFramework T) :
    OperationalAccessContext
      T.Molecule T.Quantity T.Procedure T.Apparatus T.Agent T.Regime where
  procedureMeasures := framework.procedureMeasuresAt
  apparatusImplements := framework.apparatusImplementsAt
  accessibleTo := framework.apparatusAccessibleToAt

def toMeasurementPerformanceContext
    (framework : MolecularBeamResonanceFramework T) :
    MeasurementPerformanceContext
      T.Molecule T.Quantity T.Procedure T.Agent T.Regime where
  procedureMeasures := framework.procedureMeasuresAt
  procedurePerformedBy := framework.procedurePerformedByAt

def OperationalMeasurementSetup
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.procedureMeasuresAt
      framework.resonanceProcedure framework.li7MomentQuantity
        framework.liClMolecule framework.selectedRegime ∧
    framework.apparatusImplementsAt
        framework.resonanceApparatus framework.resonanceProcedure
          framework.selectedRegime ∧
      framework.apparatusAccessibleToAt
          framework.selectedAgent framework.resonanceApparatus
            framework.selectedRegime ∧
        framework.procedurePerformedByAt
          framework.selectedAgent framework.resonanceProcedure
            framework.liClMolecule framework.selectedRegime

def Li7MomentOperationallyAccessible
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.toOperationalAccessContext.OperationallyAccessible
    framework.selectedAgent framework.li7MomentQuantity
      framework.liClMolecule framework.selectedRegime

def Li7MomentMeasurementPerformed
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.toMeasurementPerformanceContext.MeasurementPerformedAt
    framework.selectedAgent framework.li7MomentQuantity
      framework.liClMolecule framework.selectedRegime

theorem li7_moment_operational_access_exposes_foundation_relation
    (framework : MolecularBeamResonanceFramework T)
    (access : framework.Li7MomentOperationallyAccessible) :
    framework.toOperationalAccessContext.OperationallyAccessible
      framework.selectedAgent framework.li7MomentQuantity
        framework.liClMolecule framework.selectedRegime :=
  access

theorem apparatus_and_performance_realize_operational_measurement
    (framework : MolecularBeamResonanceFramework T)
    (setup : framework.OperationalMeasurementSetup) :
    framework.Li7MomentOperationallyAccessible ∧
      framework.Li7MomentMeasurementPerformed := by
  constructor
  · exact
      ⟨framework.resonanceProcedure, framework.resonanceApparatus,
        setup.1, setup.2.1, setup.2.2.1⟩
  · exact
      ⟨framework.resonanceProcedure, setup.1, setup.2.2.2⟩

def toMomentRepresentationContext
    (framework : MolecularBeamResonanceFramework T) :
    QuantityRepresentationContext
      T.Molecule T.Nucleus T.Observation T.Quantity T.Formula T.Moment
        T.Moment T.Regime where
  physicallyHasValueAt := fun quantity nucleus molecule moment regime =>
    quantity = framework.li7MomentQuantity ∧
      nucleus = framework.li7Nucleus ∧
        molecule = framework.liClMolecule ∧
          framework.physicalMomentEstablishedAt nucleus moment regime
  mathematicalStateAdmissibleAt := fun observation regime =>
    observation = framework.li7PrimaryObservation ∧
      framework.observationAcceptedAt observation regime
  mathematicalQuantityAdmissibleAt := fun formula regime =>
    formula = framework.li7MomentFormula ∧
      framework.momentFormulaAdmissibleAt formula regime
  representsStateAt := fun observation nucleus molecule regime =>
    observation = framework.li7PrimaryObservation ∧
      nucleus = framework.li7Nucleus ∧
        molecule = framework.liClMolecule ∧
          framework.observationAssignedToNucleusAt observation nucleus regime
  representsQuantityAt := fun formula quantity molecule regime =>
    formula = framework.li7MomentFormula ∧
      quantity = framework.li7MomentQuantity ∧
        molecule = framework.liClMolecule ∧
          framework.momentFormulaAdmissibleAt formula regime
  assignsValueAt := fun formula observation moment regime =>
    formula = framework.li7MomentFormula ∧
      observation = framework.li7PrimaryObservation ∧
        moment = framework.li7Moment ∧
          framework.momentFormulaCalculatedAt formula observation moment regime
  representsValueAt := fun mathematicalValue physicalValue _ _ _ =>
    mathematicalValue = physicalValue

def Li7MomentFormulaFaithful
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.toMomentRepresentationContext.FaithfullyRepresentsAt
    framework.li7MomentFormula framework.li7MomentQuantity
      framework.liClMolecule framework.selectedRegime

def Li7MomentFormulaValueBearing
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.toMomentRepresentationContext.ValueBearingRepresentationAt
    framework.li7MomentFormula framework.li7MomentQuantity
      framework.liClMolecule framework.selectedRegime

def toOperationalValueContext
    (framework : MolecularBeamResonanceFramework T) :
    OperationalValueContext
      T.Molecule T.Nucleus T.Observation T.Quantity T.Formula T.Moment
        T.Moment T.Procedure T.Apparatus T.Agent T.Regime where
  quantityRepresentation := framework.toMomentRepresentationContext
  measurementAccess := framework.toOperationalAccessContext
  measurementPerformance := framework.toMeasurementPerformanceContext
  procedureRecordsMathematicalStateAt :=
    fun procedure observation molecule regime =>
      procedure = framework.resonanceProcedure ∧
        observation = framework.li7PrimaryObservation ∧
          molecule = framework.liClMolecule ∧
            regime = framework.selectedRegime ∧
              framework.resonanceMinimumObservedAt
                observation molecule framework.resonanceMinimumSignal regime

def RecordedLi7MomentEstimate
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.toOperationalValueContext.RecordedMeasurementAssignmentAt
    framework.selectedAgent framework.li7PrimaryObservation
      framework.li7Nucleus framework.li7MomentFormula
        framework.li7MomentQuantity framework.li7Moment framework.li7Moment
          framework.liClMolecule framework.selectedRegime

theorem recorded_li7_moment_iff_shared_assignment
    (framework : MolecularBeamResonanceFramework T) :
    framework.RecordedLi7MomentEstimate ↔
      framework.toOperationalValueContext.RecordedMeasurementAssignmentAt
        framework.selectedAgent framework.li7PrimaryObservation
          framework.li7Nucleus framework.li7MomentFormula
            framework.li7MomentQuantity framework.li7Moment
              framework.li7Moment framework.liClMolecule
                framework.selectedRegime :=
  Iff.rfl

/-- The uncertain moment-extraction route does not supply this exact
assignment-soundness premise. It must be justified independently. -/
theorem recorded_li7_estimate_and_faithfulness_establish_exact_value
    (framework : MolecularBeamResonanceFramework T)
    (recorded : framework.RecordedLi7MomentEstimate)
    (faithful : framework.Li7MomentFormulaFaithful) :
    framework.toOperationalValueContext.OperationallyEstablishedValueAt
      framework.selectedAgent framework.li7PrimaryObservation framework.li7Nucleus
        framework.li7MomentFormula framework.li7MomentQuantity framework.li7Moment
          framework.li7Moment framework.liClMolecule framework.selectedRegime :=
  faithful_recorded_measurement_establishes_operational_value
    framework.toOperationalValueContext framework.selectedAgent framework.li7PrimaryObservation
      framework.li7Nucleus framework.li7MomentFormula framework.li7MomentQuantity
        framework.li7Moment framework.li7Moment framework.liClMolecule
          framework.selectedRegime recorded faithful

theorem calibrated_li7_formula_faithfully_represents_physical_moment
    (framework : MolecularBeamResonanceFramework T)
    (observationAccepted : framework.observationAcceptedAt
      framework.li7PrimaryObservation framework.selectedRegime)
    (observationAssigned : framework.observationAssignedToNucleusAt
      framework.li7PrimaryObservation framework.li7Nucleus
        framework.selectedRegime)
    (formulaAdmissible : framework.momentFormulaAdmissibleAt
      framework.li7MomentFormula framework.selectedRegime)
    (formulaCalculated : framework.momentFormulaCalculatedAt
      framework.li7MomentFormula framework.li7PrimaryObservation
        framework.li7Moment framework.selectedRegime)
    (physicalMoment : framework.physicalMomentEstablishedAt
      framework.li7Nucleus framework.li7Moment framework.selectedRegime) :
    framework.toMomentRepresentationContext.FaithfullyRepresentsAt
      framework.li7MomentFormula framework.li7MomentQuantity
        framework.liClMolecule framework.selectedRegime := by
  constructor
  · exact
      ⟨framework.li7PrimaryObservation, framework.li7Nucleus,
        framework.li7Moment, framework.li7Moment,
        ⟨⟨⟨rfl, observationAccepted⟩, ⟨rfl, formulaAdmissible⟩,
            ⟨rfl, rfl, rfl, observationAssigned⟩,
              ⟨rfl, rfl, rfl, formulaAdmissible⟩⟩,
          ⟨rfl, rfl, rfl, formulaCalculated⟩, rfl⟩⟩
  · rintro mathematicalState physicalState mathematicalValue physicalValue
      ⟨setup, assignment, valueRepresentation⟩
    rcases setup.2.2.1 with stateRepresentation
    rcases stateRepresentation with
      ⟨stateEq, physicalStateEq, _moleculeEq, _assigned⟩
    rcases assignment with
      ⟨_formulaEq, assignedStateEq, mathematicalValueEq, _calculated⟩
    subst mathematicalState
    subst physicalState
    simp only at assignedStateEq
    subst mathematicalValue
    subst physicalValue
    exact ⟨rfl, rfl, rfl, physicalMoment⟩

def toAlternativeSelectionStatusContext
    (framework : MolecularBeamResonanceFramework T) :
    AlternativeSelectionStatusContext RabiAlternative T.Regime where
  proposedAt
    | .physicalEffect, regime => framework.physicalEffectProposedAt regime
    | .experimentalError, regime => framework.experimentalErrorProposedAt regime
  alternativesDistinctAt := fun left right regime =>
    left ≠ right ∧ framework.comparisonAlternativesDistinctAt regime
  uniquelySelectedAt
    | .physicalEffect, regime =>
        framework.physicalEffectUniquelySelectedAt regime
    | .experimentalError, regime =>
        framework.experimentalErrorUniquelySelectedAt regime

def LithiumDiscrepancyOpenAlternatives
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.toAlternativeSelectionStatusContext.OpenAlternativePairAt
    .physicalEffect .experimentalError framework.selectedRegime

theorem lithium_discrepancy_open_alternatives_expose_foundation_status
    (framework : MolecularBeamResonanceFramework T)
    (openAlternatives : framework.LithiumDiscrepancyOpenAlternatives) :
    framework.toAlternativeSelectionStatusContext.OpenAlternativePairAt
      .physicalEffect .experimentalError framework.selectedRegime :=
  openAlternatives

/-! ## Resonant transition dynamics -/

def ResonanceDynamicsSetup
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.statesDistinctAt
      framework.initialMagneticState framework.finalMagneticState
        framework.selectedRegime ∧
    framework.moleculeCarriesNucleusAt
        framework.liClMolecule framework.li7Nucleus framework.selectedRegime ∧
      framework.angularMomentumAndMomentPresentAt
          framework.liClMolecule framework.li7Nucleus
            framework.selectedAngularMomentum framework.selectedRegime ∧
        framework.homogeneousFieldAppliedAt
            framework.homogeneousField framework.selectedHomogeneousFieldValue
              framework.resonanceRegion framework.liClMolecule
                framework.selectedRegime ∧
          framework.oscillatingFieldAppliedPerpendicularAt
              framework.oscillatingField framework.homogeneousField
                framework.resonanceRegion framework.liClMolecule
                  framework.selectedRegime ∧
            framework.oscillatingFieldWeakRelativeToAt
              framework.oscillatingField framework.homogeneousField
                framework.liClMolecule framework.selectedRegime


/--
The selected real-valued readout retains Rabi et al.'s printed equations (1)
and (2), rather than treating their Larmor and transition outputs as names.
-/
def EquationsOneAndTwoResonanceFormulaAt
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  let readout := framework.selectedResonanceFormulaReadout
  readout.EquationOneLarmorFrequencyAt ∧
    readout.EquationTwoWeakOscillatingTransitionAt

def NormalizedAuxiliaryAndLi7TransitionsAt
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.selectedResonanceFormulaReadout.selectedTransitionOutcomeReadout.NormalizedOutcomeProbabilitiesAt ∧
    (∀ initial, ∑ final, framework.li7TransitionProbability initial final = 1) ∧
      ∀ initial final, 0 ≤ framework.li7TransitionProbability initial final ∧
        framework.li7TransitionProbability initial final ≤ 1

theorem the_source_formula_normalizes_the_auxiliary_and_li7_transition_matrix
    (framework : MolecularBeamResonanceFramework T)
    (formula : framework.EquationsOneAndTwoResonanceFormulaAt) :
    framework.NormalizedAuxiliaryAndLi7TransitionsAt := by
  have bounds := framework.selectedResonanceFormulaReadout
    |>.equation_two_derives_admissible_transition_probability formula.2
  refine ⟨framework.selectedResonanceFormulaReadout.equation_two_realizes_normalized_transition_outcomes formula.2,
    ?_, ?_⟩
  · exact MagneticSublevels.the_three_source_nuclear_spins_have_normalized_transition_rows 3
      (by simp [MagneticSublevels.SourceNuclearSpinAt])
      (framework.probabilityValue framework.auxiliaryTransitionProbability) bounds.2.1 bounds.2.2
  · exact MagneticSublevels.the_three_source_nuclear_spins_have_bounded_transition_probabilities 3
      (by simp [MagneticSublevels.SourceNuclearSpinAt])
      (framework.probabilityValue framework.auxiliaryTransitionProbability) bounds.2.1 bounds.2.2

/-- The actual measured source formula admits an opposite-sign physical moment. -/
def OscillatingSignedMomentAmbiguityAt
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  ∃ opposite : ResonanceFormulaReadout,
    opposite.EquationOneLarmorFrequencyAt ∧
      opposite.EquationTwoWeakOscillatingTransitionAt ∧
        (framework.selectedResonanceFormulaReadout
          |>.PureOscillatingObservationsAgreeAt opposite) ∧
          opposite.signedMagneticMoment =
              -framework.selectedResonanceFormulaReadout.signedMagneticMoment ∧
            opposite.signedMagneticMoment ≠
              framework.selectedResonanceFormulaReadout.signedMagneticMoment

theorem resonance_formula_derives_opposite_signed_moment_ambiguity
    (framework : MolecularBeamResonanceFramework T)
    (formula : framework.EquationsOneAndTwoResonanceFormulaAt) :
    framework.OscillatingSignedMomentAmbiguityAt :=
  framework.selectedResonanceFormulaReadout
    |>.oscillating_source_formula_admits_opposite_signed_moment
      formula.1 formula.2

def ResonanceDynamicsOutput
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.larmorRelationCalculatedAt
      framework.li7Nucleus framework.selectedAngularMomentum
        framework.selectedHomogeneousFieldValue framework.larmorFrequency
          framework.selectedRegime ∧
    framework.rotatingFieldTransitionCalculatedAt
        framework.initialMagneticState framework.finalMagneticState
          framework.oscillatingField framework.driveFrequency
            framework.transitionProbability framework.liClMolecule
              framework.selectedRegime ∧
      framework.weakOscillatingTransitionCalculatedAt
          framework.initialMagneticState framework.finalMagneticState
            framework.oscillatingField framework.driveFrequency
              framework.transitionProbability framework.liClMolecule
                framework.selectedRegime ∧
        framework.calculatedProbabilityRepresentsTransitionAt
            framework.transitionProbability framework.initialMagneticState
              framework.finalMagneticState framework.liClMolecule
                framework.selectedRegime ∧
          framework.higherSpinTransitionCalculatedAt
              framework.li7Spin framework.oscillatingField
                framework.driveFrequency framework.liClMolecule
                  framework.selectedRegime ∧
            framework.onResonanceReorientationCumulativeAt
                framework.driveFrequency framework.larmorFrequency
                  framework.liClMolecule framework.selectedRegime ∧
              framework.offResonanceNetReorientationSmallAt
                  framework.driveFrequency framework.larmorFrequency
                    framework.liClMolecule framework.selectedRegime ∧
                framework.oscillatingFieldDecomposesIntoCounterRotatingComponentsAt
                    framework.oscillatingField framework.liClMolecule
                      framework.selectedRegime ∧
                  framework.pureOscillatingFieldIsSignInsensitiveAt
                    framework.oscillatingField framework.li7Nucleus
                      framework.selectedRegime ∧
                    framework.EquationsOneAndTwoResonanceFormulaAt

def ResonanceDynamicsCalculation
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.ResonanceDynamicsSetup -> framework.ResonanceDynamicsOutput

def EstablishedResonanceDynamics
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.ResonanceDynamicsSetup ∧
    framework.ResonanceDynamicsOutput ∧
      framework.ResonanceDynamicsCalculation

theorem larmor_and_transition_calculations_establish_resonance_dynamics
    (framework : MolecularBeamResonanceFramework T)
    (setup : framework.ResonanceDynamicsSetup)
    (calculation : framework.ResonanceDynamicsCalculation) :
    framework.EstablishedResonanceDynamics :=
  ⟨setup, calculation setup, calculation⟩

theorem resonance_dynamics_calculation_retains_equations_one_and_two
    (framework : MolecularBeamResonanceFramework T)
    (setup : framework.ResonanceDynamicsSetup)
    (calculation : framework.ResonanceDynamicsCalculation) :
    framework.EquationsOneAndTwoResonanceFormulaAt := by
  rcases calculation setup with
    ⟨_larmor, _rotating, _weakOscillating, _representation,
      _higherSpin, _resonant, _offResonance, _decomposition,
        _signInsensitive, formulas⟩
  exact formulas

theorem established_resonance_dynamics_realizes_normalized_transition_outcomes
    (framework : MolecularBeamResonanceFramework T)
    (dynamics : framework.EstablishedResonanceDynamics) :
    framework.selectedResonanceFormulaReadout.selectedTransitionOutcomeReadout
      |>.NormalizedOutcomeProbabilitiesAt := by
  have formulas :=
    framework.resonance_dynamics_calculation_retains_equations_one_and_two
      dynamics.1 dynamics.2.2
  exact
    framework.selectedResonanceFormulaReadout
      |>.equation_two_realizes_normalized_transition_outcomes formulas.2

/-- The certified source dynamics retains the normalized complex pulse
behind the printed weak-field probability, without an exact-laboratory claim. -/
theorem established_resonance_dynamics_realizes_actual_coherent_pulse
    (framework : MolecularBeamResonanceFramework T)
    (dynamics : framework.EstablishedResonanceDynamics) :
    CoherentTwoState.NonvacuousCoherentTransitionAt
      framework.selectedResonanceFormulaReadout.printedPulseMatrix
      CoherentTwoState.lowerState
      (framework.selectedResonanceFormulaReadout.printedPulseMatrix.mulVec
        CoherentTwoState.lowerState)
      framework.selectedResonanceFormulaReadout.transitionProbability :=
  framework.selectedResonanceFormulaReadout.equation_two_realizes_actual_coherent_pulse
    (framework.resonance_dynamics_calculation_retains_equations_one_and_two
      dynamics.1 dynamics.2.2).2

/-- Exact dynamics for the auxiliary spin-one-half corotating field do not
upgrade the printed weak-oscillating-field calculation to exact dynamics. -/
theorem established_resonance_dynamics_retains_the_corotating_auxiliary_boundary
    (framework : MolecularBeamResonanceFramework T)
    (dynamics : framework.EstablishedResonanceDynamics) :
    let auxiliary := framework.selectedResonanceFormulaReadout.spinHalfReference
    (CoherentTwoState.SolvesTimeDependentSchrodingerAt auxiliary.corotatingLaboratoryGeneratorAt
        (auxiliary.physicalCorotatingHistoryFrom 0 CoherentTwoState.lowerState) ∧
      ∀ time, CoherentTwoState.NormalizedAt
        (auxiliary.physicalCorotatingHistoryFrom 0 CoherentTwoState.lowerState time)) ∧
    ¬CoherentTwoState.SolvesTimeDependentSchrodingerAt auxiliary.oscillatingLaboratoryGeneratorAt
      (auxiliary.physicalCorotatingHistoryFrom 0 CoherentTwoState.lowerState) := by
  have formulas := framework.resonance_dynamics_calculation_retains_equations_one_and_two
    dynamics.1 dynamics.2.2
  exact framework.selectedResonanceFormulaReadout.spinHalfReference
    |>.exact_corotating_history_is_not_the_full_oscillating_history
      (framework.selectedResonanceFormulaReadout
        |>.a_physical_target_supplies_a_physical_spin_half_reference formulas.2.1)

theorem established_resonance_dynamics_uses_the_auxiliary_spin_half_system
    (framework : MolecularBeamResonanceFramework T) (dynamics : framework.EstablishedResonanceDynamics) :
    framework.selectedResonanceFormulaReadout.spinHalfReference.EquationOneLarmorFrequencyAt ∧
      framework.selectedResonanceFormulaReadout.spinHalfReference.EquationTwoWeakOscillatingTransitionAt ∧
        framework.selectedResonanceFormulaReadout.spinHalfReference.angularMomentumMagnitude = 1 / 2 ∧
          framework.selectedResonanceFormulaReadout.spinHalfReference.transitionProbability =
            framework.probabilityValue framework.auxiliaryTransitionProbability := by
  have formulas := framework.resonance_dynamics_calculation_retains_equations_one_and_two dynamics.1 dynamics.2.2
  have auxiliary := framework.selectedResonanceFormulaReadout
    |>.the_target_parameter_formula_is_a_spin_half_auxiliary_calculation formulas.2
  exact ⟨framework.selectedResonanceFormulaReadout.the_spin_half_reference_has_the_same_larmor_frequency formulas.1,
    auxiliary.1, auxiliary.2.1, auxiliary.2.2⟩

theorem established_resonance_dynamics_has_the_actual_li7_transition_matrix
    (framework : MolecularBeamResonanceFramework T) (dynamics : framework.EstablishedResonanceDynamics) :
    framework.probabilityValue framework.transitionProbability =
        framework.li7TransitionProbability framework.selectedLi7InitialSublevel framework.selectedLi7FinalSublevel ∧
      (∀ initial, ∑ final, framework.li7TransitionProbability initial final = 1) ∧
        ∀ initial final, 0 ≤ framework.li7TransitionProbability initial final ∧
          framework.li7TransitionProbability initial final ≤ 1 := by
  rcases dynamics.2.1 with ⟨_larmor, _rotating, _weak, _representation,
    higherSpin, _resonance, _detuned, _decomposition, _sign, formulas⟩
  have bounds := framework.selectedResonanceFormulaReadout
    |>.equation_two_derives_admissible_transition_probability formulas.2
  refine ⟨higherSpin.2.2.2.2, ?_, ?_⟩
  · exact MagneticSublevels.the_three_source_nuclear_spins_have_normalized_transition_rows
      3 (by simp [MagneticSublevels.SourceNuclearSpinAt])
      (framework.probabilityValue framework.auxiliaryTransitionProbability) bounds.2.1 bounds.2.2
  · exact MagneticSublevels.the_three_source_nuclear_spins_have_bounded_transition_probabilities
      3 (by simp [MagneticSublevels.SourceNuclearSpinAt])
      (framework.probabilityValue framework.auxiliaryTransitionProbability) bounds.2.1 bounds.2.2

theorem established_resonance_dynamics_retains_actual_magnetic_projections
    (framework : MolecularBeamResonanceFramework T) (dynamics : framework.EstablishedResonanceDynamics) :
    framework.Li7MagneticMultipletInterpretationAt framework.liClMolecule framework.selectedRegime := by
  rcases dynamics.2.1 with ⟨_larmor, _rotating, _weak, _representation,
    higherSpin, _resonance, _detuned, _decomposition, _sign, _formulas⟩
  exact higherSpin.2.2.2.1

/-! ## Gradient refocusing and detector readout -/

/--
The raw apparatus conditions downstream of the driven transition. They do not
contain an established dynamics or detector result.
-/
def BeamReadoutConditions
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.regionsOccurInOrderAt
      framework.sourceRegion framework.firstDeflectionRegion
        framework.resonanceRegion framework.secondDeflectionRegion
          framework.detectorRegion framework.liClMolecule
            framework.selectedRegime ∧
    framework.firstGradientDeflectsByProjectionAt
        framework.firstGradientField framework.liClMolecule
          framework.firstDeflectionRegion framework.selectedRegime ∧
      framework.oppositeGradientFieldsMatchedForRefocusingAt
          framework.firstGradientField framework.secondGradientField
            framework.liClMolecule framework.selectedRegime ∧
        framework.strongPathFieldSuppressesUncontrolledTransitionsAt
          framework.homogeneousField framework.liClMolecule
            framework.selectedRegime

def BeamReadoutSetup
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.EstablishedResonanceDynamics ∧
    framework.regionsOccurInOrderAt
        framework.sourceRegion framework.firstDeflectionRegion
          framework.resonanceRegion framework.secondDeflectionRegion
            framework.detectorRegion framework.liClMolecule
              framework.selectedRegime ∧
      framework.firstGradientDeflectsByProjectionAt
          framework.firstGradientField framework.liClMolecule
            framework.firstDeflectionRegion framework.selectedRegime ∧
        framework.oppositeGradientFieldsMatchedForRefocusingAt
          framework.firstGradientField framework.secondGradientField
            framework.liClMolecule framework.selectedRegime ∧
          framework.strongPathFieldSuppressesUncontrolledTransitionsAt
            framework.homogeneousField framework.liClMolecule
              framework.selectedRegime

def MolecularBeamForceSetup (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.molecularBeamReadoutRepresentsAt framework.liClMolecule framework.selectedRegime
      (framework.molecularBeamReadoutAt framework.liClMolecule framework.selectedRegime) ∧
    (framework.molecularBeamReadoutAt framework.liClMolecule framework.selectedRegime).SecularForceSetupAt

def MolecularBeamForceCalculation (framework : MolecularBeamResonanceFramework T) : Prop :=
  (framework.molecularBeamReadoutAt framework.liClMolecule framework.selectedRegime).ForceCalculationAt ∧
    (framework.molecularBeamReadoutAt framework.liClMolecule framework.selectedRegime).JointReadoutCalculationAt

def EstablishedMolecularBeamReduction (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.MolecularBeamForceSetup ∧ framework.MolecularBeamForceCalculation ∧
    (framework.molecularBeamReadoutAt framework.liClMolecule framework.selectedRegime).baselineSignal =
      (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).baselineSignal ∧
    (framework.molecularBeamReadoutAt framework.liClMolecule framework.selectedRegime).drivenSignal =
      (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).drivenSignal ∧
    Integrable (framework.molecularBeamReadoutAt framework.liClMolecule framework.selectedRegime).baselineDensity
      (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).sourceMeasure ∧
    Integrable (framework.molecularBeamReadoutAt framework.liClMolecule framework.selectedRegime).drivenDensity
      (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).sourceMeasure ∧
    (∀ᵐ speed ∂(framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).sourceMeasure,
      (framework.molecularBeamReadoutAt framework.liClMolecule framework.selectedRegime).ConditionalExpectationsDefinedAt speed)

theorem molecular_force_and_joint_calculations_establish_the_actual_detector_reduction
    (framework : MolecularBeamResonanceFramework T) (setup : framework.BeamReadoutSetup)
    (domain : (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).IntegralDomainAt)
    (molecularSetup : framework.MolecularBeamForceSetup)
    (calculation : framework.MolecularBeamForceCalculation) :
    framework.EstablishedMolecularBeamReduction := by
  let data := framework.molecularBeamReadoutAt framework.liClMolecule framework.selectedRegime
  have signals := data.the_spectator_resolved_beam_has_the_derived_nuclear_only_mean_signals
    setup.2.2.1.2.2 setup.2.2.2.1.2.2 molecularSetup.2 calculation.1 calculation.2
  have defined := data.the_molecular_baseline_and_driven_integrals_have_actual_integration_domains
    setup.2.2.1.2.2 setup.2.2.2.1.2.2 molecularSetup.2 calculation.1 calculation.2 domain
  exact ⟨molecularSetup, calculation, signals.1, signals.2, defined⟩

def BeamReadoutOutput
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.unchangedProjectionRefocusesAt
      framework.initialMagneticState framework.liClMolecule
        framework.firstGradientField framework.secondGradientField
          framework.refocusedSignal framework.selectedRegime ∧
    framework.refocusingPreservesVelocityDistributionAt
        framework.liClMolecule framework.firstGradientField
          framework.secondGradientField framework.selectedRegime ∧
      framework.controlledTransitionLocalizedToAt
          framework.resonanceRegion framework.liClMolecule
            framework.selectedRegime ∧
        framework.transitionChangesMagneticProjectionAt
            framework.initialMagneticState framework.finalMagneticState
              framework.liClMolecule framework.selectedRegime ∧
          framework.changedProjectionFailsRefocusingAt
              framework.initialMagneticState framework.finalMagneticState
                framework.liClMolecule framework.secondGradientField
                  framework.selectedRegime ∧
            framework.failedRefocusingLowersDetectorSignalAt
                framework.liClMolecule framework.refocusedSignal
                  framework.resonanceMinimumSignal framework.selectedRegime ∧
              framework.detectorMinimumIndicatesSomeMultipletTransitionAt
                framework.resonanceMinimumSignal framework.liClMolecule
                  framework.selectedRegime ∧
                framework.EstablishedMolecularBeamReduction

/-- Source-calculation and apparatus inputs, not the desired detector loss.
Uniform baseline transmission is a sufficient preparation condition; neither
perfect experimental recovery nor a universal beam profile is asserted. -/
def BeamReadoutModelInputs (framework : MolecularBeamResonanceFramework T) : Prop :=
  (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).IntegralDomainAt ∧
    (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).UniformBaselineTransmissionAt
        (framework.beamBaselineEfficiencyAt framework.liClMolecule framework.selectedRegime) ∧
    (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).ControlledDetectorAt ∧
    (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).ResponsivePopulationAt ∧
    framework.controlledTransitionLocalizedToAt
      framework.resonanceRegion framework.liClMolecule framework.selectedRegime ∧
    framework.BeamProjectionInterpretationAt framework.initialMagneticState
      framework.finalMagneticState framework.liClMolecule framework.selectedRegime ∧
    framework.BeamTransitionProbabilityInterpretationAt framework.liClMolecule framework.selectedRegime ∧
    framework.meanSignalValueAt framework.refocusedSignal framework.liClMolecule framework.selectedRegime =
      (framework.molecularBeamReadoutAt framework.liClMolecule framework.selectedRegime).baselineSignal ∧
    framework.meanSignalValueAt framework.resonanceMinimumSignal framework.liClMolecule framework.selectedRegime =
      (framework.molecularBeamReadoutAt framework.liClMolecule framework.selectedRegime).drivenSignal ∧
    framework.MolecularBeamForceSetup ∧ framework.MolecularBeamForceCalculation

def BeamReadoutCalculation
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.BeamReadoutSetup -> framework.BeamReadoutModelInputs

theorem beam_calculation_retains_explicit_molecular_force_and_population_inputs
    (framework : MolecularBeamResonanceFramework T) (setup : framework.BeamReadoutSetup)
    (calculation : framework.BeamReadoutCalculation) :
    framework.MolecularBeamForceSetup ∧ framework.MolecularBeamForceCalculation := by
  rcases calculation setup with ⟨_domain, _transmission, _detector, _population,
    _localized, _projections, _probabilities, _baseline, _driven, molecularSetup, molecularCalculation⟩
  exact ⟨molecularSetup, molecularCalculation⟩

theorem beam_model_inputs_derive_the_actual_readout_output
    (framework : MolecularBeamResonanceFramework T)
    (setup : framework.BeamReadoutSetup) (inputs : framework.BeamReadoutModelInputs) :
    framework.BeamReadoutOutput := by
  let data := framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime
  have physical : data.PhysicalAt := setup.2.2.1.2.2
  have matched : data.apparatus.MatchedGradientGeometryAt := setup.2.2.2.1.2.2
  rcases inputs with ⟨integrable, uniform, detector, population, localized,
    projections, probabilities, molecularBaselineCalibration, molecularDrivenCalibration,
    molecularSetup, molecularCalculation⟩
  have reduction := framework.molecular_force_and_joint_calculations_establish_the_actual_detector_reduction
    setup integrable molecularSetup molecularCalculation
  have baselineCalibration := molecularBaselineCalibration.trans reduction.2.2.1
  have drivenCalibration := molecularDrivenCalibration.trans reduction.2.2.2.1
  have initialProjection : framework.magneticProjectionValueAt framework.initialMagneticState
      framework.liClMolecule framework.selectedRegime =
      MagneticSublevels.magneticProjection 3 data.signedMoment framework.selectedLi7InitialSublevel := by
    rw [projections.1.2.2.1, projections.1.2.2.2.2.2, ← projections.2.1]
  have finalProjection : framework.magneticProjectionValueAt framework.finalMagneticState
      framework.liClMolecule framework.selectedRegime =
      MagneticSublevels.magneticProjection 3 data.signedMoment framework.selectedLi7FinalSublevel := by
    rw [projections.1.2.2.2.1, projections.1.2.2.2.2.2, ← projections.2.1]
  have changed : framework.magneticProjectionValueAt framework.initialMagneticState
      framework.liClMolecule framework.selectedRegime ≠
      framework.magneticProjectionValueAt framework.finalMagneticState
        framework.liClMolecule framework.selectedRegime := by
    rw [initialProjection, finalProjection]
    intro equal
    exact projections.1.2.2.2.2.1
      ((MagneticSublevels.a_nonzero_moment_distinguishes_every_magnetic_sublevel 3
        (by norm_num) data.signedMoment physical.2.2.2.1 _ _).1 equal)
  have zero : ∀ᵐ speed ∂data.sourceMeasure, ∀ level,
      (data.apparatus.atDetector (data.ray speed level level)).position = 0 := by
    filter_upwards [physical.2.2.2.2.2.2] with speed domain
    intro level
    exact (data.apparatus.matched_fields_refocus_exactly_the_unchanged_projection
      (data.ray speed level level) physical.1 ⟨physical.2.1, domain.1⟩ matched).2 rfl
  have notZero : ∀ᵐ speed ∂data.sourceMeasure,
      (data.apparatus.atDetector (data.ray speed framework.selectedLi7InitialSublevel
        framework.selectedLi7FinalSublevel)).position ≠ 0 := by
    filter_upwards [physical.2.2.2.2.2.2] with speed domain
    intro zeroPosition
    have equal := (data.apparatus.matched_fields_refocus_exactly_the_unchanged_projection
      (data.ray speed framework.selectedLi7InitialSublevel framework.selectedLi7FinalSublevel)
      physical.1 ⟨physical.2.1, domain.1⟩ matched).1 zeroPosition
    exact changed (initialProjection.trans (equal.trans finalProjection.symm))
  have rows := framework.the_velocity_resolved_source_formula_normalizes_the_actual_target_matrix
    framework.liClMolecule framework.selectedRegime probabilities
  have law := data.an_incoherent_normalized_population_preserves_the_uniform_baseline_velocity_law physical matched
    (framework.beamBaselineEfficiencyAt framework.liClMolecule framework.selectedRegime) uniform
  have lower := data.a_populated_resolved_multiplet_lowers_the_controlled_signal
    physical matched rows integrable population detector
  have molecularLower : (framework.molecularBeamReadoutAt framework.liClMolecule framework.selectedRegime).drivenSignal <
      (framework.molecularBeamReadoutAt framework.liClMolecule framework.selectedRegime).baselineSignal := by
    rw [reduction.2.2.1, reduction.2.2.2.1]
    exact lower.2
  have indicated := (framework.molecularBeamReadoutAt framework.liClMolecule framework.selectedRegime)
    |>.controlled_molecular_signal_loss_requires_populated_nuclear_reorientation
      physical matched molecularSetup.2 molecularCalculation.1 molecularCalculation.2
      rows integrable detector molecularLower
  refine ⟨⟨rfl, rfl, rfl, baselineCalibration, zero⟩, ⟨rfl, rfl, law⟩,
    localized, ⟨projections, changed⟩, ⟨rfl, projections, notZero⟩,
    ⟨baselineCalibration, drivenCalibration, ?_⟩,
    ⟨drivenCalibration, probabilities, indicated⟩, reduction⟩
  rw [baselineCalibration, drivenCalibration]
  exact lower.2

def EstablishedBeamResonanceReadout
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.BeamReadoutSetup ∧
    framework.BeamReadoutOutput ∧
      framework.BeamReadoutCalculation

theorem matched_gradients_and_projection_change_establish_detector_minimum
    (framework : MolecularBeamResonanceFramework T)
    (setup : framework.BeamReadoutSetup)
    (calculation : framework.BeamReadoutCalculation) :
    framework.EstablishedBeamResonanceReadout :=
  ⟨setup, framework.beam_model_inputs_derive_the_actual_readout_output setup
    (calculation setup), calculation⟩

theorem established_readout_has_the_actual_rejected_transition_identity
    (framework : MolecularBeamResonanceFramework T)
    (readout : framework.EstablishedBeamResonanceReadout) :
    let data := framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime
    data.baselineIntensity - data.drivenIntensity =
      ∫ packet, data.rejectedTransitionDensity packet ∂data.sourceMeasure := by
  have inputs := readout.2.2 readout.1
  let data := framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime
  exact data.the_actual_signal_loss_sums_over_all_initial_and_final_sublevels
    readout.1.2.2.1.2.2 readout.1.2.2.2.1.2.2
    (data.the_source_spins_have_actual_normalized_multiplet_transitions
      (by simp [MagneticSublevels.SourceNuclearSpinAt]) readout.1.2.2.1.2.2) inputs.1

theorem established_readout_has_positive_rejected_transition_weight
    (framework : MolecularBeamResonanceFramework T)
    (readout : framework.EstablishedBeamResonanceReadout) :
    0 < ∫ packet,
      (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).rejectedTransitionDensity packet
      ∂(framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).sourceMeasure := by
  have identity := framework.established_readout_has_the_actual_rejected_transition_identity readout
  have lower := readout.2.1.2.2.2.2.2.1
  have actualLower : (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).drivenSignal <
      (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).baselineSignal := by
    rw [← lower.1, ← lower.2.1]
    exact lower.2.2
  have inputs := readout.2.2 readout.1
  have detector := inputs.2.2.1
  dsimp [MultipletBeam.Data.drivenSignal, MultipletBeam.Data.baselineSignal] at actualLower
  rw [detector.2] at actualLower
  have intensity : (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).drivenIntensity <
      (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).baselineIntensity := by
    nlinarith [detector.1]
  rw [← identity]
  exact sub_pos.mpr intensity

theorem established_readout_retains_the_actual_baseline_velocity_law
    (framework : MolecularBeamResonanceFramework T)
    (readout : framework.EstablishedBeamResonanceReadout) :
    (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime)
      |>.BaselineVelocityLawPreservedAt :=
  readout.2.1.2.1.2.2

theorem established_readout_has_the_actual_baseline_transmission_factor
    (framework : MolecularBeamResonanceFramework T)
    (readout : framework.EstablishedBeamResonanceReadout) :
    (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).baselineIntensity =
      framework.beamBaselineEfficiencyAt framework.liClMolecule framework.selectedRegime *
        (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).referenceIntensity := by
  have inputs := readout.2.2 readout.1
  exact (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime)
    |>.uniform_transmission_computes_the_multiplet_baseline_flux
      readout.1.2.2.1.2.2 readout.1.2.2.2.1.2.2
      (framework.beamBaselineEfficiencyAt framework.liClMolecule framework.selectedRegime) inputs.2.1

theorem established_readout_excludes_an_absent_actual_transition
    (framework : MolecularBeamResonanceFramework T)
    (readout : framework.EstablishedBeamResonanceReadout) :
    ¬(∀ᵐ speed ∂(framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).sourceMeasure,
      (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).PopulatedReorientationAbsentAt speed) := by
  rcases readout.2.1 with ⟨_unchanged, _velocity, _localized, _projection, _failure, _lower, indicated, _reduction⟩
  exact indicated.2.2

theorem established_readout_retains_the_molecular_force_and_joint_population_controls
    (framework : MolecularBeamResonanceFramework T)
    (readout : framework.EstablishedBeamResonanceReadout) :
    framework.EstablishedMolecularBeamReduction := by
  rcases readout.2.1 with ⟨_unchanged, _velocity, _localized, _projection, _failure, _lower, _indicated, reduction⟩
  exact reduction

theorem established_readout_requires_distinct_magnetic_states
    (framework : MolecularBeamResonanceFramework T)
    (readout : framework.EstablishedBeamResonanceReadout) :
    framework.initialMagneticState ≠ framework.finalMagneticState := by
  rcases readout.2.1 with ⟨_unchanged, _velocity, _localized, projection, _rest⟩
  intro equal
  exact projection.2 (congrArg
    (fun state => framework.magneticProjectionValueAt state framework.liClMolecule framework.selectedRegime)
    equal)

theorem established_readout_calibrates_the_actual_detector_signals
    (framework : MolecularBeamResonanceFramework T)
    (readout : framework.EstablishedBeamResonanceReadout) :
    framework.meanSignalValueAt framework.refocusedSignal framework.liClMolecule framework.selectedRegime =
        (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).baselineSignal ∧
      framework.meanSignalValueAt framework.resonanceMinimumSignal framework.liClMolecule framework.selectedRegime =
        (framework.beamReadoutDataAt framework.liClMolecule framework.selectedRegime).drivenSignal ∧
      framework.meanSignalValueAt framework.resonanceMinimumSignal framework.liClMolecule framework.selectedRegime <
        framework.meanSignalValueAt framework.refocusedSignal framework.liClMolecule framework.selectedRegime := by
  rcases readout.2.1 with ⟨_unchanged, _velocity, _localized, _projection, _failure, lower, _indicated⟩
  exact lower

/-! ## Calibration and observed resonance minima -/

/--
The raw calibration and apparatus conditions downstream of gradient
refocusing. They contain no established beam readout or observed minimum.
-/
def CalibratedObservationConditions
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.OperationalMeasurementSetup ∧
    framework.apparatusAlignedAt
        framework.resonanceApparatus framework.selectedRegime ∧
      framework.equalSeparateWeakeningCriterionSatisfiedAt
          framework.firstGradientField framework.secondGradientField
            framework.resonanceApparatus framework.selectedRegime ∧
        framework.baselineRefocusingEstablishedAt
          framework.refocusedSignal framework.resonanceApparatus
            framework.selectedRegime

def CalibratedObservationSetup
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.EstablishedBeamResonanceReadout ∧
    framework.OperationalMeasurementSetup ∧
      framework.apparatusAlignedAt
          framework.resonanceApparatus framework.selectedRegime ∧
        framework.equalSeparateWeakeningCriterionSatisfiedAt
            framework.firstGradientField framework.secondGradientField
              framework.resonanceApparatus framework.selectedRegime ∧
          framework.baselineRefocusingEstablishedAt
            framework.refocusedSignal framework.resonanceApparatus
              framework.selectedRegime

def CalibrationAndObservationOutput
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.fixedFrequencyFieldScanPerformedAt
      framework.driveFrequency framework.homogeneousField
        framework.resonanceApparatus framework.selectedRegime ∧
    framework.frequencyCalibrationPerformedAt
        framework.frequencyCalibration framework.driveFrequency
          framework.selectedRegime ∧
      framework.frequencyStableDuringCurveAt
          framework.driveFrequency framework.li7PrimaryObservation
            framework.selectedRegime ∧
        framework.homogeneousFieldCalibrationPerformedAt
            framework.fieldCalibration framework.homogeneousField
              framework.selectedRegime ∧
          framework.homogeneousFieldReproducibleAt
              framework.homogeneousField framework.selectedRegime ∧
            framework.resonanceMinimumObservedAt
                framework.li6PrimaryObservation framework.liClMolecule
                  framework.resonanceMinimumSignal framework.selectedRegime ∧
              framework.resonanceMinimumObservedAt
                  framework.li7PrimaryObservation framework.liClMolecule
                    framework.resonanceMinimumSignal framework.selectedRegime ∧
                framework.resonanceMinimumObservedAt
                    framework.f19PrimaryObservation framework.naFMolecule
                      framework.resonanceMinimumSignal framework.selectedRegime ∧
                  framework.resonanceCurveRecordedAt
                      framework.li6Curve framework.li6PrimaryObservation
                        framework.resonanceMinimumSignal
                          framework.selectedRegime ∧
                    framework.resonanceCurveRecordedAt
                        framework.li7Curve framework.li7PrimaryObservation
                          framework.resonanceMinimumSignal
                            framework.selectedRegime ∧
                      framework.resonanceCurveRecordedAt
                        framework.f19Curve framework.f19PrimaryObservation
                          framework.resonanceMinimumSignal
                            framework.selectedRegime

def CalibrationAndObservationCalculation
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.CalibratedObservationSetup ->
    framework.CalibrationAndObservationOutput

def EstablishedCalibratedResonanceObservation
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.CalibratedObservationSetup ∧
    framework.CalibrationAndObservationOutput ∧
      framework.Li7MomentOperationallyAccessible ∧
        framework.Li7MomentMeasurementPerformed ∧
          framework.CalibrationAndObservationCalculation

theorem aligned_apparatus_and_calibrations_establish_observed_resonances
    (framework : MolecularBeamResonanceFramework T)
    (setup : framework.CalibratedObservationSetup)
    (calculation : framework.CalibrationAndObservationCalculation) :
    framework.EstablishedCalibratedResonanceObservation := by
  have operational :=
    framework
      |>.apparatus_and_performance_realize_operational_measurement setup.2.1
  exact
    ⟨setup, calculation setup, operational.1, operational.2,
      calculation⟩

/-! ## Neutral calibrated-control inference adapter -/

/--
The detected phenomenon is some reorientation within the selected Li-7
multiplet, conditional on its physical interpretation. A minimum does not
identify one initial/final pair or independently assign the nuclear isotope.
-/
def SelectedMultipletReorientationDetectedAt
    (framework : MolecularBeamResonanceFramework T)
    (nucleus : T.Nucleus) (regime : T.Regime) : Prop :=
  nucleus = framework.li7Nucleus ∧
    regime = framework.selectedRegime ∧
      framework.resonanceMinimumObservedAt
          framework.li7PrimaryObservation framework.liClMolecule
            framework.resonanceMinimumSignal regime ∧
        framework.detectorMinimumIndicatesSomeMultipletTransitionAt
            framework.resonanceMinimumSignal framework.liClMolecule regime ∧
          framework.Li7MagneticMultipletInterpretationAt framework.liClMolecule regime

def toExperimentalInferenceContext
    (framework : MolecularBeamResonanceFramework T) :
    ExperimentalInferenceContext
      T.Molecule (T.Calibration × T.Calibration) T.Field T.Observation T.Signal
        RabiControlResult RabiReadoutAlternative T.Nucleus
          T.Regime where
  experimentAdmissibleAt := fun molecule regime =>
    molecule = framework.liClMolecule ∧
      regime = framework.selectedRegime ∧
        framework.apparatusAlignedAt
            framework.resonanceApparatus regime ∧
          framework.controlledTransitionLocalizedToAt
            framework.resonanceRegion molecule regime
  calibrationPerformedAt := fun calibrations molecule regime =>
    calibrations =
        (framework.frequencyCalibration, framework.fieldCalibration) ∧
      molecule = framework.liClMolecule ∧
        regime = framework.selectedRegime ∧
          framework.frequencyCalibrationPerformedAt
              calibrations.1 framework.driveFrequency regime ∧
            framework.homogeneousFieldCalibrationPerformedAt
              calibrations.2 framework.homogeneousField regime
  calibrationAppliesToAt := fun calibrations molecule observation regime =>
    calibrations =
        (framework.frequencyCalibration, framework.fieldCalibration) ∧
      molecule = framework.liClMolecule ∧
        observation = framework.li7PrimaryObservation ∧
          regime = framework.selectedRegime ∧
            framework.frequencyStableDuringCurveAt
                framework.driveFrequency observation regime ∧
              framework.homogeneousFieldReproducibleAt
                framework.homogeneousField regime
  recordObtainedAt := fun molecule observation regime =>
    molecule = framework.liClMolecule ∧
      observation = framework.li7PrimaryObservation ∧
        regime = framework.selectedRegime ∧
          framework.resonanceMinimumObservedAt
            observation molecule framework.resonanceMinimumSignal regime
  recordIndicatesAt := fun observation signal regime =>
    observation = framework.li7PrimaryObservation ∧
      signal = framework.resonanceMinimumSignal ∧
        regime = framework.selectedRegime ∧
          framework.resonanceMinimumObservedAt
            observation framework.liClMolecule signal regime
  controlResultObservedAt := fun field result molecule regime =>
    match result with
    | .strongFieldSuppression =>
        field = framework.homogeneousField ∧
          molecule = framework.liClMolecule ∧
            regime = framework.selectedRegime ∧
              framework.strongPathFieldSuppressesUncontrolledTransitionsAt
                field molecule regime
  alternativeConsideredAt := fun alternative molecule signal regime =>
    alternative = .uncontrolledPathTransition ∧
      molecule = framework.liClMolecule ∧
        signal = framework.resonanceMinimumSignal ∧
          regime = framework.selectedRegime
  controlExcludesAlternativeAt :=
    fun field result alternative molecule signal regime =>
      result = .strongFieldSuppression ∧
        field = framework.homogeneousField ∧
          alternative = .uncontrolledPathTransition ∧
            molecule = framework.liClMolecule ∧
              signal = framework.resonanceMinimumSignal ∧
                regime = framework.selectedRegime ∧
                  framework.strongPathFieldSuppressesUncontrolledTransitionsAt
                    field molecule regime
  interpretationAdmissibleAt := fun observation signal nucleus regime =>
    observation = framework.li7PrimaryObservation ∧
      signal = framework.resonanceMinimumSignal ∧
        nucleus = framework.li7Nucleus ∧
          regime = framework.selectedRegime ∧
            framework.detectorMinimumIndicatesSomeMultipletTransitionAt
              signal framework.liClMolecule regime
  phenomenonDetectedAt := framework.SelectedMultipletReorientationDetectedAt

def selectedRabiReadoutAlternative
    (alternative : RabiReadoutAlternative) : Prop :=
  alternative = .uncontrolledPathTransition

theorem calibrated_resonance_realizes_controlled_experimental_detection
    (framework : MolecularBeamResonanceFramework T)
    (result : framework.EstablishedCalibratedResonanceObservation) :
    framework.toExperimentalInferenceContext
      |>.EstablishedControlledDetectionAt
        selectedRabiReadoutAlternative framework.liClMolecule
          (framework.frequencyCalibration, framework.fieldCalibration)
            framework.li7PrimaryObservation framework.resonanceMinimumSignal
              framework.li7Nucleus
                framework.selectedRegime := by
  rcases result with
    ⟨calibratedSetup, observationOutput, _operational, _performed,
      _observationCalculation⟩
  rcases calibratedSetup with
    ⟨beamReadout, _operationalSetup, apparatusAligned,
      _weakeningCriterion, _baseline⟩
  rcases beamReadout with ⟨beamSetup, beamOutput, _beamCalculation⟩
  rcases beamSetup with
    ⟨_dynamics, _regions, _firstDeflection, _matchedGradients,
      strongFieldSuppression⟩
  rcases beamOutput with
    ⟨_refocused, _velocityPreserved, localized, transitionChanged,
      _failedRefocusing, _lowerSignal, transitionIndicated⟩
  rcases observationOutput with
    ⟨_scan, frequencyCalibrated, frequencyStable, fieldCalibrated,
      fieldReproducible, _li6Minimum, li7Minimum, _f19Minimum,
      _li6Curve, _li7Curve, _f19Curve⟩
  have experimentAdmissible :
      framework.toExperimentalInferenceContext.experimentAdmissibleAt
        framework.liClMolecule framework.selectedRegime :=
    ⟨rfl, rfl, apparatusAligned, localized⟩
  have calibratedReadout :
      framework.toExperimentalInferenceContext.CalibratedReadoutAt
        framework.liClMolecule
          (framework.frequencyCalibration, framework.fieldCalibration)
            framework.li7PrimaryObservation framework.resonanceMinimumSignal
              framework.selectedRegime :=
    ⟨experimentAdmissible,
      ⟨rfl, rfl, rfl, frequencyCalibrated, fieldCalibrated⟩,
      ⟨rfl, rfl, rfl, rfl, frequencyStable, fieldReproducible⟩,
      ⟨rfl, rfl, rfl, li7Minimum⟩,
      ⟨rfl, rfl, rfl, li7Minimum⟩⟩
  have selectedExclusions :
      framework.toExperimentalInferenceContext.SelectedAlternativesExcludedAt
        selectedRabiReadoutAlternative framework.liClMolecule
          framework.resonanceMinimumSignal framework.selectedRegime := by
    constructor
    · constructor
      · exact ⟨.uncontrolledPathTransition, rfl⟩
      · intro alternative _selected
        cases alternative
        exact ⟨rfl, rfl, rfl, rfl⟩
    · intro alternative _selected
      cases alternative
      exact
        ⟨framework.homogeneousField, .strongFieldSuppression,
          ⟨⟨rfl, rfl, rfl, rfl⟩,
            ⟨experimentAdmissible,
              ⟨rfl, rfl, rfl, strongFieldSuppression⟩⟩,
            ⟨rfl, rfl, rfl, rfl, rfl, rfl,
              strongFieldSuppression⟩⟩⟩
  have controlled :
      framework.toExperimentalInferenceContext.ControlledCalibratedReadoutAt
        selectedRabiReadoutAlternative framework.liClMolecule
          (framework.frequencyCalibration, framework.fieldCalibration)
            framework.li7PrimaryObservation framework.resonanceMinimumSignal
              framework.selectedRegime :=
    ⟨calibratedReadout, selectedExclusions⟩
  exact
    framework.toExperimentalInferenceContext
      |>.controlled_calibrated_readout_with_bridges_establishes_detection
        selectedRabiReadoutAlternative framework.liClMolecule
          (framework.frequencyCalibration, framework.fieldCalibration)
            framework.li7PrimaryObservation framework.resonanceMinimumSignal
              framework.li7Nucleus
                framework.selectedRegime controlled
                  (by
                    intro _controlled
                    exact ⟨rfl, rfl, rfl, rfl, transitionIndicated.1⟩)
                  (by
                    intro _admissible
                    exact
                      ⟨rfl, rfl, li7Minimum, transitionIndicated.1,
                        transitionChanged.1.1⟩)

/-! ## Cross-molecule assignment and moment extraction -/

/--
The independent confirming minima and frequency-field ratios used after the
calibrated primary observations. No isotope assignment or moment output is
stored here.
-/
def NuclearMomentInferenceConditions
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.resonanceMinimumObservedAt
      framework.li6ConfirmingObservation framework.li2Molecule
        framework.resonanceMinimumSignal framework.selectedRegime ∧
    framework.resonanceMinimumObservedAt
        framework.li7ConfirmingObservation framework.liFMolecule
          framework.resonanceMinimumSignal framework.selectedRegime ∧
      framework.resonanceMinimumObservedAt
          framework.f19ConfirmingObservation framework.liFMolecule
            framework.resonanceMinimumSignal framework.selectedRegime ∧
        framework.observationHasFrequencyFieldRatioAt
            framework.li6PrimaryObservation framework.li6FrequencyFieldRatio
              framework.selectedRegime ∧
          framework.observationHasFrequencyFieldRatioAt
              framework.li7PrimaryObservation framework.li7FrequencyFieldRatio
                framework.selectedRegime ∧
            framework.observationHasFrequencyFieldRatioAt
              framework.f19PrimaryObservation framework.f19FrequencyFieldRatio
                framework.selectedRegime

def NuclearMomentInferenceSetup
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.EstablishedCalibratedResonanceObservation ∧
    framework.resonanceMinimumObservedAt
        framework.li6ConfirmingObservation framework.li2Molecule
          framework.resonanceMinimumSignal framework.selectedRegime ∧
      framework.resonanceMinimumObservedAt
          framework.li7ConfirmingObservation framework.liFMolecule
            framework.resonanceMinimumSignal framework.selectedRegime ∧
        framework.resonanceMinimumObservedAt
            framework.f19ConfirmingObservation framework.liFMolecule
              framework.resonanceMinimumSignal framework.selectedRegime ∧
          framework.observationHasFrequencyFieldRatioAt
              framework.li6PrimaryObservation framework.li6FrequencyFieldRatio
                framework.selectedRegime ∧
            framework.observationHasFrequencyFieldRatioAt
                framework.li7PrimaryObservation
                  framework.li7FrequencyFieldRatio framework.selectedRegime ∧
              framework.observationHasFrequencyFieldRatioAt
                framework.f19PrimaryObservation
                  framework.f19FrequencyFieldRatio framework.selectedRegime

def selectedNuclearMomentFormulaReadout
    (framework : MolecularBeamResonanceFramework T) :
    NuclearMomentFormulaReadout where
  protonSpecificChargeValue := framework.protonSpecificChargeValue
  li6FrequencyFieldRatioValue :=
    framework.frequencyFieldRatioValue framework.li6FrequencyFieldRatio
  li7FrequencyFieldRatioValue :=
    framework.frequencyFieldRatioValue framework.li7FrequencyFieldRatio
  f19FrequencyFieldRatioValue :=
    framework.frequencyFieldRatioValue framework.f19FrequencyFieldRatio
  li6GFactorValue := framework.gFactorValue framework.li6GFactor
  li7GFactorValue := framework.gFactorValue framework.li7GFactor
  f19GFactorValue := framework.gFactorValue framework.f19GFactor
  li6SpinValue := framework.spinValue framework.li6Spin
  li7SpinValue := framework.spinValue framework.li7Spin
  f19SpinValue := framework.spinValue framework.f19Spin
  li6MomentValue := framework.momentMagnitudeValue framework.li6Moment
  li7MomentValue := framework.momentMagnitudeValue framework.li7Moment
  f19MomentValue := framework.momentMagnitudeValue framework.f19Moment

/-- The selected typed ratios, `g` factors, spins, and moments retain Rabi's
printed p. 533 conversion law and p. 534 Table II readout. -/
def NuclearMomentExtractionSourceFormulaAt
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  let readout := framework.selectedNuclearMomentFormulaReadout
  readout.SourceFormulaAt

theorem the_source_moment_estimates_allow_an_absolute_scale_ambiguity
    (framework : MolecularBeamResonanceFramework T)
    (source : framework.NuclearMomentExtractionSourceFormulaAt) :
    let first := framework.momentMagnitudeValue framework.li7Moment
    let second := framework.momentMagnitudeValue framework.li6Moment
    let alternative := FieldCalibration.commonOffset first second
    alternative.Reports first second ∧ alternative.CommonScaleAt ∧
      alternative.HalfPercentScaleBoundAt ∧ alternative.firstActual ≠ first := by
  rcases source.1 with ⟨_charge, _ratio6, _ratio7, _ratioF, _g6, _g7, _gF,
    _spin6, _spin7, _spinF, positive6, positive7, _positiveF⟩
  exact FieldCalibration.positive_estimates_allow_a_nonexact_common_scale _ _ positive7 positive6

def NuclearMomentInferenceOutput
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.frequencyFieldRatioConstantUnderVariationAt
      framework.li6FrequencyFieldRatio framework.li6Nucleus
        framework.selectedRegime ∧
    framework.frequencyFieldRatioConstantUnderVariationAt
        framework.li7FrequencyFieldRatio framework.li7Nucleus
          framework.selectedRegime ∧
      framework.frequencyFieldRatioConstantUnderVariationAt
          framework.f19FrequencyFieldRatio framework.f19Nucleus
            framework.selectedRegime ∧
        framework.constantRatioIdentifiesNuclearReorientationAt
            framework.li7FrequencyFieldRatio framework.li7Nucleus
              framework.selectedRegime ∧
          framework.constantRatioExcludesMolecularTransitionAt
              framework.li7FrequencyFieldRatio framework.liClMolecule
                framework.selectedRegime ∧
            framework.sameNuclearRatioAcrossMoleculesAt
                framework.li6PrimaryObservation
                  framework.li6ConfirmingObservation
                    framework.li6FrequencyFieldRatio framework.li6Nucleus
                      framework.selectedRegime ∧
              framework.sameNuclearRatioAcrossMoleculesAt
                  framework.li7PrimaryObservation
                    framework.li7ConfirmingObservation
                      framework.li7FrequencyFieldRatio framework.li7Nucleus
                        framework.selectedRegime ∧
                framework.sameNuclearRatioAcrossMoleculesAt
                    framework.f19PrimaryObservation
                      framework.f19ConfirmingObservation
                        framework.f19FrequencyFieldRatio framework.f19Nucleus
                          framework.selectedRegime ∧
                  framework.abundanceAndIntensitySupportLi7AssignmentAt
                      framework.li7PrimaryObservation framework.li7Nucleus
                        framework.selectedRegime ∧
                    framework.definiteAssignmentRequiresTwoMoleculesAt
                        framework.li6Nucleus framework.selectedRegime ∧
                      framework.definiteAssignmentRequiresTwoMoleculesAt
                          framework.li7Nucleus framework.selectedRegime ∧
                        framework.definiteAssignmentRequiresTwoMoleculesAt
                            framework.f19Nucleus framework.selectedRegime ∧
                          framework.observationAssignedToNucleusAt
                              framework.li6PrimaryObservation
                                framework.li6Nucleus framework.selectedRegime ∧
                            framework.observationAssignedToNucleusAt
                                framework.li7PrimaryObservation
                                  framework.li7Nucleus
                                    framework.selectedRegime ∧
                              framework.observationAssignedToNucleusAt
                                  framework.f19PrimaryObservation
                                    framework.f19Nucleus
                                      framework.selectedRegime ∧
                                framework.gFactorFromRatioCalculatedAt
                                    framework.li6FrequencyFieldRatio
                                      framework.li6GFactor framework.li6Nucleus
                                        framework.selectedRegime ∧
                                  framework.gFactorFromRatioCalculatedAt
                                      framework.li7FrequencyFieldRatio
                                        framework.li7GFactor
                                          framework.li7Nucleus
                                            framework.selectedRegime ∧
                                    framework.gFactorFromRatioCalculatedAt
                                        framework.f19FrequencyFieldRatio
                                          framework.f19GFactor
                                            framework.f19Nucleus
                                              framework.selectedRegime ∧
                                      framework.spinKnownAt
                                          framework.li6Nucleus framework.li6Spin
                                            framework.selectedRegime ∧
                                        framework.spinKnownAt
                                            framework.li7Nucleus
                                              framework.li7Spin
                                                framework.selectedRegime ∧
                                          framework.spinKnownAt
                                              framework.f19Nucleus
                                                framework.f19Spin
                                                  framework.selectedRegime ∧
                                            framework.momentFromGAndSpinCalculatedAt
                                                framework.li6GFactor
                                                  framework.li6Spin
                                                    framework.li6Moment
                                                      framework.li6Nucleus
                                                        framework.selectedRegime ∧
                                              framework.momentFromGAndSpinCalculatedAt
                                                  framework.li7GFactor
                                                    framework.li7Spin
                                                      framework.li7Moment
                                                        framework.li7Nucleus
                                                          framework.selectedRegime ∧
                                                framework.momentFromGAndSpinCalculatedAt
                                                    framework.f19GFactor
                                                      framework.f19Spin
                                                        framework.f19Moment
                                                          framework.f19Nucleus
                                                            framework.selectedRegime ∧
                                                  framework.NuclearMomentExtractionSourceFormulaAt

def NuclearMomentInferenceCalculation
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.NuclearMomentInferenceSetup ->
    framework.NuclearMomentInferenceOutput

def EstablishedNuclearMoments
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.NuclearMomentInferenceSetup ∧
    framework.NuclearMomentInferenceOutput

theorem cross_molecule_resonances_and_known_spins_establish_nuclear_moments
    (framework : MolecularBeamResonanceFramework T)
    (setup : framework.NuclearMomentInferenceSetup)
    (calculation : framework.NuclearMomentInferenceCalculation) :
    framework.EstablishedNuclearMoments :=
  ⟨setup, calculation setup⟩

theorem
    nuclear_moment_inference_calculation_retains_ratio_g_factor_and_moment_formula
    (framework : MolecularBeamResonanceFramework T)
    (setup : framework.NuclearMomentInferenceSetup)
    (calculation : framework.NuclearMomentInferenceCalculation) :
    framework.NuclearMomentExtractionSourceFormulaAt := by
  rcases calculation setup with
    ⟨_ratio6, _ratio7, _ratioF, _nuclear, _notMolecular,
      _same6, _same7, _sameF, _abundance, _requires6, _requires7,
        _requiresF, _assigned6, _assigned7, _assignedF, _g6, _g7, _gF,
          _spin6, _spin7, _spinF, _moment6, _moment7, _momentF,
            formula⟩
  exact formula

theorem established_nuclear_moments_retain_li7_assignment_and_calculated_estimate
    (framework : MolecularBeamResonanceFramework T)
    (result : framework.EstablishedNuclearMoments) :
    framework.observationAssignedToNucleusAt
        framework.li7PrimaryObservation framework.li7Nucleus
          framework.selectedRegime ∧
      framework.momentFromGAndSpinCalculatedAt framework.li7GFactor framework.li7Spin
        framework.li7Moment framework.li7Nucleus framework.selectedRegime := by
  rcases result.2 with
    ⟨_ratio6, _ratio7, _ratioF, _nuclear, _notMolecular,
      _same6, _same7, _sameF, _abundance, _requires6, _requires7,
        _requiresF, _assigned6, assigned7, _assignedF, _g6, _g7, _gF,
          _spin6, _spin7, _spinF, _moment6, moment7, _momentF, _formula⟩
  exact ⟨assigned7, moment7⟩

def Li7FormulaSetup
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.EstablishedNuclearMoments ∧
    framework.observationAcceptedAt
        framework.li7PrimaryObservation framework.selectedRegime ∧
      framework.momentFormulaAdmissibleAt
          framework.li7MomentFormula framework.selectedRegime ∧
        framework.momentFormulaCalculatedAt
          framework.li7MomentFormula framework.li7PrimaryObservation
            framework.li7Moment framework.selectedRegime

/--
The raw accepted-observation and formula conditions used after the Li-7
assignment. They contain no established nuclear-moment package.
-/
def Li7FormulaConditions
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.observationAcceptedAt
      framework.li7PrimaryObservation framework.selectedRegime ∧
    framework.momentFormulaAdmissibleAt
        framework.li7MomentFormula framework.selectedRegime ∧
      framework.momentFormulaCalculatedAt
        framework.li7MomentFormula framework.li7PrimaryObservation
          framework.li7Moment framework.selectedRegime

def AssignedLi7MomentRepresentation
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.Li7MomentFormulaValueBearing ∧
    framework.toMomentRepresentationContext.AssignedRepresentedValueAt
      framework.li7PrimaryObservation framework.li7Nucleus
        framework.li7MomentFormula framework.li7MomentQuantity
          framework.li7Moment framework.li7Moment framework.liClMolecule
            framework.selectedRegime

theorem calculated_li7_moment_realizes_assigned_quantity_representation
    (framework : MolecularBeamResonanceFramework T)
    (setup : framework.Li7FormulaSetup) :
    framework.AssignedLi7MomentRepresentation := by
  have retained :=
    framework
      |>.established_nuclear_moments_retain_li7_assignment_and_calculated_estimate
        setup.1
  have representationSetup :
      framework.toMomentRepresentationContext.RepresentationalSetupAt
        framework.li7PrimaryObservation framework.li7Nucleus
          framework.li7MomentFormula framework.li7MomentQuantity
            framework.liClMolecule framework.selectedRegime :=
    ⟨⟨rfl, setup.2.1⟩, ⟨rfl, setup.2.2.1⟩,
      ⟨rfl, rfl, rfl, retained.1⟩,
        ⟨rfl, rfl, rfl, setup.2.2.1⟩⟩
  have assignment :
      framework.toMomentRepresentationContext.assignsValueAt
        framework.li7MomentFormula framework.li7PrimaryObservation
          framework.li7Moment framework.selectedRegime :=
    ⟨rfl, rfl, rfl, setup.2.2.2⟩
  have assigned : framework.toMomentRepresentationContext.AssignedRepresentedValueAt
      framework.li7PrimaryObservation framework.li7Nucleus framework.li7MomentFormula
        framework.li7MomentQuantity framework.li7Moment framework.li7Moment
          framework.liClMolecule framework.selectedRegime :=
    ⟨representationSetup, assignment, rfl⟩
  exact ⟨⟨framework.li7PrimaryObservation, framework.li7Nucleus,
    framework.li7Moment, framework.li7Moment, assigned⟩, assigned⟩

theorem assigned_li7_representation_exposes_foundation_assignment
    (framework : MolecularBeamResonanceFramework T)
    (result : framework.AssignedLi7MomentRepresentation) :
    framework.toMomentRepresentationContext.AssignedRepresentedValueAt
      framework.li7PrimaryObservation framework.li7Nucleus
        framework.li7MomentFormula framework.li7MomentQuantity
          framework.li7Moment framework.li7Moment framework.liClMolecule
            framework.selectedRegime :=
  result.2

theorem calibrated_record_and_representation_record_li7_estimate
    (framework : MolecularBeamResonanceFramework T)
    (observation : framework.EstablishedCalibratedResonanceObservation)
    (representation : framework.AssignedLi7MomentRepresentation) :
    framework.RecordedLi7MomentEstimate := by
  have operationalSetup : framework.OperationalMeasurementSetup :=
    observation.1.2.1
  rcases observation.2.1 with
    ⟨_scan, _frequencyCalibration, _frequencyStable, _fieldCalibration,
      _fieldReproducible, _li6Minimum, li7Minimum, _f19Minimum,
        _li6Curve, _li7Curve, _f19Curve⟩
  have assigned :
      framework.toMomentRepresentationContext.AssignedRepresentedValueAt
        framework.li7PrimaryObservation framework.li7Nucleus
          framework.li7MomentFormula framework.li7MomentQuantity
            framework.li7Moment framework.li7Moment framework.liClMolecule
              framework.selectedRegime :=
    representation.2
  have recorded :
      framework.toOperationalValueContext.RecordedMeasurementAssignmentAt
        framework.selectedAgent framework.li7PrimaryObservation
          framework.li7Nucleus framework.li7MomentFormula
            framework.li7MomentQuantity framework.li7Moment framework.li7Moment
              framework.liClMolecule framework.selectedRegime :=
    ⟨framework.resonanceProcedure, framework.resonanceApparatus,
      operationalSetup.1, operationalSetup.2.1, operationalSetup.2.2.1,
        operationalSetup.1, operationalSetup.2.2.2,
          ⟨rfl, rfl, rfl, rfl, li7Minimum⟩, assigned⟩
  exact recorded

theorem li7_formula_setup_establishes_representation_and_recorded_estimate
    (framework : MolecularBeamResonanceFramework T)
    (setup : framework.Li7FormulaSetup) :
    framework.AssignedLi7MomentRepresentation ∧
      framework.RecordedLi7MomentEstimate := by
  have representation :=
    framework
      |>.calculated_li7_moment_realizes_assigned_quantity_representation
        setup
  have observation : framework.EstablishedCalibratedResonanceObservation :=
    setup.1.1.1
  exact
    ⟨representation,
      framework
        |>.calibrated_record_and_representation_record_li7_estimate
          observation representation⟩

/-! ## Precision and model scope -/

def selectedMolecularHighFieldCase (framework : MolecularBeamResonanceFramework T) :
    MolecularRegime.HighFieldCase 3 T.SpectatorState :=
  framework.molecularHighFieldCaseAt framework.liClMolecule framework.selectedRegime

/-- The spectrum and dynamics share an independently interpreted physical
moment parameter. This does not identify it with a calibrated estimate. -/
def MolecularSpectrumCompatibilityAt (framework : MolecularBeamResonanceFramework T) : Prop :=
  let data := framework.selectedMolecularHighFieldCase
  framework.molecularEffectiveSpectrumRepresentsAt data framework.liClMolecule framework.selectedRegime ∧
    data.field = framework.fieldMagnitudeValue framework.selectedHomogeneousFieldValue ∧
    data.spectrum.planckConstant = framework.planckConstantValue ∧
    framework.angularMomentumMagnitudeValue framework.selectedAngularMomentum = 3 / 2 ∧
    data.spectrum.signedGyromagneticRatio = framework.signedMomentValueAt framework.li7Nucleus /
      (framework.angularMomentumMagnitudeValue framework.selectedAngularMomentum * framework.planckConstantValue)

def MolecularHighFieldSetup (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.MolecularSpectrumCompatibilityAt ∧ framework.selectedMolecularHighFieldCase.SetupAt

/-- The source's molecular interaction calculation supplies this spectral
bound. Electronic first-order neutrality alone does not supply it. -/
def MolecularInteractionCalculation (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.selectedMolecularHighFieldCase.InteractionCalculationAt

def EstablishedMolecularMomentPrecision (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.MolecularSpectrumCompatibilityAt ∧ framework.selectedMolecularHighFieldCase.EstablishedAt

theorem molecular_regime_and_interaction_control_establish_relative_moment_precision
    (framework : MolecularBeamResonanceFramework T) (setup : framework.MolecularHighFieldSetup)
    (calculation : framework.MolecularInteractionCalculation) :
    framework.EstablishedMolecularMomentPrecision :=
  ⟨setup.1, framework.selectedMolecularHighFieldCase
    |>.electronic_suppression_and_controlled_gap_calculations_establish_moment_precision setup.2 calculation⟩

theorem the_molecular_spectrum_retains_the_same_li7_moment_parameter
    (framework : MolecularBeamResonanceFramework T) (setup : framework.MolecularHighFieldSetup) :
    framework.selectedMolecularHighFieldCase.spectrum.actualMomentMagnitude =
      abs (framework.signedMomentValueAt framework.li7Nucleus) := by
  rcases setup.1 with ⟨_represents, _field, planck, spin, gyro⟩
  have positivePlanck : 0 < framework.planckConstantValue := by
    rw [← planck]
    exact setup.2.1.2.1
  simp only [MolecularRegime.EnergySpectrum.actualMomentMagnitude]
  rw [gyro, spin, planck, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : Real) < 3 / 2), abs_of_pos positivePlanck]
  field_simp
  norm_num [mul_comm]

/-- This is a bound for moments inferred from individual adjacent energy gaps.
A measured field-scan minimum still requires its independent line-shape and
calibration hypotheses. The bound does not establish a free-spin pulse. -/
theorem established_molecular_precision_bounds_the_actual_li7_moment_error
    (framework : MolecularBeamResonanceFramework T)
    (established : framework.EstablishedMolecularMomentPrecision) :
    ∀ branch spectator,
      |framework.selectedMolecularHighFieldCase.spectrum.inferredMomentMagnitude
          framework.selectedMolecularHighFieldCase.field branch spectator -
        abs (framework.signedMomentValueAt framework.li7Nucleus)| /
        abs (framework.signedMomentValueAt framework.li7Nucleus) <
          framework.selectedMolecularHighFieldCase.relativeTolerance := by
  have same := framework.the_molecular_spectrum_retains_the_same_li7_moment_parameter
    ⟨established.1, established.2.1⟩
  intro branch spectator
  rw [← same]
  exact established.2.2.2 branch spectator

theorem the_molecular_precision_result_retains_the_conditional_arbitrary_precision_extension
    (framework : MolecularBeamResonanceFramework T)
    (established : framework.EstablishedMolecularMomentPrecision)
    (available : framework.selectedMolecularHighFieldCase.UnboundedValidFieldsAt)
    (calculation : framework.selectedMolecularHighFieldCase.UniformFieldFamilyCalculationAt)
    (epsilon : Real) (positive : 0 < epsilon) :
    ∃ field, ({ framework.selectedMolecularHighFieldCase with field := field, relativeTolerance := epsilon } :
      MolecularRegime.HighFieldCase 3 T.SpectatorState).EstablishedAt :=
  framework.selectedMolecularHighFieldCase
    |>.a_uniform_interaction_bound_and_unbounded_valid_fields_allow_any_relative_precision
      established.2.1 available calculation epsilon positive

/-- Reported accuracy scales on pp. 533-534, not certified hard error bounds,
standard deviations, or confidence coverage for the actual moments. -/
def ReportedMomentPrecisionAt
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.uncertaintyFractionValueAt framework.absoluteMomentUncertainty = 1 / 200 ∧
    framework.uncertaintyFractionValueAt framework.relativeMomentUncertainty = 1 / 1000 ∧
      framework.uncertaintyFractionValueAt framework.tentativeShiftLowerUncertainty = 1 / 500 ∧
        framework.uncertaintyFractionValueAt framework.tentativeShiftUpperUncertainty = 3 / 1000

def PrecisionCalculationAssessment
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.absoluteMomentUncertaintyEstablishedAt
      framework.li7Moment framework.absoluteMomentUncertainty
        framework.selectedRegime ∧
    framework.relativeMomentUncertaintyEstablishedAt
        framework.li7Moment framework.li6Moment
          framework.relativeMomentUncertainty framework.selectedRegime ∧
      framework.unmodeledBroadeningAssumedNotToShiftMinimumAsymmetricallyAt
          framework.li7Curve framework.selectedRegime ∧
        framework.smallSymmetricWidthSupportsTentativeShiftAssessmentAt
          framework.li7Curve framework.tentativeShiftLowerUncertainty
            framework.tentativeShiftUpperUncertainty
            framework.selectedRegime ∧
          framework.ReportedMomentPrecisionAt

/-- Calibration and repeatability estimates, with the source's explicit
assumption about unmodeled asymmetric broadening. -/
def ReportedPrecisionAssessment
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.absoluteMomentUncertaintyEstablishedAt
      framework.li7Moment framework.absoluteMomentUncertainty framework.selectedRegime ∧
    framework.relativeMomentUncertaintyEstablishedAt framework.li7Moment framework.li6Moment
      framework.relativeMomentUncertainty framework.selectedRegime ∧
    framework.unmodeledBroadeningAssumedNotToShiftMinimumAsymmetricallyAt
      framework.li7Curve framework.selectedRegime ∧ framework.ReportedMomentPrecisionAt

def TentativeLineShiftAssessment
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.smallSymmetricWidthSupportsTentativeShiftAssessmentAt framework.li7Curve
    framework.tentativeShiftLowerUncertainty framework.tentativeShiftUpperUncertainty
      framework.selectedRegime

theorem reported_precision_and_tentative_shift_assemble_assessment
    (framework : MolecularBeamResonanceFramework T)
    (reported : framework.ReportedPrecisionAssessment)
    (tentative : framework.TentativeLineShiftAssessment) :
    framework.PrecisionCalculationAssessment :=
  ⟨reported.1, reported.2.1, reported.2.2.1, tentative, reported.2.2.2⟩

theorem precision_assessment_retains_distinct_reported_accuracy_scales
    (framework : MolecularBeamResonanceFramework T)
    (assessment : framework.PrecisionCalculationAssessment) :
    framework.ReportedMomentPrecisionAt ∧
      framework.uncertaintyFractionValueAt framework.relativeMomentUncertainty <
        framework.uncertaintyFractionValueAt framework.absoluteMomentUncertainty := by
  have reported := assessment.2.2.2.2
  refine ⟨reported, ?_⟩
  rw [reported.1, reported.2.1]
  norm_num

/-- The source's tentative judgment about a line-center shift is an
evidential attitude toward a bound, not its physical establishment. -/
def toLineShiftEvidentialContext (framework : MolecularBeamResonanceFramework T) :
    EvidentialStatusContext T.Curve Real T.Regime where
  supportsAt := fun curve bound regime =>
    curve = framework.li7Curve ∧
      bound = framework.uncertaintyFractionValueAt framework.tentativeShiftUpperUncertainty ∧
      framework.smallSymmetricWidthSupportsTentativeShiftAssessmentAt curve
        framework.tentativeShiftLowerUncertainty framework.tentativeShiftUpperUncertainty regime

def toLineShiftEstablishmentContext (framework : MolecularBeamResonanceFramework T) :
    EstablishmentStatusContext Real T.Regime where
  establishedAt := fun bound regime =>
    abs (framework.lineMinimumShiftFractionAt framework.li7Curve regime) <= bound

theorem precision_assessment_retains_tentative_shift_support_at_a_distinct_scale
    (framework : MolecularBeamResonanceFramework T)
    (assessment : framework.PrecisionCalculationAssessment) :
    framework.toLineShiftEvidentialContext.supportsAt framework.li7Curve
      (3 / 1000) framework.selectedRegime ∧
      framework.uncertaintyFractionValueAt framework.relativeMomentUncertainty <
        framework.uncertaintyFractionValueAt framework.tentativeShiftLowerUncertainty ∧
      framework.uncertaintyFractionValueAt framework.tentativeShiftLowerUncertainty <
        framework.uncertaintyFractionValueAt framework.tentativeShiftUpperUncertainty := by
  have scales := assessment.2.2.2.2
  refine ⟨⟨rfl, scales.2.2.2.symm, assessment.2.2.2.1⟩, ?_, ?_⟩
  · rw [scales.2.1, scales.2.2.1]
    norm_num
  · rw [scales.2.2.1, scales.2.2.2]
    norm_num

def LineShapeOpenScope
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  ¬framework.simpleModelDescribesDetailedLineShapeAt
      framework.li7Curve framework.selectedRegime ∧
    framework.detailedLineShapeInteractionsDeferredAt
      framework.li7Curve framework.selectedRegime

def MethodLimitationScope
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  ¬framework.methodMeasuresMomentSignAt
      framework.resonanceProcedure framework.li7Nucleus
        framework.selectedRegime ∧
    framework.angularMomentumKnownAt
        framework.li7Nucleus framework.selectedAngularMomentum
          framework.selectedRegime ∧
      ¬framework.methodMeasuresAngularMomentumAt
        framework.resonanceProcedure framework.li7Nucleus
          framework.selectedRegime

def PrecisionScopeAssessment
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.PrecisionCalculationAssessment ∧
    framework.LineShapeOpenScope ∧ framework.MethodLimitationScope ∧
      framework.EstablishedMolecularMomentPrecision

def EstablishedPrecisionScope
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.EstablishedNuclearMoments ∧ framework.PrecisionScopeAssessment

inductive PrecisionUncertaintySource where
  | absoluteCalibration
  | relativeReproducibility
  | detailedLineShape
deriving DecidableEq, Repr

def selectedPrecisionUncertaintySource
    (source : PrecisionUncertaintySource) : Prop :=
  match source with
  | .absoluteCalibration => True
  | .relativeReproducibility => True
  | .detailedLineShape => False

/--
The paper's precision discussion assesses absolute calibration and relative
reproducibility separately while retaining the unresolved line-shape physics.
The pair of uncertainties is data; none of the required assessment relations
is stored as a proof field.
-/
def toPrecisionUncertaintyAssessmentContext
    (framework : MolecularBeamResonanceFramework T) :
    UncertaintyAssessmentContext
      T.Moment T.Curve (T.Uncertainty × T.Uncertainty)
        PrecisionUncertaintySource T.Regime where
  resultEstablishedAt := fun moment regime =>
    moment = framework.li7Moment /\
      regime = framework.selectedRegime /\
        framework.momentFromGAndSpinCalculatedAt framework.li7GFactor framework.li7Spin
          moment framework.li7Nucleus regime
  uncertaintyAssignedAt := fun uncertainty moment regime =>
    uncertainty =
        (framework.absoluteMomentUncertainty,
          framework.relativeMomentUncertainty) /\
      moment = framework.li7Moment /\
        regime = framework.selectedRegime /\
          framework.absoluteMomentUncertaintyEstablishedAt
              framework.li7Moment framework.absoluteMomentUncertainty
                framework.selectedRegime /\
            framework.relativeMomentUncertaintyEstablishedAt
              framework.li7Moment framework.li6Moment
                framework.relativeMomentUncertainty framework.selectedRegime ∧
              framework.ReportedMomentPrecisionAt
  sourceRelevantAt := fun _source curve moment regime =>
    curve = framework.li7Curve /\
      moment = framework.li7Moment /\
        regime = framework.selectedRegime
  sourceAssessedAt := fun source curve uncertainty moment regime =>
    match source with
    | .absoluteCalibration =>
        curve = framework.li7Curve /\
          uncertainty =
              (framework.absoluteMomentUncertainty,
                framework.relativeMomentUncertainty) /\
            moment = framework.li7Moment /\
              regime = framework.selectedRegime /\
                framework.frequencyCalibrationPerformedAt
                    framework.frequencyCalibration framework.driveFrequency
                      framework.selectedRegime /\
                  framework.homogeneousFieldCalibrationPerformedAt
                      framework.fieldCalibration framework.homogeneousField
                        framework.selectedRegime /\
                    framework.absoluteMomentUncertaintyEstablishedAt
                      framework.li7Moment framework.absoluteMomentUncertainty
                        framework.selectedRegime
    | .relativeReproducibility =>
        curve = framework.li7Curve /\
          uncertainty =
              (framework.absoluteMomentUncertainty,
                framework.relativeMomentUncertainty) /\
            moment = framework.li7Moment /\
              regime = framework.selectedRegime /\
                framework.frequencyStableDuringCurveAt
                    framework.driveFrequency framework.li7PrimaryObservation
                      framework.selectedRegime /\
                  framework.homogeneousFieldReproducibleAt
                      framework.homogeneousField framework.selectedRegime /\
                    framework.resonanceCurveRecordedAt
                        framework.li7Curve framework.li7PrimaryObservation
                          framework.resonanceMinimumSignal
                            framework.selectedRegime /\
                      framework.relativeMomentUncertaintyEstablishedAt
                          framework.li7Moment framework.li6Moment
                            framework.relativeMomentUncertainty
                              framework.selectedRegime /\
                        framework.unmodeledBroadeningAssumedNotToShiftMinimumAsymmetricallyAt
                            framework.li7Curve framework.selectedRegime /\
                          framework.smallSymmetricWidthSupportsTentativeShiftAssessmentAt
                            framework.li7Curve framework.tentativeShiftLowerUncertainty
                              framework.tentativeShiftUpperUncertainty
                                framework.selectedRegime
    | .detailedLineShape => False
  resultStableUnderAssessmentAt :=
    fun curve uncertainty moment regime =>
      curve = framework.li7Curve /\
        uncertainty =
            (framework.absoluteMomentUncertainty,
              framework.relativeMomentUncertainty) /\
          moment = framework.li7Moment /\
            regime = framework.selectedRegime /\
              framework.absoluteMomentUncertaintyEstablishedAt
                  framework.li7Moment framework.absoluteMomentUncertainty
                    framework.selectedRegime /\
                framework.relativeMomentUncertaintyEstablishedAt
                    framework.li7Moment framework.li6Moment
                      framework.relativeMomentUncertainty
                        framework.selectedRegime /\
                  framework.unmodeledBroadeningAssumedNotToShiftMinimumAsymmetricallyAt
                      framework.li7Curve framework.selectedRegime /\
                    framework.smallSymmetricWidthSupportsTentativeShiftAssessmentAt
                      framework.li7Curve framework.tentativeShiftLowerUncertainty
                        framework.tentativeShiftUpperUncertainty
                        framework.selectedRegime
  sourceUnquantifiedAt := fun source curve moment regime =>
    match source with
    | .absoluteCalibration => False
    | .relativeReproducibility => False
    | .detailedLineShape =>
        curve = framework.li7Curve /\
          moment = framework.li7Moment /\
            regime = framework.selectedRegime /\
              Not (framework.simpleModelDescribesDetailedLineShapeAt
                framework.li7Curve framework.selectedRegime) /\
                framework.detailedLineShapeInteractionsDeferredAt
                  framework.li7Curve framework.selectedRegime
  statisticalCoverageLicensedAt := fun _ _ _ => False

theorem established_precision_realizes_open_scoped_uncertainty_assessment
    (framework : MolecularBeamResonanceFramework T)
    (result : framework.EstablishedPrecisionScope) :
    framework.toPrecisionUncertaintyAssessmentContext
      |>.OpenScopedUncertaintyAssessmentAt
        selectedPrecisionUncertaintySource framework.li7Curve
          (framework.absoluteMomentUncertainty,
            framework.relativeMomentUncertainty)
          framework.li7Moment framework.selectedRegime := by
  rcases result with ⟨moments, precision, lineShape, _methodScope⟩
  have calculated :=
    framework
      |>.established_nuclear_moments_retain_li7_assignment_and_calculated_estimate
        moments
  rcases moments.1.1.2.1 with
    ⟨_scan, frequencyCalibration, stableFrequency, fieldCalibration,
      fieldReproducible, _minimum6, _minimum7, _minimumF, _curve6,
        curve7, _curveF⟩
  rcases precision with
    ⟨absolute, relative, broadeningAssumption, shiftBound, reportedPrecision⟩
  rcases lineShape with ⟨notSimpleLineShape, deferredLineShape⟩
  have selectedSources :
      framework.toPrecisionUncertaintyAssessmentContext
        |>.SelectedSourcesAssessedAt
          selectedPrecisionUncertaintySource framework.li7Curve
            (framework.absoluteMomentUncertainty,
              framework.relativeMomentUncertainty)
            framework.li7Moment framework.selectedRegime := by
    constructor
    · constructor
      · exact ⟨.absoluteCalibration, trivial⟩
      · intro _source _selected
        exact ⟨rfl, rfl, rfl⟩
    · intro source selected
      cases source with
      | absoluteCalibration =>
          exact
            ⟨rfl, rfl, rfl, rfl, frequencyCalibration,
              fieldCalibration, absolute⟩
      | relativeReproducibility =>
          exact
            ⟨rfl, rfl, rfl, rfl, stableFrequency, fieldReproducible,
              curve7, relative, broadeningAssumption, shiftBound⟩
      | detailedLineShape =>
          exact False.elim selected
  have scopedAssessment :
      framework.toPrecisionUncertaintyAssessmentContext
        |>.ScopedUncertaintyAssessmentAt
          selectedPrecisionUncertaintySource framework.li7Curve
            (framework.absoluteMomentUncertainty,
              framework.relativeMomentUncertainty)
            framework.li7Moment framework.selectedRegime :=
    ⟨⟨rfl, rfl, calculated.2⟩,
      ⟨rfl, rfl, rfl, absolute, relative, reportedPrecision⟩,
      selectedSources,
      ⟨rfl, rfl, rfl, rfl, absolute, relative, broadeningAssumption,
        shiftBound⟩⟩
  exact
    ⟨scopedAssessment,
      ⟨.detailedLineShape, ⟨rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl, notSimpleLineShape, deferredLineShape⟩⟩⟩

theorem established_moments_and_qualifications_retain_precision_scope
    (framework : MolecularBeamResonanceFramework T)
    (moments : framework.EstablishedNuclearMoments)
    (assessment : framework.PrecisionScopeAssessment) :
    framework.EstablishedPrecisionScope :=
  ⟨moments, assessment⟩

theorem precision_scope_retains_open_line_shape_and_method_limitations
    (framework : MolecularBeamResonanceFramework T)
    (result : framework.EstablishedPrecisionScope) :
    framework.LineShapeOpenScope ∧ framework.MethodLimitationScope := by
  exact ⟨result.2.2.1, result.2.2.2.1⟩

theorem established_precision_retains_the_molecular_high_field_error_bound
    (framework : MolecularBeamResonanceFramework T) (result : framework.EstablishedPrecisionScope) :
    framework.EstablishedMolecularMomentPrecision :=
  result.2.2.2.2

/-! ## Qualified theoretical discussion -/

def DirectHyperfineComparison
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.directAndHyperfineRatiosComparedAt
      framework.directLithiumMomentRatio framework.hyperfineLithiumMomentRatio
        framework.selectedRegime ∧
    framework.lithiumRatioDiscrepancyObservedAt
        framework.directLithiumMomentRatio framework.hyperfineLithiumMomentRatio
      framework.selectedRegime

def AlternativeInterpretationScope
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.physicalEffectProposedAt framework.selectedRegime ∧
    framework.experimentalErrorProposedAt framework.selectedRegime ∧
      framework.comparisonAlternativesDistinctAt framework.selectedRegime

def UnresolvedComparisonScope
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  ¬framework.physicalEffectUniquelySelectedAt framework.selectedRegime ∧
    ¬framework.experimentalErrorUniquelySelectedAt
        framework.selectedRegime ∧
      framework.furtherWorkRequiredAt framework.selectedRegime

def DiscussionOpenScope
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.AlternativeInterpretationScope ∧
    framework.UnresolvedComparisonScope

def ModelComparisonScope
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.alphaParticleModelMoreSatisfactoryAt framework.selectedRegime ∧
    ¬framework.modelImprovementKnownNonaccidentalAt framework.selectedRegime ∧
      framework.otherTheoryDifferencesWithinClaimedAccuracyAt
        framework.selectedRegime

def DiscussionAssessment
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.DirectHyperfineComparison ∧
    framework.DiscussionOpenScope ∧ framework.ModelComparisonScope

def EstablishedQualifiedDiscussion
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.EstablishedPrecisionScope ∧
    framework.DiscussionAssessment ∧
      framework.LithiumDiscrepancyOpenAlternatives

theorem comparison_retains_open_physical_and_error_alternatives
    (framework : MolecularBeamResonanceFramework T)
    (scope : framework.EstablishedPrecisionScope)
    (assessment : framework.DiscussionAssessment) :
    framework.EstablishedQualifiedDiscussion := by
  have openAlternatives : framework.LithiumDiscrepancyOpenAlternatives :=
    ⟨⟨by decide, assessment.2.1.1.2.2⟩,
      assessment.2.1.1.1, assessment.2.1.1.2.1,
        assessment.2.1.2.1, assessment.2.1.2.2.1⟩
  exact ⟨scope, assessment, openAlternatives⟩

theorem qualified_discussion_retains_open_and_model_comparison_scope
    (framework : MolecularBeamResonanceFramework T)
    (result : framework.EstablishedQualifiedDiscussion) :
    framework.DiscussionOpenScope ∧ framework.ModelComparisonScope := by
  exact result.2.1.2

theorem qualified_discussion_separates_interpretation_from_open_obligation
    (framework : MolecularBeamResonanceFramework T)
    (result : framework.EstablishedQualifiedDiscussion) :
    framework.AlternativeInterpretationScope ∧
      framework.UnresolvedComparisonScope :=
  result.2.1.2.1

def CompleteRabiConclusion
    (framework : MolecularBeamResonanceFramework T) : Prop :=
  framework.EstablishedResonanceDynamics ∧
    framework.EstablishedBeamResonanceReadout ∧
      framework.EstablishedCalibratedResonanceObservation ∧
        framework.EstablishedNuclearMoments ∧
          framework.AssignedLi7MomentRepresentation ∧
            framework.RecordedLi7MomentEstimate ∧
              framework.EstablishedPrecisionScope ∧
                framework.EstablishedQualifiedDiscussion

def withPhysicalMomentRelation
    (framework : MolecularBeamResonanceFramework T)
    (relation : T.Nucleus -> T.Moment -> T.Regime -> Prop) :
    MolecularBeamResonanceFramework T :=
  { framework with physicalMomentEstablishedAt := relation }

theorem complete_result_does_not_depend_on_exact_moment_possession
    (framework : MolecularBeamResonanceFramework T)
    (relation : T.Nucleus -> T.Moment -> T.Regime -> Prop) :
    (framework.withPhysicalMomentRelation relation).CompleteRabiConclusion ↔
      framework.CompleteRabiConclusion :=
  Iff.rfl

def withLineMinimumShiftFraction
    (framework : MolecularBeamResonanceFramework T)
    (shift : T.Curve -> T.Regime -> Real) : MolecularBeamResonanceFramework T :=
  { framework with lineMinimumShiftFractionAt := shift }

theorem complete_result_does_not_establish_the_actual_line_shift
    (framework : MolecularBeamResonanceFramework T)
    (shift : T.Curve -> T.Regime -> Real) :
    (framework.withLineMinimumShiftFraction shift).CompleteRabiConclusion ↔
      framework.CompleteRabiConclusion :=
  Iff.rfl

/-- Only the independent shift is varied, not a complete molecular model.
The supported judgment is retained while the actual bound fails. -/
theorem tentative_shift_support_is_not_a_certified_actual_bound
    (framework : MolecularBeamResonanceFramework T)
    (assessment : framework.PrecisionCalculationAssessment) :
    let alternative := framework.withLineMinimumShiftFraction (fun _ _ => 1 / 250)
    alternative.toLineShiftEvidentialContext.supportsAt framework.li7Curve
      (3 / 1000) framework.selectedRegime ∧
      ¬alternative.toLineShiftEstablishmentContext.establishedAt
        (3 / 1000) framework.selectedRegime := by
  refine ⟨(framework.precision_assessment_retains_tentative_shift_support_at_a_distinct_scale
    assessment).1, ?_⟩
  change ¬abs (1 / 250 : Real) <= 3 / 1000
  norm_num

/-- This isolates the possession relation. An arbitrary alternative is not
asserted to satisfy every separately supplied dynamics/calibration model. -/
theorem recorded_estimate_allows_a_distinct_physical_moment
    (framework : MolecularBeamResonanceFramework T)
    (recorded : framework.RecordedLi7MomentEstimate)
    (other : T.Moment) (distinct : other ≠ framework.li7Moment) :
    let alternative := framework.withPhysicalMomentRelation
      (fun nucleus moment regime => nucleus = framework.li7Nucleus ∧
        moment = other ∧ regime = framework.selectedRegime)
    alternative.RecordedLi7MomentEstimate ∧
      alternative.physicalMomentEstablishedAt framework.li7Nucleus other framework.selectedRegime ∧
      ¬alternative.toOperationalValueContext.OperationallyEstablishedValueAt
        framework.selectedAgent framework.li7PrimaryObservation framework.li7Nucleus
          framework.li7MomentFormula framework.li7MomentQuantity framework.li7Moment
            framework.li7Moment framework.liClMolecule framework.selectedRegime := by
  refine ⟨recorded, ⟨rfl, rfl, rfl⟩, ?_⟩
  intro established
  rcases established.2 with ⟨_quantity, _nucleus, _molecule, _assignedNucleus, equal, _regime⟩
  exact distinct equal.symm

theorem all_routes_establish_complete_rabi_conclusion
    (framework : MolecularBeamResonanceFramework T)
    (dynamics : framework.EstablishedResonanceDynamics)
    (readout : framework.EstablishedBeamResonanceReadout)
    (observation : framework.EstablishedCalibratedResonanceObservation)
    (moments : framework.EstablishedNuclearMoments)
    (representation : framework.AssignedLi7MomentRepresentation)
    (operationalValue : framework.RecordedLi7MomentEstimate)
    (scope : framework.EstablishedPrecisionScope)
    (discussion : framework.EstablishedQualifiedDiscussion) :
    framework.CompleteRabiConclusion :=
  ⟨dynamics, readout, observation, moments, representation,
    operationalValue, scope, discussion⟩

/-! ## Shared resonant-transition spectroscopy adapter

The response still describes a selected sublevel pair. The detector predicate
records some population-weighted multiplet reorientation, not equality of its
signal loss with that pair's probability or identification of that pair.
-/

def toResonantTransitionSpectroscopyContext
    (framework : MolecularBeamResonanceFramework T) :
    ResonantTransitionSpectroscopyContext
      T.Molecule T.State T.Field T.Frequency T.Probability T.Signal T.Moment
        T.Regime where
  selectedSystem := framework.liClMolecule
  selectedInitialState := framework.initialMagneticState
  selectedFinalState := framework.finalMagneticState
  selectedDrive := framework.oscillatingField
  selectedDriveFrequency := framework.driveFrequency
  selectedCharacteristicFrequency := framework.larmorFrequency
  selectedResponseProbability := framework.transitionProbability
  selectedResonanceReadout := framework.resonanceMinimumSignal
  selectedSpectroscopicQuantity := framework.li7Moment
  selectedRegime := framework.selectedRegime
  statesDistinctAt := fun initial final system regime =>
    system = framework.liClMolecule ∧
      framework.statesDistinctAt initial final regime
  controlledDriveAppliedAt := fun drive system regime =>
    framework.oscillatingFieldAppliedPerpendicularAt
        drive framework.homogeneousField framework.resonanceRegion system
          regime ∧
      framework.oscillatingFieldWeakRelativeToAt
        drive framework.homogeneousField system regime
  characteristicFrequencyCalculatedAt :=
    fun frequency initial final system regime =>
      initial = framework.initialMagneticState ∧
        final = framework.finalMagneticState ∧
          system = framework.liClMolecule ∧
            framework.larmorRelationCalculatedAt
              framework.li7Nucleus framework.selectedAngularMomentum
                framework.selectedHomogeneousFieldValue frequency regime
  drivenResponseCalculatedAt :=
    fun probability initial final drive frequency system regime =>
      framework.weakOscillatingTransitionCalculatedAt
        initial final drive frequency probability system regime
  responseRepresentsTransitionAt :=
    framework.calculatedProbabilityRepresentsTransitionAt
  driveResonantWithCharacteristicAt :=
    fun driveFrequency characteristicFrequency system regime =>
      framework.onResonanceReorientationCumulativeAt
        driveFrequency characteristicFrequency system regime
  transitionReadoutEstablishedAt :=
    fun probability readout system regime =>
      probability = framework.transitionProbability ∧
        framework.failedRefocusingLowersDetectorSignalAt
            system framework.refocusedSignal readout regime ∧
          framework.detectorMinimumIndicatesSomeMultipletTransitionAt
            readout system regime
  readoutLocatesResonanceAt :=
    fun readout driveFrequency characteristicFrequency system regime =>
      framework.resonanceMinimumObservedAt
          framework.li7PrimaryObservation system readout regime ∧
        framework.fixedFrequencyFieldScanPerformedAt
            driveFrequency framework.homogeneousField
              framework.resonanceApparatus regime ∧
          framework.onResonanceReorientationCumulativeAt
            driveFrequency characteristicFrequency system regime
  spectroscopicQuantityExtractedAt :=
    fun readout characteristicFrequency quantity system regime =>
      framework.resonanceMinimumObservedAt
          framework.li7PrimaryObservation system readout regime ∧
        framework.larmorRelationCalculatedAt
            framework.li7Nucleus framework.selectedAngularMomentum
              framework.selectedHomogeneousFieldValue
                characteristicFrequency regime ∧
          framework.observationAssignedToNucleusAt
              framework.li7PrimaryObservation framework.li7Nucleus regime ∧
            framework.momentFromGAndSpinCalculatedAt
                framework.li7GFactor framework.li7Spin quantity
                  framework.li7Nucleus regime ∧
              framework.Li7MomentFormulaValueBearing

def resonantTransitionSpectroscopyModel
    (framework : MolecularBeamResonanceFramework T) :
    ResonantTransitionSpectroscopyModel
      T.Molecule T.State T.Field T.Frequency T.Probability T.Signal T.Moment
        T.Regime :=
  framework.toResonantTransitionSpectroscopyContext.selectedModel

theorem resonant_transition_spectroscopy_model_retains_paper_semantics
    (framework : MolecularBeamResonanceFramework T) :
    framework.toResonantTransitionSpectroscopyContext
      |>.SelectedResonantTransitionSpectroscopySemanticsAt
        framework.resonantTransitionSpectroscopyModel := by
  rfl

/--
The paper's distinct magnetic states and applied weak perpendicular drive
realize the exact shared setup before any Larmor-frequency, transition,
detector, or moment calculation is used.
-/
theorem resonance_dynamics_setup_realizes_shared_selected_transition_setup
    (framework : MolecularBeamResonanceFramework T)
    (setup : framework.ResonanceDynamicsSetup) :
    framework.toResonantTransitionSpectroscopyContext
      |>.SelectedControlledTransitionSetupAt
        framework.resonantTransitionSpectroscopyModel := by
  rcases setup with
    ⟨distinct, _carrier, _angularMomentum, _homogeneousField,
      driveApplied, weakDrive⟩
  exact
    ⟨framework
        |>.resonant_transition_spectroscopy_model_retains_paper_semantics,
      ⟨⟨rfl, distinct⟩, driveApplied, weakDrive⟩⟩

theorem rabi_spectroscopy_stages_make_shared_route_applicable
    (framework : MolecularBeamResonanceFramework T)
    (dynamics : framework.EstablishedResonanceDynamics)
    (readout : framework.EstablishedBeamResonanceReadout)
    (observation : framework.EstablishedCalibratedResonanceObservation)
    (moments : framework.EstablishedNuclearMoments)
    (representation : framework.AssignedLi7MomentRepresentation) :
    framework.toResonantTransitionSpectroscopyContext
      |>.ResonantTransitionSpectroscopyRouteApplicableAt
        framework.resonantTransitionSpectroscopyModel := by
  rcases dynamics with
    ⟨dynamicsSetup, dynamicsOutput, dynamicsCalculation⟩
  have sharedSelectedSetup :=
    framework
      |>.resonance_dynamics_setup_realizes_shared_selected_transition_setup
        dynamicsSetup
  rcases dynamicsSetup with
    ⟨cachedDistinct, carrier, angularMomentum, homogeneousField,
      cachedDriveApplied, cachedWeakDrive⟩
  rcases dynamicsOutput with
    ⟨_cachedLarmor, _cachedRotating, _cachedResponseCalculated,
      _cachedResponseRepresents, _cachedHigherSpin, _cachedResonant,
      _cachedOffResonance, _cachedDecomposition, _cachedSignInsensitive,
        _cachedFormula⟩
  rcases readout with
    ⟨readoutSetup, _cachedReadoutOutput, readoutCalculation⟩
  rcases readoutSetup with
    ⟨_cachedDynamics, regions, firstDeflection, matchedGradients,
      strongPathField⟩
  rcases observation with
    ⟨observationSetup, _cachedObservationOutput, _operational,
      _performed, observationCalculation⟩
  rcases observationSetup with
    ⟨_cachedReadout, operationalSetup, apparatusAligned,
      weakeningCriterion, baselineRefocusing⟩
  rcases moments.2 with
    ⟨_ratio6, _ratio7, _ratioF, _nuclear, _notMolecular,
      _same6, _same7, _sameF, _abundance, _requires6, _requires7,
        _requiresF, _assigned6, assigned7, _assignedF, _g6, _g7, _gF,
          _spin6, _spin7, _spinF, _moment6, moment7, _momentF, _formula⟩
  let shared := framework.toResonantTransitionSpectroscopyContext
  have sharedTransition :
      shared.TransitionCalculationAt
        framework.resonantTransitionSpectroscopyModel := by
    intro setupFromShared
    rcases setupFromShared with
      ⟨⟨_selectedSystem, distinct⟩, driveApplied, weakDrive⟩
    have localSetup : framework.ResonanceDynamicsSetup :=
      ⟨distinct, carrier, angularMomentum, homogeneousField,
        driveApplied, weakDrive⟩
    rcases dynamicsCalculation localSetup with
      ⟨larmor, _rotating, responseCalculated, responseRepresents,
        _higherSpin, _resonant, _offResonance, _decomposition,
          _signInsensitive, _formula⟩
    have transitionFacts :
        (framework.initialMagneticState = framework.initialMagneticState ∧
          framework.finalMagneticState = framework.finalMagneticState ∧
            framework.liClMolecule = framework.liClMolecule ∧
              framework.larmorRelationCalculatedAt
                framework.li7Nucleus framework.selectedAngularMomentum
                  framework.selectedHomogeneousFieldValue
                    framework.larmorFrequency framework.selectedRegime) ∧
          framework.weakOscillatingTransitionCalculatedAt
              framework.initialMagneticState framework.finalMagneticState
                framework.oscillatingField framework.driveFrequency
                  framework.transitionProbability framework.liClMolecule
                    framework.selectedRegime ∧
            framework.calculatedProbabilityRepresentsTransitionAt
              framework.transitionProbability framework.initialMagneticState
                framework.finalMagneticState framework.liClMolecule
                  framework.selectedRegime :=
      ⟨⟨rfl, rfl, rfl, larmor⟩,
        responseCalculated, responseRepresents⟩
    change
      (framework.initialMagneticState = framework.initialMagneticState ∧
        framework.finalMagneticState = framework.finalMagneticState ∧
          framework.liClMolecule = framework.liClMolecule ∧
            framework.larmorRelationCalculatedAt
              framework.li7Nucleus framework.selectedAngularMomentum
                framework.selectedHomogeneousFieldValue
                  framework.larmorFrequency framework.selectedRegime) ∧
        framework.weakOscillatingTransitionCalculatedAt
            framework.initialMagneticState framework.finalMagneticState
              framework.oscillatingField framework.driveFrequency
                framework.transitionProbability framework.liClMolecule
                  framework.selectedRegime ∧
          framework.calculatedProbabilityRepresentsTransitionAt
            framework.transitionProbability framework.initialMagneticState
              framework.finalMagneticState framework.liClMolecule
                framework.selectedRegime
    exact transitionFacts
  have sharedReadout :
      shared.ResonanceReadoutCalculationAt
        framework.resonantTransitionSpectroscopyModel := by
    intro transitionFromShared
    rcases transitionFromShared with
      ⟨transitionSetupFromShared, larmorFromShared,
        responseFromShared, representationFromShared⟩
    rcases transitionSetupFromShared with
      ⟨⟨_selectedSystem, distinct⟩, driveApplied, weakDrive⟩
    rcases larmorFromShared with
      ⟨_initialState, _finalState, _system, larmor⟩
    have localDynamicsSetup : framework.ResonanceDynamicsSetup :=
      ⟨distinct, carrier, angularMomentum, homogeneousField,
        driveApplied, weakDrive⟩
    rcases dynamicsCalculation localDynamicsSetup with
      ⟨_replayedLarmor, rotating, _replayedResponse,
        _replayedRepresentation, higherSpin, resonant, offResonance,
          decomposition, signInsensitive, formulas⟩
    have localDynamicsOutput : framework.ResonanceDynamicsOutput :=
      ⟨larmor, rotating, responseFromShared, representationFromShared,
        higherSpin, resonant, offResonance, decomposition,
          signInsensitive, formulas⟩
    have localDynamics : framework.EstablishedResonanceDynamics :=
      ⟨localDynamicsSetup, localDynamicsOutput, dynamicsCalculation⟩
    have localReadoutSetup : framework.BeamReadoutSetup :=
      ⟨localDynamics, regions, firstDeflection, matchedGradients,
        strongPathField⟩
    rcases framework.beam_model_inputs_derive_the_actual_readout_output localReadoutSetup
        (readoutCalculation localReadoutSetup) with
      ⟨unchanged, velocityDistribution, localized, projectionChange,
        failedRefocusing, lowerSignal, transitionIndicated⟩
    have localReadoutOutput : framework.BeamReadoutOutput :=
      ⟨unchanged, velocityDistribution, localized, projectionChange,
        failedRefocusing, lowerSignal, transitionIndicated⟩
    have localReadout : framework.EstablishedBeamResonanceReadout :=
      ⟨localReadoutSetup, localReadoutOutput, readoutCalculation⟩
    have localObservationSetup : framework.CalibratedObservationSetup :=
      ⟨localReadout, operationalSetup, apparatusAligned,
        weakeningCriterion, baselineRefocusing⟩
    rcases observationCalculation localObservationSetup with
      ⟨fieldScan, _frequencyCalibration, _frequencyStable,
        _fieldCalibration, _fieldReproducible, _li6Minimum, li7Minimum,
          _f19Minimum, _li6Curve, _li7Curve, _f19Curve⟩
    have readoutFacts :
        framework.onResonanceReorientationCumulativeAt
            framework.driveFrequency framework.larmorFrequency
              framework.liClMolecule framework.selectedRegime ∧
          (framework.transitionProbability = framework.transitionProbability ∧
            framework.failedRefocusingLowersDetectorSignalAt
                framework.liClMolecule framework.refocusedSignal
                  framework.resonanceMinimumSignal framework.selectedRegime ∧
              framework.detectorMinimumIndicatesSomeMultipletTransitionAt
                framework.resonanceMinimumSignal framework.liClMolecule
                  framework.selectedRegime) ∧
            framework.resonanceMinimumObservedAt
                framework.li7PrimaryObservation framework.liClMolecule
                  framework.resonanceMinimumSignal framework.selectedRegime ∧
              framework.fixedFrequencyFieldScanPerformedAt
                  framework.driveFrequency framework.homogeneousField
                    framework.resonanceApparatus framework.selectedRegime ∧
                framework.onResonanceReorientationCumulativeAt
                  framework.driveFrequency framework.larmorFrequency
                    framework.liClMolecule framework.selectedRegime :=
      ⟨resonant, ⟨rfl, lowerSignal, transitionIndicated.1⟩,
        li7Minimum, fieldScan, resonant⟩
    change
      framework.onResonanceReorientationCumulativeAt
          framework.driveFrequency framework.larmorFrequency
            framework.liClMolecule framework.selectedRegime ∧
        (framework.transitionProbability = framework.transitionProbability ∧
          framework.failedRefocusingLowersDetectorSignalAt
              framework.liClMolecule framework.refocusedSignal
                framework.resonanceMinimumSignal framework.selectedRegime ∧
            framework.detectorMinimumIndicatesSomeMultipletTransitionAt
              framework.resonanceMinimumSignal framework.liClMolecule
                framework.selectedRegime) ∧
          framework.resonanceMinimumObservedAt
              framework.li7PrimaryObservation framework.liClMolecule
                framework.resonanceMinimumSignal framework.selectedRegime ∧
            framework.fixedFrequencyFieldScanPerformedAt
                framework.driveFrequency framework.homogeneousField
                  framework.resonanceApparatus framework.selectedRegime ∧
              framework.onResonanceReorientationCumulativeAt
                framework.driveFrequency framework.larmorFrequency
                  framework.liClMolecule framework.selectedRegime
    exact readoutFacts
  have sharedQuantity :
      shared.QuantityExtractionCalculationAt
        framework.resonantTransitionSpectroscopyModel := by
    intro readoutFromShared
    rcases readoutFromShared with
      ⟨drivenFromShared, _resonant, _transitionReadout,
        locatedFromShared⟩
    rcases drivenFromShared with
      ⟨_transitionSetup, larmorFromShared, _response, _representation⟩
    rcases larmorFromShared with
      ⟨_initialState, _finalState, _system, larmor⟩
    rcases locatedFromShared with
      ⟨li7Minimum, _fieldScan, _resonance⟩
    have quantityFacts :
        framework.resonanceMinimumObservedAt
            framework.li7PrimaryObservation framework.liClMolecule
              framework.resonanceMinimumSignal framework.selectedRegime ∧
          framework.larmorRelationCalculatedAt
              framework.li7Nucleus framework.selectedAngularMomentum
                framework.selectedHomogeneousFieldValue
                  framework.larmorFrequency framework.selectedRegime ∧
            framework.observationAssignedToNucleusAt
                framework.li7PrimaryObservation framework.li7Nucleus
                  framework.selectedRegime ∧
              framework.momentFromGAndSpinCalculatedAt
                  framework.li7GFactor framework.li7Spin framework.li7Moment
                    framework.li7Nucleus framework.selectedRegime ∧
                framework.Li7MomentFormulaValueBearing :=
      ⟨li7Minimum, larmor, assigned7, moment7,
        representation.1⟩
    change
      framework.resonanceMinimumObservedAt
          framework.li7PrimaryObservation framework.liClMolecule
            framework.resonanceMinimumSignal framework.selectedRegime ∧
        framework.larmorRelationCalculatedAt
            framework.li7Nucleus framework.selectedAngularMomentum
              framework.selectedHomogeneousFieldValue framework.larmorFrequency
                framework.selectedRegime ∧
          framework.observationAssignedToNucleusAt
              framework.li7PrimaryObservation framework.li7Nucleus
                framework.selectedRegime ∧
            framework.momentFromGAndSpinCalculatedAt
                framework.li7GFactor framework.li7Spin framework.li7Moment
                  framework.li7Nucleus framework.selectedRegime ∧
              framework.Li7MomentFormulaValueBearing
    exact quantityFacts
  exact
    shared.setup_and_calculations_make_route_applicable
      sharedSelectedSetup sharedTransition sharedReadout sharedQuantity

/-- Preserve the existing complete-result API through the narrower stage adapter. -/
theorem complete_rabi_result_makes_shared_spectroscopy_route_applicable
    (framework : MolecularBeamResonanceFramework T)
    (complete : framework.CompleteRabiConclusion) :
    framework.toResonantTransitionSpectroscopyContext
      |>.ResonantTransitionSpectroscopyRouteApplicableAt
        framework.resonantTransitionSpectroscopyModel :=
  framework.rabi_spectroscopy_stages_make_shared_route_applicable
    complete.1 complete.2.1 complete.2.2.1 complete.2.2.2.1
      complete.2.2.2.2.1

/-- The raw Rabi route retained by the source-sensitive explanation. -/
def rabiResonantSpectroscopyDerivationObtains
    (framework : MolecularBeamResonanceFramework T) :
    RabiResonantSpectroscopyDerivation -> Prop
  | .singleRegionGradientRefocusingAndCrossMoleculeMomentExtraction =>
      framework.ResonanceDynamicsSetup ∧
        framework.ResonanceDynamicsCalculation ∧
          framework.BeamReadoutConditions ∧
            framework.BeamReadoutCalculation ∧
              framework.CalibratedObservationConditions ∧
                framework.CalibrationAndObservationCalculation ∧
                  framework.NuclearMomentInferenceConditions ∧
                    framework.NuclearMomentInferenceCalculation ∧
                      framework.Li7FormulaConditions

/-!
Rabi's source route starts before every established spectroscopy stage. The
calculations are applied in paper order to the weak-drive setup, gradient
refocusing conditions, calibrated observation, cross-molecule assignment,
and accepted Li-7 formula before the common source explanation is invoked.
-/
theorem
    single_region_refocusing_realizes_source_structural_spectroscopy_explanation
    (framework : MolecularBeamResonanceFramework T)
    (dynamicsSetup : framework.ResonanceDynamicsSetup)
    (dynamicsCalculation : framework.ResonanceDynamicsCalculation)
    (readoutConditions : framework.BeamReadoutConditions)
    (readoutCalculation : framework.BeamReadoutCalculation)
    (observationConditions : framework.CalibratedObservationConditions)
    (observationCalculation :
      framework.CalibrationAndObservationCalculation)
    (momentConditions : framework.NuclearMomentInferenceConditions)
    (momentCalculation : framework.NuclearMomentInferenceCalculation)
    (formulaConditions : framework.Li7FormulaConditions) :
    framework.toResonantTransitionSpectroscopyContext
      |>.RouteSourceStructuralResonantTransitionSpectroscopyExplanationAt
        framework.resonantTransitionSpectroscopyModel
          .singleRegionGradientRefocusingAndCrossMoleculeMomentExtraction
            framework.rabiResonantSpectroscopyDerivationObtains := by
  have dynamics :=
    framework.larmor_and_transition_calculations_establish_resonance_dynamics
      dynamicsSetup dynamicsCalculation
  have readoutSetup : framework.BeamReadoutSetup :=
    ⟨dynamics, readoutConditions⟩
  have readout :=
    framework
      |>.matched_gradients_and_projection_change_establish_detector_minimum
        readoutSetup readoutCalculation
  have observationSetup : framework.CalibratedObservationSetup :=
    ⟨readout, observationConditions⟩
  have observation :=
    framework
      |>.aligned_apparatus_and_calibrations_establish_observed_resonances
        observationSetup observationCalculation
  have momentSetup : framework.NuclearMomentInferenceSetup :=
    ⟨observation, momentConditions⟩
  have moments :=
    framework
      |>.cross_molecule_resonances_and_known_spins_establish_nuclear_moments
        momentSetup momentCalculation
  have formulaSetup : framework.Li7FormulaSetup :=
    ⟨moments, formulaConditions⟩
  have representation :=
    framework
      |>.calculated_li7_moment_realizes_assigned_quantity_representation
        formulaSetup
  have applicable :=
    framework.rabi_spectroscopy_stages_make_shared_route_applicable
      dynamics readout observation moments representation
  have sourceRealized :
      framework.rabiResonantSpectroscopyDerivationObtains
        .singleRegionGradientRefocusingAndCrossMoleculeMomentExtraction :=
    ⟨dynamicsSetup, dynamicsCalculation, readoutConditions,
      readoutCalculation, observationConditions, observationCalculation,
        momentConditions, momentCalculation, formulaConditions⟩
  exact
    framework.toResonantTransitionSpectroscopyContext
      |>.source_derivation_and_applicable_route_realize_source_structural_resonant_spectroscopy_explanation
        .singleRegionGradientRefocusingAndCrossMoleculeMomentExtraction
          framework.rabiResonantSpectroscopyDerivationObtains sourceRealized
            applicable

theorem complete_rabi_result_realizes_shared_resonant_spectroscopy
    (framework : MolecularBeamResonanceFramework T)
    (complete : framework.CompleteRabiConclusion) :
    framework.toResonantTransitionSpectroscopyContext
      |>.EstablishedResonantTransitionSpectroscopyAt
        framework.resonantTransitionSpectroscopyModel :=
  framework.toResonantTransitionSpectroscopyContext
    |>.applicable_route_establishes_resonant_transition_spectroscopy
      (framework
        |>.complete_rabi_result_makes_shared_spectroscopy_route_applicable
          complete)

/--
Physical Review 55 pp. 527-534 also exhibit the direct shared stopping point:
the selected LiCl transition, detector-minimum resonance readout, and Li-7
moment extraction hold together on one spectroscopy model.
-/
theorem complete_rabi_result_exhibits_nonvacuous_shared_resonant_spectroscopy
    (framework : MolecularBeamResonanceFramework T)
    (complete : framework.CompleteRabiConclusion) :
    framework.resonantTransitionSpectroscopyModel
      |>.NonvacuousResonantTransitionSpectroscopyAt :=
  framework.toResonantTransitionSpectroscopyContext
    |>.established_spectroscopy_exhibits_nonvacuous_resonant_transition_spectroscopy
      (framework
        |>.complete_rabi_result_realizes_shared_resonant_spectroscopy
          complete)

/-- Rabi's actual weak-field transition supplies the normalized outcome pair
for the same nonvacuous LiCl spectroscopy and Li-7 extraction route. -/
theorem complete_rabi_result_exhibits_normalized_shared_resonant_spectroscopy
    (framework : MolecularBeamResonanceFramework T)
    (complete : framework.CompleteRabiConclusion) :
    framework.resonantTransitionSpectroscopyModel
      |>.NonvacuousNormalizedResonantTransitionSpectroscopyAt
        framework.selectedResonanceFormulaReadout.selectedTransitionOutcomeReadout :=
  ⟨framework
      |>.complete_rabi_result_exhibits_nonvacuous_shared_resonant_spectroscopy
        complete,
    framework
      |>.established_resonance_dynamics_realizes_normalized_transition_outcomes
        complete.1⟩

/--
The completed shared spectroscopy route reaches operational access only
through Rabi's calibrated apparatus facts. The extracted `T.Moment` value is
not identified with the accessed `T.Quantity`; the paper-local bridge relates
the Li-7 moment value to the Li-7 moment quantity.

Primary-source anchors: Physical Review 55 pp. 527-534, especially the
calibrated resonance minima and magnetic-moment extraction.
-/
theorem complete_rabi_shared_spectroscopy_realizes_li7_moment_operational_access
    (framework : MolecularBeamResonanceFramework T)
    (complete : framework.CompleteRabiConclusion) :
    framework.Li7MomentOperationallyAccessible := by
  apply
    framework.toResonantTransitionSpectroscopyContext
      |>.established_spectroscopy_with_operational_access_semantics_realizes_access
        framework.toOperationalAccessContext framework.selectedAgent
          framework.li7MomentQuantity
          (framework.complete_rabi_result_realizes_shared_resonant_spectroscopy
            complete)
  intro _extractedMoment
  exact complete.2.2.1.2.2.1

def toResonantTransitionSpectroscopyInterpretation
    (framework : MolecularBeamResonanceFramework T) :
    ResonantTransitionSpectroscopyInterpretation
      RabiSpectroscopyTheory RabiSpectroscopyWorld
        T.Molecule T.State T.Field T.Frequency T.Probability T.Signal T.Moment
          T.Regime where
  theoryUsesSpectroscopyModel := fun theory model =>
    theory = .molecularBeamMagneticResonance ∧
      model = framework.resonantTransitionSpectroscopyModel
  spectroscopyModelRepresentsWorld := fun model world =>
    world = .lithiumBeamResonanceApparatus ∧
      model = framework.resonantTransitionSpectroscopyModel
  theoryClaim := fun theory model claim =>
    theory = .molecularBeamMagneticResonance ∧
      model = framework.resonantTransitionSpectroscopyModel ∧
        (framework.toResonantTransitionSpectroscopyContext
          |>.ClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .lithiumBeamResonanceApparatus ∧
      model = framework.resonantTransitionSpectroscopyModel ∧
        (framework.toResonantTransitionSpectroscopyContext
          |>.ClaimHoldsAt model claim)

theorem rabi_spectroscopy_model_inputs_establish_theory_model_grounding
    (framework : MolecularBeamResonanceFramework T)
    (setup : framework.ResonanceDynamicsSetup) :
    framework.toResonantTransitionSpectroscopyContext
      |>.TheoryModelGroundingAt
        framework.toResonantTransitionSpectroscopyInterpretation
          .molecularBeamMagneticResonance
          .lithiumBeamResonanceApparatus
          framework.resonantTransitionSpectroscopyModel := by
  let shared := framework.toResonantTransitionSpectroscopyContext
  apply shared.theory_model_inputs_establish_grounding
    framework.toResonantTransitionSpectroscopyInterpretation
  · exact
      framework
        |>.resonance_dynamics_setup_realizes_shared_selected_transition_setup
          setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩

theorem complete_rabi_result_establishes_grounded_shared_spectroscopy
    (framework : MolecularBeamResonanceFramework T)
    (complete : framework.CompleteRabiConclusion) :
    framework.toResonantTransitionSpectroscopyContext
      |>.TheoryModelGroundedResonantTransitionSpectroscopyAt
        framework.toResonantTransitionSpectroscopyInterpretation
          .molecularBeamMagneticResonance
          .lithiumBeamResonanceApparatus
          framework.resonantTransitionSpectroscopyModel :=
  framework.toResonantTransitionSpectroscopyContext
    |>.established_spectroscopy_and_grounding_establish_grounded_result
      framework.toResonantTransitionSpectroscopyInterpretation
        (framework
          |>.complete_rabi_result_realizes_shared_resonant_spectroscopy
          complete)
        (framework.rabi_spectroscopy_model_inputs_establish_theory_model_grounding
          complete.1.1)

theorem grounded_rabi_spectroscopy_transfers_every_shared_claim
    (framework : MolecularBeamResonanceFramework T)
    (grounded :
      framework.toResonantTransitionSpectroscopyContext
        |>.TheoryModelGroundedResonantTransitionSpectroscopyAt
          framework.toResonantTransitionSpectroscopyInterpretation
            .molecularBeamMagneticResonance
            .lithiumBeamResonanceApparatus
            framework.resonantTransitionSpectroscopyModel) :
    ∀ claim : ResonantTransitionSpectroscopyClaim,
      (framework.toResonantTransitionSpectroscopyContext.toTheoryModelContext
        framework.toResonantTransitionSpectroscopyInterpretation
        |>.theoryEntails
          (ResonantTransitionSpectroscopyContext.spectroscopyTheoryAt
            RabiSpectroscopyTheory.molecularBeamMagneticResonance
              framework.resonantTransitionSpectroscopyModel)
          claim ()) ∧
        (framework.toResonantTransitionSpectroscopyContext.toTheoryModelContext
          framework.toResonantTransitionSpectroscopyInterpretation
          |>.trueIn
            (ResonantTransitionSpectroscopyContext.spectroscopyWorldAt
              RabiSpectroscopyWorld.lithiumBeamResonanceApparatus
                framework.resonantTransitionSpectroscopyModel)
            claim ()) :=
  ResonantTransitionSpectroscopyContext.grounded_spectroscopy_transfers_all_claims_to_theory_and_world
      framework.toResonantTransitionSpectroscopyContext grounded

namespace Countermodels

theorem larmor_relation_does_not_supply_transition_calculation
    (framework : MolecularBeamResonanceFramework T)
    (larmor : framework.larmorRelationCalculatedAt
      framework.li7Nucleus framework.selectedAngularMomentum
        framework.selectedHomogeneousFieldValue framework.larmorFrequency
          framework.selectedRegime)
    (missingTransition :
      ¬framework.weakOscillatingTransitionCalculatedAt
        framework.initialMagneticState framework.finalMagneticState
          framework.oscillatingField framework.driveFrequency
            framework.transitionProbability framework.liClMolecule
              framework.selectedRegime) :
    framework.larmorRelationCalculatedAt
        framework.li7Nucleus framework.selectedAngularMomentum
          framework.selectedHomogeneousFieldValue framework.larmorFrequency
            framework.selectedRegime ∧
      ¬framework.weakOscillatingTransitionCalculatedAt
        framework.initialMagneticState framework.finalMagneticState
          framework.oscillatingField framework.driveFrequency
            framework.transitionProbability framework.liClMolecule
              framework.selectedRegime :=
  ⟨larmor, missingTransition⟩

theorem calculated_probability_does_not_supply_transition_representation
    (framework : MolecularBeamResonanceFramework T)
    (calculated : framework.weakOscillatingTransitionCalculatedAt
      framework.initialMagneticState framework.finalMagneticState
        framework.oscillatingField framework.driveFrequency
          framework.transitionProbability framework.liClMolecule
            framework.selectedRegime)
    (notRepresented :
      ¬framework.calculatedProbabilityRepresentsTransitionAt
        framework.transitionProbability framework.initialMagneticState
          framework.finalMagneticState framework.liClMolecule
            framework.selectedRegime) :
    framework.weakOscillatingTransitionCalculatedAt
        framework.initialMagneticState framework.finalMagneticState
          framework.oscillatingField framework.driveFrequency
            framework.transitionProbability framework.liClMolecule
              framework.selectedRegime ∧
      ¬framework.calculatedProbabilityRepresentsTransitionAt
        framework.transitionProbability framework.initialMagneticState
          framework.finalMagneticState framework.liClMolecule
            framework.selectedRegime :=
  ⟨calculated, notRepresented⟩

theorem transition_probability_does_not_supply_detector_minimum
    (framework : MolecularBeamResonanceFramework T)
    (transition : framework.weakOscillatingTransitionCalculatedAt
      framework.initialMagneticState framework.finalMagneticState
        framework.oscillatingField framework.driveFrequency
          framework.transitionProbability framework.liClMolecule
            framework.selectedRegime)
    (missingReadout : ¬framework.detectorMinimumIndicatesSomeMultipletTransitionAt
      framework.resonanceMinimumSignal framework.liClMolecule
        framework.selectedRegime) :
    framework.weakOscillatingTransitionCalculatedAt
        framework.initialMagneticState framework.finalMagneticState
          framework.oscillatingField framework.driveFrequency
            framework.transitionProbability framework.liClMolecule
              framework.selectedRegime ∧
      ¬framework.detectorMinimumIndicatesSomeMultipletTransitionAt
        framework.resonanceMinimumSignal framework.liClMolecule
          framework.selectedRegime :=
  ⟨transition, missingReadout⟩

theorem pure_oscillating_field_does_not_determine_moment_sign
    (framework : MolecularBeamResonanceFramework T)
    (insensitive : framework.pureOscillatingFieldIsSignInsensitiveAt
      framework.oscillatingField framework.li7Nucleus
        framework.selectedRegime)
    (noSign : ¬framework.methodMeasuresMomentSignAt
      framework.resonanceProcedure framework.li7Nucleus
        framework.selectedRegime) :
    framework.pureOscillatingFieldIsSignInsensitiveAt
        framework.oscillatingField framework.li7Nucleus
          framework.selectedRegime ∧
      ¬framework.methodMeasuresMomentSignAt
        framework.resonanceProcedure framework.li7Nucleus
          framework.selectedRegime :=
  ⟨insensitive, noSign⟩

theorem one_molecule_minimum_does_not_supply_definite_isotope_assignment
    (framework : MolecularBeamResonanceFramework T)
    (minimum : framework.resonanceMinimumObservedAt
      framework.li7PrimaryObservation framework.liClMolecule
        framework.resonanceMinimumSignal framework.selectedRegime)
    (notAssigned : ¬framework.observationAssignedToNucleusAt
      framework.li7PrimaryObservation framework.li7Nucleus
        framework.selectedRegime) :
    framework.resonanceMinimumObservedAt
        framework.li7PrimaryObservation framework.liClMolecule
          framework.resonanceMinimumSignal framework.selectedRegime ∧
      ¬framework.observationAssignedToNucleusAt
        framework.li7PrimaryObservation framework.li7Nucleus
          framework.selectedRegime :=
  ⟨minimum, notAssigned⟩

theorem mathematical_assignment_does_not_supply_physical_moment
    (framework : MolecularBeamResonanceFramework T)
    (assignment : framework.momentFormulaCalculatedAt
      framework.li7MomentFormula framework.li7PrimaryObservation
        framework.li7Moment framework.selectedRegime)
    (notPhysical : ¬framework.physicalMomentEstablishedAt
      framework.li7Nucleus framework.li7Moment framework.selectedRegime) :
    framework.momentFormulaCalculatedAt
        framework.li7MomentFormula framework.li7PrimaryObservation
          framework.li7Moment framework.selectedRegime ∧
      ¬framework.physicalMomentEstablishedAt
        framework.li7Nucleus framework.li7Moment framework.selectedRegime :=
  ⟨assignment, notPhysical⟩

theorem relative_precision_does_not_supply_absolute_calibration
    (framework : MolecularBeamResonanceFramework T)
    (relative : framework.relativeMomentUncertaintyEstablishedAt
      framework.li7Moment framework.li6Moment
        framework.relativeMomentUncertainty framework.selectedRegime)
    (noAbsolute : ¬framework.absoluteMomentUncertaintyEstablishedAt
      framework.li7Moment framework.absoluteMomentUncertainty
        framework.selectedRegime) :
    framework.relativeMomentUncertaintyEstablishedAt
        framework.li7Moment framework.li6Moment
          framework.relativeMomentUncertainty framework.selectedRegime ∧
      ¬framework.absoluteMomentUncertaintyEstablishedAt
        framework.li7Moment framework.absoluteMomentUncertainty
          framework.selectedRegime :=
  ⟨relative, noAbsolute⟩

theorem resonance_location_does_not_supply_detailed_line_shape
    (framework : MolecularBeamResonanceFramework T)
    (curve : framework.resonanceCurveRecordedAt
      framework.li7Curve framework.li7PrimaryObservation
        framework.resonanceMinimumSignal framework.selectedRegime)
    (notDetailed : ¬framework.simpleModelDescribesDetailedLineShapeAt
      framework.li7Curve framework.selectedRegime) :
    framework.resonanceCurveRecordedAt
        framework.li7Curve framework.li7PrimaryObservation
          framework.resonanceMinimumSignal framework.selectedRegime ∧
      ¬framework.simpleModelDescribesDetailedLineShapeAt
        framework.li7Curve framework.selectedRegime :=
  ⟨curve, notDetailed⟩

theorem two_discrepancy_explanations_do_not_select_one
    (framework : MolecularBeamResonanceFramework T)
    (physical : framework.physicalEffectProposedAt framework.selectedRegime)
    (error : framework.experimentalErrorProposedAt framework.selectedRegime)
    (notPhysical : ¬framework.physicalEffectUniquelySelectedAt
      framework.selectedRegime)
    (notError : ¬framework.experimentalErrorUniquelySelectedAt
      framework.selectedRegime) :
    framework.physicalEffectProposedAt framework.selectedRegime ∧
      framework.experimentalErrorProposedAt framework.selectedRegime ∧
        ¬framework.physicalEffectUniquelySelectedAt framework.selectedRegime ∧
          ¬framework.experimentalErrorUniquelySelectedAt
            framework.selectedRegime :=
  ⟨physical, error, notPhysical, notError⟩

end Countermodels

end MolecularBeamResonanceFramework

end PhysicsLogic.Papers.Rabi1939
