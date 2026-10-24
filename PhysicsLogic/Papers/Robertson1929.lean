import PhysicsLogic.Framework.StateDispersionUncertainty
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Robertson 1929

This module parses H. P. Robertson's *The Uncertainty Principle*. It
separates Hermitian mean and root-mean-square definitions, the one-particle
integration-by-parts and Schwarz proof, specialization to conjugate
variables, the angular-momentum application, and the extremal magnetic-state
saturation argument.

Operator-domain analysis, integration by parts, Schwarz's inequality, integral
evaluation, and spherical-harmonic calculations remain explicit
proposition-valued hypotheses. The displayed mean/rms, normalized
commutator, lower-bound, conjugate, angular, and extremal formulas are
value-level propositions, and Lean checks the paper's logical deductions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Robertson1929

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ScaleAndRegime

/-- Conjugate-first inner-product convention for the source's doubled f pair. -/
noncomputable def robertsonSchwarzLeftAt
    (centeredAmplitude : Complex) : Fin 2 -> Complex :=
  fun component =>
    if component = 0 then centeredAmplitude else star centeredAmplitude

/-- Journal p. 164: g1 = v and g2 = -conjugate v. -/
noncomputable def robertsonSchwarzRightAt
    (centeredAmplitude : Complex) : Fin 2 -> Complex :=
  fun component =>
    if component = 0 then centeredAmplitude else -star centeredAmplitude

/-- The printed bilinear pairing has f = (conjugate u, u), g = (v, -conjugate v).
Conjugating the first vector instead gives exactly the same integrand. -/
theorem robertson_schwarz_pairing_is_the_printed_antisymmetric_integrand
    (left right : Complex) :
    (Finset.univ.sum fun component =>
      star (robertsonSchwarzLeftAt left component) *
        robertsonSchwarzRightAt right component) =
      star left * right - left * star right := by
  simp [robertsonSchwarzLeftAt, robertsonSchwarzRightAt, Fin.sum_univ_succ]
  ring

/-- A finite, explicitly complex Hermitian observable. -/
abbrev FiniteRobertsonOperator := Matrix (Fin 2) (Fin 2) Complex

/-- A finite prepared-state wavefunction with complex amplitudes. -/
abbrev FiniteRobertsonState := Fin 2 -> Complex

def finiteRobertsonOperator
    (zeroZero zeroOne oneZero oneOne : Complex) :
    FiniteRobertsonOperator :=
  fun row column =>
    if row = 0 then
      if column = 0 then zeroZero else zeroOne
    else if column = 0 then oneZero else oneOne

def finiteRobertsonState
    (zeroAmplitude oneAmplitude : Complex) : FiniteRobertsonState :=
  fun component => if component = 0 then zeroAmplitude else oneAmplitude

noncomputable def finiteRobertsonCommutator
    (first second : FiniteRobertsonOperator) :
    FiniteRobertsonOperator :=
  first * second - second * first

/-- Journal p. 163: the expectation uses the conjugate state amplitude. -/
noncomputable def finiteRobertsonExpectation
    (state : FiniteRobertsonState)
    (operator : FiniteRobertsonOperator) : Complex :=
  Finset.univ.sum fun component =>
    star (state component) * (operator.mulVec state) component

noncomputable def finiteRobertsonNormSquared
    (state : FiniteRobertsonState) : Complex :=
  Finset.univ.sum fun component =>
    star (state component) * state component

/-- The source's operator is centered by its actual prepared-state mean. -/
noncomputable def centeredRobertsonOperator
    (state : FiniteRobertsonState)
    (operator : FiniteRobertsonOperator) : FiniteRobertsonOperator :=
  fun row column =>
    operator row column -
      if row = column then finiteRobertsonExpectation state operator else 0

/-- Journal p. 163: variance is the expectation of the centered square. -/
noncomputable def finiteRobertsonVariance
    (state : FiniteRobertsonState)
    (operator : FiniteRobertsonOperator) : Real :=
  (finiteRobertsonExpectation state
    (centeredRobertsonOperator state operator *
      centeredRobertsonOperator state operator)).re

noncomputable def finiteRobertsonCenteredState
    (state : FiniteRobertsonState)
    (operator : FiniteRobertsonOperator) : FiniteRobertsonState :=
  (centeredRobertsonOperator state operator).mulVec state

noncomputable def finiteRobertsonSingleOverlap
    (state : FiniteRobertsonState)
    (left right : FiniteRobertsonOperator) : Complex :=
  Finset.univ.sum fun coordinate =>
    star (finiteRobertsonCenteredState state left coordinate) *
      finiteRobertsonCenteredState state right coordinate

noncomputable def finiteRobertsonDoubledOverlap
    (state : FiniteRobertsonState)
    (left right : FiniteRobertsonOperator) : Complex :=
  Finset.univ.sum fun coordinate => Finset.univ.sum fun component =>
    star (robertsonSchwarzLeftAt
      (finiteRobertsonCenteredState state left coordinate) component) *
    robertsonSchwarzRightAt
      (finiteRobertsonCenteredState state right coordinate) component

/-- A diagnostic mutation: replace the source's negative conjugate by a positive one. -/
noncomputable def finiteRobertsonSymmetricDoubledOverlap
    (state : FiniteRobertsonState)
    (left right : FiniteRobertsonOperator) : Complex :=
  Finset.univ.sum fun coordinate => Finset.univ.sum fun component =>
    star (robertsonSchwarzLeftAt
      (finiteRobertsonCenteredState state left coordinate) component) *
    robertsonSchwarzLeftAt
      (finiteRobertsonCenteredState state right coordinate) component

noncomputable def finiteRobertsonDoubledNormSquare
    (state : FiniteRobertsonState)
    (operator : FiniteRobertsonOperator) : Real :=
  (Finset.univ.sum fun coordinate => Finset.univ.sum fun component =>
    star (robertsonSchwarzLeftAt
      (finiteRobertsonCenteredState state operator coordinate) component) *
    robertsonSchwarzLeftAt
      (finiteRobertsonCenteredState state operator coordinate) component).re

/-- An independently evaluable finite shadow of Robertson's state formulas. -/
structure FiniteRobertsonOperatorReadout where
  leftObservable : FiniteRobertsonOperator
  rightObservable : FiniteRobertsonOperator
  preparedState : FiniteRobertsonState
  leftMean : Real
  rightMean : Real
  leftVariance : Real
  rightVariance : Real
  leftDispersion : Real
  rightDispersion : Real
  commutatorExpectation : Complex
  lowerBound : Real

namespace FiniteRobertsonOperatorReadout

open PhysicsLogic.Framework.StateDispersionUncertaintyContext.Countermodels

noncomputable def SourceNormalizedHermitianSetupAt
    (readout : FiniteRobertsonOperatorReadout) : Prop :=
  finiteRobertsonNormSquared readout.preparedState = 1 ∧
    Matrix.conjTranspose readout.leftObservable = readout.leftObservable ∧
      Matrix.conjTranspose readout.rightObservable = readout.rightObservable

noncomputable def SourceCenteredMeanAndVarianceAt
    (readout : FiniteRobertsonOperatorReadout) : Prop :=
  readout.SourceNormalizedHermitianSetupAt ∧
    (finiteRobertsonExpectation
        readout.preparedState readout.leftObservable).im = 0 ∧
      (finiteRobertsonExpectation
          readout.preparedState readout.rightObservable).im = 0 ∧
        readout.leftMean =
          (finiteRobertsonExpectation
            readout.preparedState readout.leftObservable).re ∧
          readout.rightMean =
            (finiteRobertsonExpectation
              readout.preparedState readout.rightObservable).re ∧
            readout.leftVariance =
                finiteRobertsonVariance
                  readout.preparedState readout.leftObservable ∧
              readout.rightVariance =
                  finiteRobertsonVariance
                    readout.preparedState readout.rightObservable ∧
                0 ≤ readout.leftDispersion ∧
                  0 ≤ readout.rightDispersion ∧
                    readout.leftDispersion ^ 2 = readout.leftVariance ∧
                      readout.rightDispersion ^ 2 = readout.rightVariance

noncomputable def SourceCommutatorExpectationAt
    (readout : FiniteRobertsonOperatorReadout) : Prop :=
  readout.commutatorExpectation =
      finiteRobertsonExpectation readout.preparedState
        (finiteRobertsonCommutator
          readout.leftObservable readout.rightObservable) ∧
    readout.commutatorExpectation.re = 0

/-- The source bound is half the magnitude, never the signed expectation. -/
noncomputable def SourceHalfAbsoluteCommutatorBoundAt
    (readout : FiniteRobertsonOperatorReadout) : Prop :=
  readout.SourceCommutatorExpectationAt ∧
    readout.lowerBound =
      Real.sqrt (Complex.normSq readout.commutatorExpectation) / 2

noncomputable def SourceRobertsonUncertaintyAt
    (readout : FiniteRobertsonOperatorReadout) : Prop :=
  readout.SourceCenteredMeanAndVarianceAt ∧
    readout.SourceHalfAbsoluteCommutatorBoundAt ∧
      readout.lowerBound ≤
        readout.leftDispersion * readout.rightDispersion

noncomputable def pauliObservableX : FiniteRobertsonOperator :=
  finiteRobertsonOperator 0 1 1 0

noncomputable def pauliObservableY : FiniteRobertsonOperator :=
  finiteRobertsonOperator 0 (-Complex.I) Complex.I 0

noncomputable def pauliObservableZ : FiniteRobertsonOperator :=
  finiteRobertsonOperator 1 0 0 (-1)

noncomputable def spinUpState : FiniteRobertsonState :=
  finiteRobertsonState 1 0

noncomputable def spinDownState : FiniteRobertsonState :=
  finiteRobertsonState 0 1

/-- Equal-modulus components have distinct phases and a zero Z expectation. -/
noncomputable def equatorialComplexState : FiniteRobertsonState :=
  finiteRobertsonState ((1 + Complex.I) / 2)
    ((-1 + 7 * Complex.I) / 10)

noncomputable def saturatedPositiveBoundReadout :
    FiniteRobertsonOperatorReadout where
  leftObservable := pauliObservableX
  rightObservable := pauliObservableY
  preparedState := spinUpState
  leftMean := 0
  rightMean := 0
  leftVariance := 1
  rightVariance := 1
  leftDispersion := 1
  rightDispersion := 1
  commutatorExpectation := 2 * Complex.I
  lowerBound := 1

noncomputable def negativeCommutatorPositiveBoundReadout :
    FiniteRobertsonOperatorReadout :=
  { saturatedPositiveBoundReadout with
    preparedState := spinDownState
    commutatorExpectation := -2 * Complex.I }

noncomputable def noncommutingZeroBoundReadout :
    FiniteRobertsonOperatorReadout :=
  { saturatedPositiveBoundReadout with
    preparedState := equatorialComplexState
    leftMean := 3 / 5
    rightMean := 4 / 5
    leftVariance := 16 / 25
    rightVariance := 9 / 25
    leftDispersion := 4 / 5
    rightDispersion := 3 / 5
    commutatorExpectation := 0
    lowerBound := 0 }

theorem pauli_observables_have_actual_nonzero_commutator :
    finiteRobertsonCommutator pauliObservableX pauliObservableY =
      fun row column => 2 * Complex.I * pauliObservableZ row column := by
  ext row column
  fin_cases row <;> fin_cases column <;>
    norm_num [finiteRobertsonCommutator, pauliObservableX,
      pauliObservableY, pauliObservableZ, finiteRobertsonOperator,
      Matrix.mul_apply, Fin.sum_univ_succ, Complex.I_mul_I] <;>
    ring

theorem pauli_observable_commutator_is_nonzero :
    finiteRobertsonCommutator pauliObservableX pauliObservableY ≠ 0 := by
  intro commutator
  have zeroZero := congrFun (congrFun commutator 0) 0
  norm_num [finiteRobertsonCommutator, pauliObservableX, pauliObservableY,
    finiteRobertsonOperator, Matrix.mul_apply, Fin.sum_univ_succ,
    Complex.I_mul_I] at zeroZero

theorem spin_up_realizes_source_state_dependent_uncertainty :
    saturatedPositiveBoundReadout.SourceRobertsonUncertaintyAt := by
  unfold SourceRobertsonUncertaintyAt SourceCenteredMeanAndVarianceAt
    SourceNormalizedHermitianSetupAt SourceHalfAbsoluteCommutatorBoundAt
    SourceCommutatorExpectationAt
  dsimp [saturatedPositiveBoundReadout]
  constructor
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | ext row column
        fin_cases row <;> fin_cases column <;>
          norm_num [pauliObservableX, pauliObservableY,
            finiteRobertsonOperator, Matrix.conjTranspose]
      | norm_num [finiteRobertsonNormSquared, finiteRobertsonExpectation,
          finiteRobertsonVariance, centeredRobertsonOperator,
          finiteRobertsonCommutator, spinUpState, pauliObservableX,
          pauliObservableY, finiteRobertsonState, finiteRobertsonOperator,
          Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ, Complex.I_mul_I]
  · constructor
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · norm_num [finiteRobertsonExpectation, finiteRobertsonCommutator,
          spinUpState, pauliObservableX, pauliObservableY,
          finiteRobertsonState, finiteRobertsonOperator, Matrix.mul_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Complex.I_mul_I]
        ring
      · norm_num
      · have sqrtFour : Real.sqrt (4 : Real) = 2 :=
          (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
        norm_num [Complex.normSq_apply, sqrtFour]
    · norm_num

theorem equatorial_complex_state_is_normalized :
    finiteRobertsonNormSquared equatorialComplexState = 1 := by
  norm_num [finiteRobertsonNormSquared, equatorialComplexState,
    finiteRobertsonState, Fin.sum_univ_succ, Complex.ext_iff,
    Complex.star_def, map_ofNat]

theorem equatorial_state_has_nonzero_conjugate_sensitive_phases :
    (equatorialComplexState 0).im ≠ 0 ∧
      (equatorialComplexState 1).im ≠ 0 := by
  norm_num [equatorialComplexState, finiteRobertsonState]

theorem equatorial_state_has_nonzero_transverse_means :
    finiteRobertsonExpectation equatorialComplexState pauliObservableX =
        (3 / 5 : Complex) ∧
      finiteRobertsonExpectation equatorialComplexState pauliObservableY =
        (4 / 5 : Complex) := by
  constructor
  all_goals
    norm_num [finiteRobertsonExpectation, equatorialComplexState,
      pauliObservableX, pauliObservableY, finiteRobertsonState,
      finiteRobertsonOperator, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Complex.ext_iff, Complex.star_def, map_ofNat]
  all_goals constructor
  all_goals ring_nf
  all_goals norm_num
  all_goals rfl

theorem equatorial_state_has_zero_longitudinal_mean :
    finiteRobertsonExpectation equatorialComplexState pauliObservableZ = 0 := by
  norm_num [finiteRobertsonExpectation, equatorialComplexState,
    pauliObservableZ, finiteRobertsonState, finiteRobertsonOperator,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Complex.ext_iff,
    Complex.star_def, map_ofNat]

theorem equatorial_state_has_positive_centered_variances :
    finiteRobertsonVariance equatorialComplexState pauliObservableX =
        16 / 25 ∧
      finiteRobertsonVariance equatorialComplexState pauliObservableY =
        9 / 25 := by
  constructor
  all_goals
    norm_num [finiteRobertsonVariance, centeredRobertsonOperator,
      finiteRobertsonExpectation, equatorialComplexState,
      pauliObservableX, pauliObservableY, finiteRobertsonState,
      finiteRobertsonOperator, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Complex.ext_iff, Complex.star_def, map_ofNat]
  all_goals ring_nf
  all_goals norm_num
  all_goals rfl

theorem equatorial_state_has_zero_commutator_expectation :
    finiteRobertsonExpectation equatorialComplexState
      (finiteRobertsonCommutator pauliObservableX pauliObservableY) = 0 := by
  rw [pauli_observables_have_actual_nonzero_commutator]
  have linearity :
      finiteRobertsonExpectation equatorialComplexState
          (fun row column =>
            2 * Complex.I * pauliObservableZ row column) =
        2 * Complex.I *
          finiteRobertsonExpectation equatorialComplexState
            pauliObservableZ := by
    simp only [finiteRobertsonExpectation, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    ring
  rw [linearity, equatorial_state_has_zero_longitudinal_mean]
  ring

theorem equatorial_state_realizes_zero_bound_with_positive_dispersions :
    noncommutingZeroBoundReadout.SourceRobertsonUncertaintyAt := by
  unfold SourceRobertsonUncertaintyAt SourceCenteredMeanAndVarianceAt
    SourceNormalizedHermitianSetupAt SourceHalfAbsoluteCommutatorBoundAt
    SourceCommutatorExpectationAt
  dsimp [noncommutingZeroBoundReadout, saturatedPositiveBoundReadout]
  constructor
  · refine ⟨⟨equatorial_complex_state_is_normalized, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext row column
      fin_cases row <;> fin_cases column <;>
        norm_num [pauliObservableX, finiteRobertsonOperator,
          Matrix.conjTranspose]
    · ext row column
      fin_cases row <;> fin_cases column <;>
        norm_num [pauliObservableY, finiteRobertsonOperator,
          Matrix.conjTranspose]
    · rw [equatorial_state_has_nonzero_transverse_means.1]
      norm_num
    · rw [equatorial_state_has_nonzero_transverse_means.2]
      norm_num
    · rw [equatorial_state_has_nonzero_transverse_means.1]
      norm_num
    · rw [equatorial_state_has_nonzero_transverse_means.2]
      norm_num
    · exact equatorial_state_has_positive_centered_variances.1.symm
    · exact equatorial_state_has_positive_centered_variances.2.symm
    all_goals norm_num
  · constructor
    · exact ⟨⟨equatorial_state_has_zero_commutator_expectation.symm,
        by norm_num⟩, by norm_num [Complex.normSq_apply]⟩
    · norm_num

/-- These finite controls evaluate the same doubled vectors used by the paper route. -/
theorem spin_up_doubled_schwarz_values :
    finiteRobertsonDoubledOverlap spinUpState pauliObservableX pauliObservableY =
        2 * Complex.I ∧
      finiteRobertsonDoubledNormSquare spinUpState pauliObservableX = 2 ∧
      finiteRobertsonDoubledNormSquare spinUpState pauliObservableY = 2 ∧
      finiteRobertsonSymmetricDoubledOverlap
        spinUpState pauliObservableX pauliObservableY = 0 := by
  norm_num [finiteRobertsonDoubledOverlap, finiteRobertsonDoubledNormSquare,
    finiteRobertsonSymmetricDoubledOverlap, finiteRobertsonCenteredState,
    centeredRobertsonOperator, finiteRobertsonExpectation, robertsonSchwarzLeftAt,
    robertsonSchwarzRightAt, spinUpState, pauliObservableX, pauliObservableY,
    finiteRobertsonState, finiteRobertsonOperator, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Complex.ext_iff, Complex.star_def, Complex.I_mul_I]

theorem doubled_schwarz_norm_is_not_the_single_variance :
    saturatedPositiveBoundReadout.SourceRobertsonUncertaintyAt ∧
      ¬ finiteRobertsonDoubledNormSquare spinUpState pauliObservableX =
        finiteRobertsonVariance spinUpState pauliObservableX := by
  refine ⟨spin_up_realizes_source_state_dependent_uncertainty, ?_⟩
  rw [spin_up_doubled_schwarz_values.2.1]
  norm_num [finiteRobertsonVariance, centeredRobertsonOperator,
    finiteRobertsonExpectation, spinUpState, pauliObservableX,
    finiteRobertsonState, finiteRobertsonOperator, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem symmetric_pairing_loses_the_source_commutator :
    finiteRobertsonDoubledOverlap spinUpState pauliObservableX pauliObservableY =
        2 * Complex.I ∧
      ¬ finiteRobertsonSymmetricDoubledOverlap
        spinUpState pauliObservableX pauliObservableY = 2 * Complex.I := by
  refine ⟨spin_up_doubled_schwarz_values.1, ?_⟩
  rw [spin_up_doubled_schwarz_values.2.2.2]
  norm_num [Complex.ext_iff]

theorem equatorial_doubled_schwarz_values :
    finiteRobertsonSingleOverlap
        equatorialComplexState pauliObservableX pauliObservableY = (-12 / 25 : Complex) ∧
      finiteRobertsonDoubledOverlap
        equatorialComplexState pauliObservableX pauliObservableY = 0 ∧
      finiteRobertsonDoubledNormSquare equatorialComplexState pauliObservableX = 32 / 25 ∧
      finiteRobertsonDoubledNormSquare equatorialComplexState pauliObservableY = 18 / 25 := by
  norm_num [finiteRobertsonSingleOverlap, finiteRobertsonDoubledOverlap,
    finiteRobertsonDoubledNormSquare, finiteRobertsonCenteredState,
    centeredRobertsonOperator, finiteRobertsonExpectation, robertsonSchwarzLeftAt,
    robertsonSchwarzRightAt, equatorialComplexState, pauliObservableX, pauliObservableY,
    finiteRobertsonState, finiteRobertsonOperator, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Complex.ext_iff, Complex.star_def, map_ofNat]
  all_goals repeat' apply And.intro
  all_goals ring_nf
  all_goals norm_num
  · change -(12 / 25 : Real) - 0 * (19 / 50) + 0 ^ 2 * (6 / 5) = -(12 / 25)
    norm_num
  · change (0 : Real) * (53 / 50) + 0 ^ 2 * (1 / 10) = 0
    norm_num
    rfl
  · change (0 : Real) * (7 / 25) + 0 ^ 2 * (8 / 5) = 0
    norm_num
    rfl
  · change (0 : Real) * (6 / 5) - 0 ^ 2 * (3 / 5) = 0
    norm_num
  · change (0 : Real) * (48 / 25) - 0 ^ 2 * 2 = 0
    norm_num
  · change (18 / 25 : Real) + 0 * (12 / 25) - 0 ^ 2 * (1 / 5) = 18 / 25
    norm_num

theorem zero_doubled_overlap_does_not_erase_centered_covariance :
    finiteRobertsonDoubledOverlap
        equatorialComplexState pauliObservableX pauliObservableY = 0 ∧
      ¬ finiteRobertsonSingleOverlap
        equatorialComplexState pauliObservableX pauliObservableY = 0 := by
  refine ⟨equatorial_doubled_schwarz_values.2.1, ?_⟩
  rw [equatorial_doubled_schwarz_values.1]
  norm_num

theorem single_vector_schwarz_saturation_does_not_saturate_source_pairing :
    Complex.normSq (finiteRobertsonSingleOverlap
        equatorialComplexState pauliObservableX pauliObservableY) =
      finiteRobertsonVariance equatorialComplexState pauliObservableX *
        finiteRobertsonVariance equatorialComplexState pauliObservableY ∧
      ¬ Complex.normSq (finiteRobertsonDoubledOverlap
        equatorialComplexState pauliObservableX pauliObservableY) =
        finiteRobertsonDoubledNormSquare equatorialComplexState pauliObservableX *
          finiteRobertsonDoubledNormSquare equatorialComplexState pauliObservableY := by
  rw [equatorial_doubled_schwarz_values.1, equatorial_doubled_schwarz_values.2.1,
    equatorial_doubled_schwarz_values.2.2.1, equatorial_doubled_schwarz_values.2.2.2,
    equatorial_state_has_positive_centered_variances.1,
    equatorial_state_has_positive_centered_variances.2]
  norm_num [Complex.normSq_apply]

theorem spin_down_has_negative_commutator_expectation :
    finiteRobertsonExpectation spinDownState
      (finiteRobertsonCommutator pauliObservableX pauliObservableY) =
        -2 * Complex.I := by
  norm_num [finiteRobertsonExpectation, finiteRobertsonCommutator,
    spinDownState, pauliObservableX, pauliObservableY,
    finiteRobertsonState, finiteRobertsonOperator, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Complex.I_mul_I]
  ring

theorem negative_commutator_still_has_positive_absolute_bound :
    negativeCommutatorPositiveBoundReadout.SourceRobertsonUncertaintyAt := by
  unfold SourceRobertsonUncertaintyAt SourceCenteredMeanAndVarianceAt
    SourceNormalizedHermitianSetupAt SourceHalfAbsoluteCommutatorBoundAt
    SourceCommutatorExpectationAt
  dsimp [negativeCommutatorPositiveBoundReadout,
    saturatedPositiveBoundReadout]
  constructor
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | ext row column
        fin_cases row <;> fin_cases column <;>
          norm_num [pauliObservableX, pauliObservableY,
            finiteRobertsonOperator, Matrix.conjTranspose]
      | norm_num [finiteRobertsonNormSquared, finiteRobertsonExpectation,
          finiteRobertsonVariance, centeredRobertsonOperator,
          finiteRobertsonCommutator, spinDownState, pauliObservableX,
          pauliObservableY, finiteRobertsonState, finiteRobertsonOperator,
          Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ, Complex.I_mul_I]
  · constructor
    · refine ⟨⟨spin_down_has_negative_commutator_expectation.symm,
        by norm_num⟩, ?_⟩
      have magnitude : Complex.normSq (-2 * Complex.I) = 4 := by
        norm_num [Complex.normSq_apply]
        rfl
      have sqrtFour : Real.sqrt (4 : Real) = 2 :=
        (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
      rw [magnitude, sqrtFour]
      norm_num
    · norm_num

theorem the_same_noncommuting_observables_have_state_dependent_bounds :
    saturatedPositiveBoundReadout.leftObservable =
        noncommutingZeroBoundReadout.leftObservable ∧
      saturatedPositiveBoundReadout.rightObservable =
          noncommutingZeroBoundReadout.rightObservable ∧
        saturatedPositiveBoundReadout.SourceRobertsonUncertaintyAt ∧
          noncommutingZeroBoundReadout.SourceRobertsonUncertaintyAt ∧
            saturatedPositiveBoundReadout.lowerBound = 1 ∧
              noncommutingZeroBoundReadout.lowerBound = 0 := by
  exact ⟨rfl, rfl, spin_up_realizes_source_state_dependent_uncertainty,
    equatorial_state_realizes_zero_bound_with_positive_dispersions, rfl, rfl⟩

theorem zero_state_bound_preserves_two_strictly_positive_dispersions :
    noncommutingZeroBoundReadout.lowerBound = 0 ∧
      0 < noncommutingZeroBoundReadout.leftDispersion ∧
        0 < noncommutingZeroBoundReadout.rightDispersion ∧
          noncommutingZeroBoundReadout.leftDispersion *
              noncommutingZeroBoundReadout.rightDispersion = 12 / 25 := by
  norm_num [noncommutingZeroBoundReadout, saturatedPositiveBoundReadout]

/-- Omitting the conjugate changes the norm for genuinely complex states. -/
noncomputable def unconjugatedRobertsonNormSquared
    (state : FiniteRobertsonState) : Complex :=
  Finset.univ.sum fun component => state component * state component

theorem removing_conjugation_destroys_complex_state_normalization :
    finiteRobertsonNormSquared equatorialComplexState = 1 ∧
      unconjugatedRobertsonNormSquared equatorialComplexState ≠ 1 := by
  refine ⟨equatorial_complex_state_is_normalized, ?_⟩
  intro unconjugated
  have imaginary := congrArg Complex.im unconjugated
  norm_num [unconjugatedRobertsonNormSquared, equatorialComplexState,
    finiteRobertsonState, Fin.sum_univ_succ] at imaginary

noncomputable def unnormalizedPreparedStateReadout :
    FiniteRobertsonOperatorReadout :=
  { saturatedPositiveBoundReadout with
    preparedState := finiteRobertsonState 2 0 }

theorem an_unnormalized_wavefunction_is_not_a_source_prepared_state :
    finiteRobertsonNormSquared
        unnormalizedPreparedStateReadout.preparedState = 4 ∧
      ¬unnormalizedPreparedStateReadout.SourceNormalizedHermitianSetupAt := by
  constructor
  · norm_num [unnormalizedPreparedStateReadout,
      saturatedPositiveBoundReadout, finiteRobertsonNormSquared,
      finiteRobertsonState, Fin.sum_univ_succ, Complex.star_def, map_ofNat]
  · intro normalized
    have norm := normalized.1
    norm_num [unnormalizedPreparedStateReadout,
      saturatedPositiveBoundReadout, finiteRobertsonNormSquared,
      finiteRobertsonState, Fin.sum_univ_succ, Complex.star_def,
      map_ofNat] at norm

noncomputable def nonHermitianImaginaryObservable : FiniteRobertsonOperator :=
  finiteRobertsonOperator Complex.I 0 0 Complex.I

noncomputable def imaginaryMeanObservableReadout :
    FiniteRobertsonOperatorReadout :=
  { saturatedPositiveBoundReadout with
    leftObservable := nonHermitianImaginaryObservable }

theorem a_nonhermitian_observable_can_have_an_imaginary_state_mean :
    finiteRobertsonExpectation
        imaginaryMeanObservableReadout.preparedState
          imaginaryMeanObservableReadout.leftObservable = Complex.I ∧
      ¬imaginaryMeanObservableReadout.SourceNormalizedHermitianSetupAt := by
  constructor
  · norm_num [imaginaryMeanObservableReadout,
      saturatedPositiveBoundReadout, nonHermitianImaginaryObservable,
      spinUpState, finiteRobertsonExpectation, finiteRobertsonState,
      finiteRobertsonOperator, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]
  · intro setup
    have diagonal := congrFun (congrFun setup.2.1 0) 0
    norm_num [imaginaryMeanObservableReadout,
      saturatedPositiveBoundReadout, nonHermitianImaginaryObservable,
      finiteRobertsonOperator, Matrix.conjTranspose] at diagonal
    have imaginary := congrArg Complex.im diagonal
    norm_num at imaginary

noncomputable def centeredEigenstateReadout :
    FiniteRobertsonOperatorReadout :=
  { saturatedPositiveBoundReadout with
    leftObservable := pauliObservableZ
    rightObservable := pauliObservableZ
    leftMean := 1
    rightMean := 1
    leftVariance := 0
    rightVariance := 0
    leftDispersion := 0
    rightDispersion := 0
    commutatorExpectation := 0
    lowerBound := 0 }

theorem raw_second_moment_is_not_centered_eigenstate_variance :
    (finiteRobertsonExpectation
        centeredEigenstateReadout.preparedState
          (centeredEigenstateReadout.leftObservable *
            centeredEigenstateReadout.leftObservable)).re = 1 ∧
      finiteRobertsonVariance
        centeredEigenstateReadout.preparedState
          centeredEigenstateReadout.leftObservable = 0 := by
  constructor <;>
    norm_num [centeredEigenstateReadout, saturatedPositiveBoundReadout,
      finiteRobertsonVariance, centeredRobertsonOperator,
      finiteRobertsonExpectation, spinUpState, pauliObservableZ,
      finiteRobertsonState, finiteRobertsonOperator, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem centered_eigenstate_realizes_zero_dispersion_uncertainty :
    centeredEigenstateReadout.SourceRobertsonUncertaintyAt := by
  unfold SourceRobertsonUncertaintyAt SourceCenteredMeanAndVarianceAt
    SourceNormalizedHermitianSetupAt SourceHalfAbsoluteCommutatorBoundAt
    SourceCommutatorExpectationAt
  dsimp [centeredEigenstateReadout, saturatedPositiveBoundReadout]
  constructor
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | ext row column
        fin_cases row <;> fin_cases column <;>
          norm_num [pauliObservableZ, finiteRobertsonOperator,
            Matrix.conjTranspose]
      | norm_num [finiteRobertsonNormSquared, finiteRobertsonExpectation,
          finiteRobertsonVariance, centeredRobertsonOperator,
          finiteRobertsonCommutator, spinUpState, pauliObservableZ,
          finiteRobertsonState, finiteRobertsonOperator, Matrix.mul_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · constructor
    · refine ⟨⟨?_, by norm_num⟩, by norm_num [Complex.normSq_apply]⟩
      norm_num [finiteRobertsonExpectation, finiteRobertsonCommutator,
        spinUpState, pauliObservableZ, finiteRobertsonState,
        finiteRobertsonOperator, Matrix.mul_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ]
    · norm_num

theorem spin_up_has_positive_imaginary_commutator_expectation :
    finiteRobertsonExpectation spinUpState
      (finiteRobertsonCommutator pauliObservableX pauliObservableY) =
        2 * Complex.I := by
  simpa [saturatedPositiveBoundReadout] using
    spin_up_realizes_source_state_dependent_uncertainty.2.1.1.1.symm

noncomputable def reversedSourceCommutatorReadout :
    FiniteRobertsonOperatorReadout :=
  { saturatedPositiveBoundReadout with
    commutatorExpectation := -2 * Complex.I }

theorem reversing_commutator_order_changes_the_source_expectation :
    ¬reversedSourceCommutatorReadout.SourceCommutatorExpectationAt := by
  intro reversed
  have expectation := reversed.1
  change -2 * Complex.I =
    finiteRobertsonExpectation spinUpState
      (finiteRobertsonCommutator pauliObservableX pauliObservableY) at expectation
  rw [spin_up_has_positive_imaginary_commutator_expectation] at expectation
  have imaginary := congrArg Complex.im expectation
  norm_num at imaginary

noncomputable def signedInsteadOfAbsoluteBoundReadout :
    FiniteRobertsonOperatorReadout :=
  { negativeCommutatorPositiveBoundReadout with
    lowerBound := -1 }

theorem a_signed_commutator_is_not_robertsons_absolute_lower_bound :
    signedInsteadOfAbsoluteBoundReadout.SourceCommutatorExpectationAt ∧
      ¬signedInsteadOfAbsoluteBoundReadout.SourceHalfAbsoluteCommutatorBoundAt := by
  constructor
  · exact negative_commutator_still_has_positive_absolute_bound.2.1.1
  · intro sourceBound
    have nonnegative :
        0 ≤ Real.sqrt (Complex.normSq
          signedInsteadOfAbsoluteBoundReadout.commutatorExpectation) / 2 := by
      positivity
    rw [← sourceBound.2] at nonnegative
    norm_num [signedInsteadOfAbsoluteBoundReadout] at nonnegative

noncomputable def HasNonzeroOperatorCommutatorAt
    (readout : FiniteRobertsonOperatorReadout) : Prop :=
  finiteRobertsonCommutator
    readout.leftObservable readout.rightObservable ≠ 0

def HasNonzeroCommutatorExpectationAt
    (readout : FiniteRobertsonOperatorReadout) : Prop :=
  readout.commutatorExpectation ≠ 0

def HasStrictlyPositiveBoundAt
    (readout : FiniteRobertsonOperatorReadout) : Prop :=
  0 < readout.lowerBound

def HasStrictlyPositiveDispersionsAt
    (readout : FiniteRobertsonOperatorReadout) : Prop :=
  0 < readout.leftDispersion ∧ 0 < readout.rightDispersion

def SaturatesRobertsonBoundAt
    (readout : FiniteRobertsonOperatorReadout) : Prop :=
  readout.leftDispersion * readout.rightDispersion = readout.lowerBound

theorem noncommuting_observables_need_not_have_nonzero_state_commutator :
    noncommutingZeroBoundReadout.HasNonzeroOperatorCommutatorAt ∧
      ¬noncommutingZeroBoundReadout.HasNonzeroCommutatorExpectationAt := by
  exact ⟨pauli_observable_commutator_is_nonzero,
    by norm_num [HasNonzeroCommutatorExpectationAt,
      noncommutingZeroBoundReadout]⟩

theorem nonzero_operator_commutator_need_not_give_a_positive_bound :
    noncommutingZeroBoundReadout.HasNonzeroOperatorCommutatorAt ∧
      ¬noncommutingZeroBoundReadout.HasStrictlyPositiveBoundAt := by
  exact ⟨pauli_observable_commutator_is_nonzero,
    by norm_num [HasStrictlyPositiveBoundAt,
      noncommutingZeroBoundReadout]⟩

theorem strictly_positive_state_dispersions_need_not_give_a_positive_bound :
    noncommutingZeroBoundReadout.HasStrictlyPositiveDispersionsAt ∧
      ¬noncommutingZeroBoundReadout.HasStrictlyPositiveBoundAt := by
  norm_num [HasStrictlyPositiveDispersionsAt, HasStrictlyPositiveBoundAt,
    noncommutingZeroBoundReadout]

theorem valid_state_uncertainty_does_not_imply_saturation :
    noncommutingZeroBoundReadout.SourceRobertsonUncertaintyAt ∧
      ¬noncommutingZeroBoundReadout.SaturatesRobertsonBoundAt := by
  refine ⟨equatorial_state_realizes_zero_bound_with_positive_dispersions, ?_⟩
  norm_num [SaturatesRobertsonBoundAt, noncommutingZeroBoundReadout]

/-- State dispersions do not, by themselves, constrain apparatus noise. -/
structure RobertsonApparatusComparisonReadout where
  preparedStateReadout : FiniteRobertsonOperatorReadout
  measurementError : Real
  inducedDisturbance : Real

noncomputable def RobertsonApparatusComparisonReadout.SourceStateDispersionAt
    (readout : RobertsonApparatusComparisonReadout) : Prop :=
  readout.preparedStateReadout.SourceRobertsonUncertaintyAt

def RobertsonApparatusComparisonReadout.ApparatusProductTradeoffAt
    (readout : RobertsonApparatusComparisonReadout) : Prop :=
  readout.preparedStateReadout.lowerBound ≤
    readout.measurementError * readout.inducedDisturbance

noncomputable def positiveDispersionWithoutApparatusTradeoff :
    RobertsonApparatusComparisonReadout where
  preparedStateReadout := saturatedPositiveBoundReadout
  measurementError := 0
  inducedDisturbance := 0

theorem state_dispersion_uncertainty_does_not_imply_apparatus_disturbance :
    positiveDispersionWithoutApparatusTradeoff.SourceStateDispersionAt ∧
      ¬positiveDispersionWithoutApparatusTradeoff.ApparatusProductTradeoffAt := by
  refine ⟨spin_up_realizes_source_state_dependent_uncertainty, ?_⟩
  norm_num [RobertsonApparatusComparisonReadout.ApparatusProductTradeoffAt,
    positiveDispersionWithoutApparatusTradeoff, saturatedPositiveBoundReadout]

theorem saturated_operator_state_agrees_with_shared_robertson_readout :
    saturatedPositiveBoundReadout.leftVariance =
        physicalRobertson1929ExtremalAngularReadout.leftObservableVarianceValue ∧
      saturatedPositiveBoundReadout.rightVariance =
          physicalRobertson1929ExtremalAngularReadout.rightObservableVarianceValue ∧
        saturatedPositiveBoundReadout.lowerBound =
          physicalRobertson1929ExtremalAngularReadout.operatorLowerBoundValue := by
  norm_num [saturatedPositiveBoundReadout,
    physicalRobertson1929ExtremalAngularReadout,
    physicalRobertson1929CanonicalCommutatorReadout,
    physicalKennard1927GaussianMinimumReadout]

end FiniteRobertsonOperatorReadout

/-- A genuine integer-angular-momentum representation for the source example. -/
abbrev FiniteRobertsonAngularOperator := Matrix (Fin 3) (Fin 3) Complex

abbrev FiniteRobertsonAngularState := Fin 3 -> Complex

def finiteRobertsonAngularOperator
    (zeroZero zeroOne zeroTwo oneZero oneOne oneTwo
      twoZero twoOne twoTwo : Complex) : FiniteRobertsonAngularOperator :=
  fun row column =>
    if row.val = 0 then
      if column.val = 0 then zeroZero
      else if column.val = 1 then zeroOne else zeroTwo
    else if row.val = 1 then
      if column.val = 0 then oneZero
      else if column.val = 1 then oneOne else oneTwo
    else if column.val = 0 then twoZero
    else if column.val = 1 then twoOne else twoTwo

def finiteRobertsonAngularState
    (zeroAmplitude oneAmplitude twoAmplitude : Complex) :
    FiniteRobertsonAngularState :=
  fun component =>
    if component.val = 0 then zeroAmplitude
    else if component.val = 1 then oneAmplitude
    else twoAmplitude

noncomputable def finiteRobertsonAngularCommutator
    (first second : FiniteRobertsonAngularOperator) :
    FiniteRobertsonAngularOperator :=
  first * second - second * first

noncomputable def finiteRobertsonAngularExpectation
    (state : FiniteRobertsonAngularState)
    (operator : FiniteRobertsonAngularOperator) : Complex :=
  Finset.univ.sum fun component =>
    star (state component) * (operator.mulVec state) component

noncomputable def finiteRobertsonAngularNormSquared
    (state : FiniteRobertsonAngularState) : Complex :=
  Finset.univ.sum fun component =>
    star (state component) * state component

noncomputable def centeredRobertsonAngularOperator
    (state : FiniteRobertsonAngularState)
    (operator : FiniteRobertsonAngularOperator) :
    FiniteRobertsonAngularOperator :=
  fun row column =>
    operator row column -
      if row.val = column.val then
        finiteRobertsonAngularExpectation state operator
      else 0

noncomputable def finiteRobertsonAngularVariance
    (state : FiniteRobertsonAngularState)
    (operator : FiniteRobertsonAngularOperator) : Real :=
  (finiteRobertsonAngularExpectation state
    (centeredRobertsonAngularOperator state operator *
      centeredRobertsonAngularOperator state operator)).re

namespace FiniteRobertsonAngularReadout

open PhysicsLogic.Framework.StateDispersionUncertaintyContext.Countermodels

/-- Cartesian spin-one generators in units where hbar is one. -/
noncomputable def spinOneAngularX : FiniteRobertsonAngularOperator :=
  finiteRobertsonAngularOperator 0 0 0 0 0 (-Complex.I) 0 Complex.I 0

noncomputable def spinOneAngularY : FiniteRobertsonAngularOperator :=
  finiteRobertsonAngularOperator 0 0 Complex.I 0 0 0 (-Complex.I) 0 0

noncomputable def spinOneAngularZ : FiniteRobertsonAngularOperator :=
  finiteRobertsonAngularOperator 0 (-Complex.I) 0 Complex.I 0 0 0 0 0

noncomputable def spinOneTotalAngularSquare : FiniteRobertsonAngularOperator :=
  fun row column =>
    (spinOneAngularX * spinOneAngularX) row column +
      (spinOneAngularY * spinOneAngularY) row column +
        (spinOneAngularZ * spinOneAngularZ) row column

/-- Journal p. 164: the l = 1, m = 0 state has zero z component. -/
noncomputable def spinOneZeroMagneticState : FiniteRobertsonAngularState :=
  finiteRobertsonAngularState 0 0 1

/-- The complex Cartesian l = 1, m = 1 state is normalized exactly. -/
noncomputable def spinOneExtremalMagneticState :
    FiniteRobertsonAngularState :=
  finiteRobertsonAngularState ((1 + Complex.I) / 2)
    ((-1 + Complex.I) / 2) 0

theorem spin_one_generators_realize_source_angular_commutator :
    finiteRobertsonAngularCommutator spinOneAngularX spinOneAngularY =
      fun row column => Complex.I * spinOneAngularZ row column := by
  ext row column
  fin_cases row <;> fin_cases column <;>
    norm_num [finiteRobertsonAngularCommutator, spinOneAngularX,
      spinOneAngularY, spinOneAngularZ, finiteRobertsonAngularOperator,
      Matrix.mul_apply, Fin.sum_univ_succ, Complex.I_mul_I]

theorem spin_one_generators_are_hermitian :
    Matrix.conjTranspose spinOneAngularX = spinOneAngularX ∧
      Matrix.conjTranspose spinOneAngularY = spinOneAngularY ∧
        Matrix.conjTranspose spinOneAngularZ = spinOneAngularZ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ext row column <;>
    fin_cases row <;> fin_cases column <;>
      norm_num [spinOneAngularX, spinOneAngularY, spinOneAngularZ,
        finiteRobertsonAngularOperator, Matrix.conjTranspose]

theorem zero_magnetic_angular_state_is_normalized :
    finiteRobertsonAngularNormSquared spinOneZeroMagneticState = 1 := by
  norm_num [finiteRobertsonAngularNormSquared, spinOneZeroMagneticState,
    finiteRobertsonAngularState, Fin.sum_univ_succ]

theorem zero_magnetic_angular_state_has_source_component_means :
    finiteRobertsonAngularExpectation
        spinOneZeroMagneticState spinOneAngularX = 0 ∧
      finiteRobertsonAngularExpectation
          spinOneZeroMagneticState spinOneAngularY = 0 ∧
        finiteRobertsonAngularExpectation
          spinOneZeroMagneticState spinOneAngularZ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [finiteRobertsonAngularExpectation, spinOneZeroMagneticState,
      spinOneAngularX, spinOneAngularY, spinOneAngularZ,
      finiteRobertsonAngularState, finiteRobertsonAngularOperator,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem zero_magnetic_angular_state_has_source_component_variances :
    finiteRobertsonAngularVariance
        spinOneZeroMagneticState spinOneAngularX = 1 ∧
      finiteRobertsonAngularVariance
          spinOneZeroMagneticState spinOneAngularY = 1 ∧
        finiteRobertsonAngularVariance
          spinOneZeroMagneticState spinOneAngularZ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [finiteRobertsonAngularVariance,
      centeredRobertsonAngularOperator, finiteRobertsonAngularExpectation,
      spinOneZeroMagneticState, spinOneAngularX, spinOneAngularY,
      spinOneAngularZ, finiteRobertsonAngularState,
      finiteRobertsonAngularOperator, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, Complex.I_mul_I]

theorem zero_magnetic_angular_state_has_l_one_total_square :
    finiteRobertsonAngularExpectation
      spinOneZeroMagneticState spinOneTotalAngularSquare = 2 := by
  norm_num [finiteRobertsonAngularExpectation, spinOneTotalAngularSquare,
    spinOneZeroMagneticState, spinOneAngularX, spinOneAngularY,
    spinOneAngularZ, finiteRobertsonAngularState,
    finiteRobertsonAngularOperator, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, Complex.I_mul_I]

theorem extremal_magnetic_angular_state_is_normalized :
    finiteRobertsonAngularNormSquared spinOneExtremalMagneticState = 1 := by
  norm_num [finiteRobertsonAngularNormSquared, spinOneExtremalMagneticState,
    finiteRobertsonAngularState, Fin.sum_univ_succ, Complex.ext_iff,
    Complex.star_def, map_ofNat]

theorem extremal_magnetic_state_is_a_unit_z_eigenvector :
    spinOneAngularZ.mulVec spinOneExtremalMagneticState =
      spinOneExtremalMagneticState := by
  funext component
  fin_cases component
  all_goals
    norm_num [spinOneAngularZ, spinOneExtremalMagneticState,
      finiteRobertsonAngularState, finiteRobertsonAngularOperator,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Complex.ext_iff]
  all_goals rfl

theorem extremal_magnetic_angular_state_has_source_component_means :
    finiteRobertsonAngularExpectation
        spinOneExtremalMagneticState spinOneAngularX = 0 ∧
      finiteRobertsonAngularExpectation
          spinOneExtremalMagneticState spinOneAngularY = 0 ∧
        finiteRobertsonAngularExpectation
          spinOneExtremalMagneticState spinOneAngularZ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [finiteRobertsonAngularExpectation,
      spinOneExtremalMagneticState, spinOneAngularX,
      finiteRobertsonAngularState, finiteRobertsonAngularOperator,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · norm_num [finiteRobertsonAngularExpectation,
      spinOneExtremalMagneticState, spinOneAngularY,
      finiteRobertsonAngularState, finiteRobertsonAngularOperator,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · unfold finiteRobertsonAngularExpectation
    rw [extremal_magnetic_state_is_a_unit_z_eigenvector]
    exact extremal_magnetic_angular_state_is_normalized

theorem extremal_magnetic_angular_state_has_source_component_variances :
    finiteRobertsonAngularVariance
        spinOneExtremalMagneticState spinOneAngularX = 1 / 2 ∧
      finiteRobertsonAngularVariance
          spinOneExtremalMagneticState spinOneAngularY = 1 / 2 ∧
        finiteRobertsonAngularVariance
          spinOneExtremalMagneticState spinOneAngularZ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    norm_num [finiteRobertsonAngularVariance,
      centeredRobertsonAngularOperator, finiteRobertsonAngularExpectation,
      spinOneExtremalMagneticState, spinOneAngularX, spinOneAngularY,
      spinOneAngularZ, finiteRobertsonAngularState,
      finiteRobertsonAngularOperator, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, Complex.ext_iff,
      Complex.star_def, map_ofNat]
  all_goals ring_nf

theorem extremal_magnetic_angular_state_has_l_one_total_square :
    finiteRobertsonAngularExpectation
      spinOneExtremalMagneticState spinOneTotalAngularSquare = 2 := by
  have action :
      spinOneTotalAngularSquare.mulVec spinOneExtremalMagneticState =
        fun component => 2 * spinOneExtremalMagneticState component := by
    funext component
    fin_cases component <;>
      norm_num [spinOneTotalAngularSquare, spinOneExtremalMagneticState,
        spinOneAngularX, spinOneAngularY, spinOneAngularZ,
        finiteRobertsonAngularState, finiteRobertsonAngularOperator,
        Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, Complex.I_mul_I]
  unfold finiteRobertsonAngularExpectation
  rw [action]
  calc
    _ = 2 * finiteRobertsonAngularNormSquared
          spinOneExtremalMagneticState := by
      simp only [finiteRobertsonAngularNormSquared, Fin.sum_univ_succ,
        Fin.sum_univ_zero, add_zero]
      ring
    _ = 2 := by
      rw [extremal_magnetic_angular_state_is_normalized]
      ring

theorem zero_magnetic_state_has_zero_angular_commutator_expectation :
    finiteRobertsonAngularExpectation spinOneZeroMagneticState
      (finiteRobertsonAngularCommutator spinOneAngularX spinOneAngularY) =
        0 := by
  norm_num [finiteRobertsonAngularExpectation,
    finiteRobertsonAngularCommutator, spinOneZeroMagneticState,
    spinOneAngularX, spinOneAngularY, finiteRobertsonAngularState,
    finiteRobertsonAngularOperator, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, Complex.I_mul_I]

theorem extremal_magnetic_state_has_unit_angular_commutator_expectation :
    finiteRobertsonAngularExpectation spinOneExtremalMagneticState
      (finiteRobertsonAngularCommutator spinOneAngularX spinOneAngularY) =
        Complex.I := by
  norm_num [finiteRobertsonAngularExpectation,
    finiteRobertsonAngularCommutator, spinOneExtremalMagneticState,
    spinOneAngularX, spinOneAngularY, finiteRobertsonAngularState,
    finiteRobertsonAngularOperator, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, Complex.ext_iff,
    Complex.star_def, map_ofNat]

/-- The extremal state's two root-mean-square deviations saturate hbar/2. -/
theorem extremal_magnetic_rms_product_saturates_source_angular_bound :
    Real.sqrt (1 / 2 : Real) * Real.sqrt (1 / 2 : Real) = 1 / 2 := by
  simpa [pow_two] using
    (Real.sq_sqrt (show (0 : Real) ≤ 1 / 2 by norm_num))

theorem integer_angular_momentum_realizes_both_source_magnetic_branches :
    finiteRobertsonAngularNormSquared spinOneZeroMagneticState = 1 ∧
      finiteRobertsonAngularNormSquared spinOneExtremalMagneticState = 1 ∧
        finiteRobertsonAngularExpectation
            spinOneZeroMagneticState spinOneAngularZ = 0 ∧
          finiteRobertsonAngularExpectation
              spinOneExtremalMagneticState spinOneAngularZ = 1 ∧
            finiteRobertsonAngularVariance
                spinOneZeroMagneticState spinOneAngularX = 1 ∧
              finiteRobertsonAngularVariance
                spinOneExtremalMagneticState spinOneAngularX = 1 / 2 := by
  exact ⟨zero_magnetic_angular_state_is_normalized,
    extremal_magnetic_angular_state_is_normalized,
    zero_magnetic_angular_state_has_source_component_means.2.2,
    extremal_magnetic_angular_state_has_source_component_means.2.2,
    zero_magnetic_angular_state_has_source_component_variances.1,
    extremal_magnetic_angular_state_has_source_component_variances.1⟩

noncomputable def SourceAngularVarianceSaturationAt
    (state : FiniteRobertsonAngularState) : Prop :=
  finiteRobertsonAngularVariance state spinOneAngularX *
      finiteRobertsonAngularVariance state spinOneAngularY =
    (finiteRobertsonAngularExpectation state spinOneAngularZ).re ^ 2 / 4

noncomputable def SourceAngularStrictlyPositiveBoundAt
    (state : FiniteRobertsonAngularState) : Prop :=
  0 < abs (finiteRobertsonAngularExpectation state spinOneAngularZ).re / 2

theorem zero_magnetic_angular_state_does_not_saturate_source_bound :
    ¬SourceAngularVarianceSaturationAt spinOneZeroMagneticState := by
  unfold SourceAngularVarianceSaturationAt
  rw [zero_magnetic_angular_state_has_source_component_variances.1,
    zero_magnetic_angular_state_has_source_component_variances.2.1,
    zero_magnetic_angular_state_has_source_component_means.2.2]
  norm_num

theorem extremal_magnetic_angular_state_saturates_source_bound :
    SourceAngularVarianceSaturationAt spinOneExtremalMagneticState := by
  unfold SourceAngularVarianceSaturationAt
  rw [extremal_magnetic_angular_state_has_source_component_variances.1,
    extremal_magnetic_angular_state_has_source_component_variances.2.1,
    extremal_magnetic_angular_state_has_source_component_means.2.2]
  norm_num

theorem zero_magnetic_angular_state_has_no_strictly_positive_bound :
    ¬SourceAngularStrictlyPositiveBoundAt spinOneZeroMagneticState := by
  unfold SourceAngularStrictlyPositiveBoundAt
  rw [zero_magnetic_angular_state_has_source_component_means.2.2]
  norm_num

theorem extremal_magnetic_angular_state_has_a_strictly_positive_bound :
    SourceAngularStrictlyPositiveBoundAt spinOneExtremalMagneticState := by
  unfold SourceAngularStrictlyPositiveBoundAt
  rw [extremal_magnetic_angular_state_has_source_component_means.2.2]
  norm_num

theorem integer_angular_states_obey_the_source_l_m_variance_formula :
    finiteRobertsonAngularVariance
          spinOneZeroMagneticState spinOneAngularX =
        ((1 : Real) * (1 + 1) - 0 ^ 2) / 2 ∧
      finiteRobertsonAngularVariance
          spinOneExtremalMagneticState spinOneAngularX =
        ((1 : Real) * (1 + 1) - 1 ^ 2) / 2 := by
  rw [zero_magnetic_angular_state_has_source_component_variances.1,
    extremal_magnetic_angular_state_has_source_component_variances.1]
  norm_num

theorem zero_magnetic_spin_one_agrees_with_shared_robertson_readout :
    (finiteRobertsonAngularExpectation
        spinOneZeroMagneticState spinOneAngularZ).re =
          physicalRobertson1929ZeroCommutatorReadout.angularThirdComponentMeanValue ∧
      finiteRobertsonAngularVariance
          spinOneZeroMagneticState spinOneAngularX =
        physicalRobertson1929ZeroCommutatorReadout.angularXVarianceValue ∧
        (finiteRobertsonAngularExpectation
            spinOneZeroMagneticState spinOneTotalAngularSquare).re =
          physicalRobertson1929ZeroCommutatorReadout.angularTotalSquareValue ∧
          physicalRobertson1929ZeroCommutatorReadout.operatorLowerBoundValue = 0 := by
  rw [zero_magnetic_angular_state_has_source_component_means.2.2,
    zero_magnetic_angular_state_has_source_component_variances.1,
    zero_magnetic_angular_state_has_l_one_total_square]
  norm_num [physicalRobertson1929ZeroCommutatorReadout,
    physicalRobertson1929ExtremalAngularReadout,
    physicalRobertson1929CanonicalCommutatorReadout,
    physicalKennard1927GaussianMinimumReadout]

end FiniteRobertsonAngularReadout

universe
  uDescription uSystem uState uCoordinate uObservable uMean uDispersion uCommutator
  uBound uRegime uAngularState uQuantumNumber

inductive RobertsonTheory where
  | operatorQuantumMechanics

inductive RobertsonWorld where
  | selectedPreparedQuantumSystem

/-- Typed name for Robertson's Schwarz-commutator uncertainty route. -/
inductive RobertsonStateDispersionDerivation where
  | schwarzCommutatorWithIntegrationByParts
deriving DecidableEq, Repr

structure RobertsonTypes where
  Description : Type uDescription
  System : Type uSystem
  State : Type uState
  Coordinate : Type uCoordinate
  Observable : Type uObservable
  Mean : Type uMean
  Dispersion : Type uDispersion
  Commutator : Type uCommutator
  Bound : Type uBound
  Regime : Type uRegime
  AngularState : Type uAngularState
  QuantumNumber : Type uQuantumNumber

structure RobertsonFramework (T : RobertsonTypes) where
  selectedDescription : T.Description
  selectedSystem : T.System
  selectedState : T.State
  observableA : T.Observable
  observableB : T.Observable
  meanA : T.Mean
  meanB : T.Mean
  dispersionA : T.Dispersion
  dispersionB : T.Dispersion
  commutatorAB : T.Commutator
  commutatorMean : T.Mean
  commutatorCoefficient : T.Observable
  commutatorCoefficientMean : T.Mean
  lowerBound : T.Bound
  selectedRegime : T.Regime

  /-- Real-valued readouts for the formulas printed on pp. 163-164. The
  integration and operator mathematics producing these values stays imported;
  the equalities below prevent the paper route from collapsing to names. -/
  planckConstantValue : ℝ
  meanValueAt : T.Mean → ℝ
  rmsDispersionValueAt : T.Dispersion → ℝ
  boundValueAt : T.Bound → ℝ
  stateWavefunctionValueAt : T.State → T.Coordinate → Complex
  observableActionValueAt :
    T.Observable → T.State → T.Coordinate → Complex
  complexIntegralValueAt : (T.Coordinate → Complex) → Complex
  observableIdentity : T.Observable
  observableScaleByReal : ℝ → T.Observable → T.Observable
  observableSubtract : T.Observable → T.Observable → T.Observable
  observableCompose : T.Observable → T.Observable → T.Observable

  angularState : T.AngularState
  angularObservableX : T.Observable
  angularObservableY : T.Observable
  angularObservableZ : T.Observable
  angularQuantumNumberL : T.QuantumNumber
  angularQuantumNumberM : T.QuantumNumber
  angularDispersionX : T.Dispersion
  angularDispersionY : T.Dispersion
  angularDispersionZ : T.Dispersion
  angularBound : T.Bound
  angularMeanValueAt : T.Observable → T.AngularState → ℝ
  angularTotalSquareValueAt : T.AngularState → ℝ
  quantumNumberValueAt : T.QuantumNumber → ℝ

  validity : ValidityContext T.Description T.Regime
  statePreparedAt :
    T.State → T.Description → T.System → T.Regime → Prop
  observableSelectedAt :
    T.Observable → T.Description → T.System → T.Regime → Prop
  hermitianAt :
    T.Observable → T.Description → T.Regime → Prop
  meanRepresentsExpectationAt :
    T.Mean → T.Observable → T.State → T.Regime → Prop
  rmsDispersionRepresentsDeviationAt :
    T.Dispersion → T.Mean → T.Observable → T.State → T.Regime → Prop

  oneParticleSystemAt :
    T.System → T.Regime → Prop
  operatorLinearInMomentaAt :
    T.Observable → T.Regime → Prop
  hermiticityCoefficientConditionsAt :
    T.Observable → T.Regime → Prop
  integrationByPartsBoundaryTermVanishesAt :
    T.State → T.Observable → T.Regime → Prop
  schwarzInequalityApplicableAt :
    T.State → T.Observable → T.Observable → T.Regime → Prop
  commutatorCalculatedAt :
    T.Commutator → T.Observable → T.Observable → T.Regime → Prop
  commutatorMeanRepresentsExpectationAt :
    T.Mean → T.Commutator → T.State → T.Regime → Prop
  lowerBoundIsHalfAbsoluteCommutatorMeanAt :
    T.Bound → T.Mean → T.Commutator → T.State → T.Regime → Prop
  dispersionProductBoundedBelowAt :
    T.Dispersion → T.Dispersion → T.Bound → T.State →
      T.Description → T.System → T.Regime → Prop
  boundStrictlyPositiveAt :
    T.Bound → T.Regime → Prop

  canonicalConjugateAt :
    T.Observable → T.Observable → T.Regime → Prop
  conjugateCommutatorHasUnitCoefficientAt :
    T.Commutator → T.Regime → Prop
  conjugateLowerBoundIsHeisenbergValueAt :
    T.Bound → T.Regime → Prop

  angularStateRepresentsPreparedStateAt :
    T.AngularState → T.State → T.Regime → Prop
  angularMomentumCommutationAt :
    T.Observable → T.Observable → T.Observable → T.Regime → Prop
  angularStateHasQuantumNumbersAt :
    T.AngularState → T.QuantumNumber → T.QuantumNumber → T.Regime → Prop
  angularMeansCalculatedAt :
    T.AngularState → T.Observable → T.Observable → T.Observable →
      T.Regime → Prop
  angularDispersionsCalculatedAt :
    T.AngularState → T.Dispersion → T.Dispersion → T.Dispersion →
      T.Regime → Prop
  angularUncertaintyBoundAt :
    T.Dispersion → T.Dispersion → T.Bound → T.AngularState →
      T.Regime → Prop
  angularInequalityReducesToQuantumNumberRelationAt :
    T.QuantumNumber → T.QuantumNumber → T.Regime → Prop
  extremalMagneticStateAt :
    T.AngularState → T.QuantumNumber → T.QuantumNumber → T.Regime → Prop
  angularBoundSaturatedAt :
    T.AngularState → T.Dispersion → T.Dispersion → T.Bound →
      T.Regime → Prop
  angularInequalityMostRestrictiveAt :
    T.Observable → T.Observable → T.Regime → Prop

  operatorsExpandableInMomentumPowersAt :
    T.Observable → T.Observable → T.Regime → Prop
  generalProofFollowsSameLinesAt :
    T.Observable → T.Observable → T.Regime → Prop

namespace RobertsonFramework

variable {T : RobertsonTypes}

/-- Journal p. 163 explicitly chooses a normalized prepared wavefunction. -/
def NormalizedPreparedStateFormulaAt
    (framework : RobertsonFramework T) : Prop :=
  framework.complexIntegralValueAt
      (fun coordinate =>
        star
            (framework.stateWavefunctionValueAt
              framework.selectedState coordinate) *
          framework.stateWavefunctionValueAt
            framework.selectedState coordinate) = 1

/-- The operator A - A0 used in Robertson's centered rms deviation. -/
def centeredObservableAt
    (framework : RobertsonFramework T)
    (observable : T.Observable) (mean : T.Mean) : T.Observable :=
  framework.observableSubtract observable
    (framework.observableScaleByReal
      (framework.meanValueAt mean) framework.observableIdentity)

/-- The operator (A - A0)^2 used in Robertson's rms definition. -/
def centeredSquareObservableAt
    (framework : RobertsonFramework T)
    (observable : T.Observable) (mean : T.Mean) : T.Observable :=
  framework.observableCompose
    (framework.centeredObservableAt observable mean)
    (framework.centeredObservableAt observable mean)

/-- The complex integral before Hermiticity is used to read a real mean. -/
noncomputable def expectationIntegralComplexValueAt
    (framework : RobertsonFramework T)
    (observable : T.Observable) (state : T.State) : Complex :=
  framework.complexIntegralValueAt
    (fun coordinate =>
      star (framework.stateWavefunctionValueAt state coordinate) *
        framework.observableActionValueAt observable state coordinate)

/-- The real expectation integral of one selected observable in one state. -/
noncomputable def expectationIntegralFormulaValueAt
    (framework : RobertsonFramework T)
    (observable : T.Observable) (state : T.State) : ℝ :=
  (framework.expectationIntegralComplexValueAt observable state).re

/-- Hermiticity makes the selected expectation integral real. -/
def ExpectationIntegralRealityFormulaAt
    (framework : RobertsonFramework T)
    (observable : T.Observable) (state : T.State) : Prop :=
  (framework.expectationIntegralComplexValueAt observable state).im = 0

/-- The complex centered-square integral before its real rms readout. -/
noncomputable def centeredSquareExpectationIntegralComplexValueAt
    (framework : RobertsonFramework T)
    (observable : T.Observable) (mean : T.Mean) (state : T.State) : Complex :=
  framework.complexIntegralValueAt
    (fun coordinate =>
      star (framework.stateWavefunctionValueAt state coordinate) *
        framework.observableActionValueAt
          (framework.centeredSquareObservableAt observable mean)
            state coordinate)

/-- The real integral of the centered-square operator used for rms spread. -/
noncomputable def centeredSquareExpectationIntegralFormulaValueAt
    (framework : RobertsonFramework T)
    (observable : T.Observable) (mean : T.Mean) (state : T.State) : ℝ :=
  (framework.centeredSquareExpectationIntegralComplexValueAt
    observable mean state).re

/-- The selected centered-square expectation has no imaginary component. -/
def CenteredSquareExpectationRealityFormulaAt
    (framework : RobertsonFramework T)
    (observable : T.Observable) (mean : T.Mean) (state : T.State) : Prop :=
  (framework.centeredSquareExpectationIntegralComplexValueAt
    observable mean state).im = 0

/-- Journal p. 164: the selected vector is (A - A0) applied to psi. -/
noncomputable def centeredOperatorStateValueAt
    (framework : RobertsonFramework T)
    (observable : T.Observable) (mean : T.Mean)
    (coordinate : T.Coordinate) : Complex :=
  framework.observableActionValueAt
    (framework.centeredObservableAt observable mean)
      framework.selectedState coordinate

/-- The doubled vectors used in the displayed Schwarz step on p. 164. -/
noncomputable def centeredSchwarzLeftValueAt
    (framework : RobertsonFramework T)
    (coordinate : T.Coordinate) : Fin 2 -> Complex :=
  robertsonSchwarzLeftAt
    (framework.centeredOperatorStateValueAt
      framework.observableA framework.meanA coordinate)

noncomputable def centeredSchwarzRightValueAt
    (framework : RobertsonFramework T)
    (coordinate : T.Coordinate) : Fin 2 -> Complex :=
  robertsonSchwarzRightAt
    (framework.centeredOperatorStateValueAt
      framework.observableB framework.meanB coordinate)

/-- The source's overlap is antisymmetric, not the single-vector covariance. -/
noncomputable def centeredSchwarzOverlapComplexValueAt
    (framework : RobertsonFramework T) : Complex :=
  framework.complexIntegralValueAt
    (fun coordinate =>
      Finset.univ.sum fun component =>
        star (framework.centeredSchwarzLeftValueAt coordinate component) *
          framework.centeredSchwarzRightValueAt coordinate component)

/-- The convention conversion is pointwise, so it requires no integral-linearity axiom. -/
theorem centered_schwarz_overlap_retains_printed_integrand
    (framework : RobertsonFramework T) :
    framework.centeredSchwarzOverlapComplexValueAt =
      framework.complexIntegralValueAt (fun coordinate =>
        star (framework.centeredOperatorStateValueAt
          framework.observableA framework.meanA coordinate) *
            framework.centeredOperatorStateValueAt
              framework.observableB framework.meanB coordinate -
        framework.centeredOperatorStateValueAt
          framework.observableA framework.meanA coordinate *
            star (framework.centeredOperatorStateValueAt
              framework.observableB framework.meanB coordinate)) := by
  unfold centeredSchwarzOverlapComplexValueAt
  congr 1
  funext coordinate
  exact robertson_schwarz_pairing_is_the_printed_antisymmetric_integrand _ _

noncomputable def centeredSchwarzNormSquareValueAt
    (framework : RobertsonFramework T)
    (vectors : T.Coordinate -> Fin 2 -> Complex) : Real :=
  (framework.complexIntegralValueAt
    (fun coordinate => Finset.univ.sum fun component =>
      star (vectors coordinate component) * vectors coordinate component)).re

/-- Integration by parts identifies each doubled norm as twice the variance. -/
def CenteredSchwarzNormCalibrationFormulaAt
    (framework : RobertsonFramework T) : Prop :=
  framework.centeredSchwarzNormSquareValueAt
      framework.centeredSchwarzLeftValueAt =
    2 * framework.centeredSquareExpectationIntegralFormulaValueAt
      framework.observableA framework.meanA framework.selectedState ∧
  framework.centeredSchwarzNormSquareValueAt
      framework.centeredSchwarzRightValueAt =
    2 * framework.centeredSquareExpectationIntegralFormulaValueAt
      framework.observableB framework.meanB framework.selectedState

/-- The imported Schwarz step retains its actual overlap and norm squares. -/
def CenteredSchwarzInequalityFormulaAt
    (framework : RobertsonFramework T) : Prop :=
  Complex.normSq framework.centeredSchwarzOverlapComplexValueAt ≤
    framework.centeredSchwarzNormSquareValueAt
        framework.centeredSchwarzLeftValueAt *
      framework.centeredSchwarzNormSquareValueAt
        framework.centeredSchwarzRightValueAt

/-- The selected operator commutator AB - BA. -/
def commutatorObservableAt
    (framework : RobertsonFramework T)
    (left right : T.Observable) : T.Observable :=
  framework.observableSubtract
    (framework.observableCompose left right)
    (framework.observableCompose right left)

/-- Integration by parts turns the antisymmetric centered overlap into AB-BA. -/
def CenteredCommutatorReductionFormulaAt
    (framework : RobertsonFramework T) : Prop :=
  framework.complexIntegralValueAt
      (fun coordinate =>
        star
            (framework.stateWavefunctionValueAt
              framework.selectedState coordinate) *
          framework.observableActionValueAt
            (framework.commutatorObservableAt
              framework.observableA framework.observableB)
            framework.selectedState coordinate) =
    framework.centeredSchwarzOverlapComplexValueAt

def CenteredSchwarzProofFormulaPackageAt
    (framework : RobertsonFramework T) : Prop :=
  framework.CenteredSchwarzNormCalibrationFormulaAt ∧
    framework.CenteredSchwarzInequalityFormulaAt ∧
      framework.CenteredCommutatorReductionFormulaAt

/-- The absolute value of the selected commutator expectation. -/
noncomputable def commutatorExpectationMagnitudeFormulaValueAt
    (framework : RobertsonFramework T) : ℝ :=
  Real.sqrt
    (Complex.normSq
      (framework.complexIntegralValueAt
        (fun coordinate =>
          star
              (framework.stateWavefunctionValueAt
                framework.selectedState coordinate) *
            framework.observableActionValueAt
              (framework.commutatorObservableAt
                framework.observableA framework.observableB)
              framework.selectedState coordinate)))

/--
Journal p. 163: the selected commutator is h C / (2 pi i), written as an
equality of its action on every state and coordinate. The coefficient
observable remains paper-local.
-/
def NormalizedCommutatorActionFormulaAt
    (framework : RobertsonFramework T) : Prop :=
  ∀ state coordinate,
    framework.observableActionValueAt
        (framework.commutatorObservableAt
          framework.observableA framework.observableB)
        state coordinate =
      (Complex.ofReal framework.planckConstantValue /
          (Complex.ofReal (2 * Real.pi) * Complex.I)) *
        framework.observableActionValueAt
          framework.commutatorCoefficient state coordinate

/--
Journal p. 163: the selected Hermitian means are expectation integrals and
the selected uncertainties are nonnegative rms deviations. Integration and
operator action remain explicit readouts, but the conjugate-wavefunction
integrands and centered-square operators are visible formulas.
-/
def MeanRmsFormulaPackageAt
    (framework : RobertsonFramework T) : Prop :=
  framework.NormalizedPreparedStateFormulaAt ∧
    framework.meanValueAt framework.meanA =
      framework.expectationIntegralFormulaValueAt
        framework.observableA framework.selectedState ∧
    framework.ExpectationIntegralRealityFormulaAt
        framework.observableA framework.selectedState ∧
      framework.meanValueAt framework.meanB =
          framework.expectationIntegralFormulaValueAt
            framework.observableB framework.selectedState ∧
        framework.ExpectationIntegralRealityFormulaAt
            framework.observableB framework.selectedState ∧
          0 ≤ framework.rmsDispersionValueAt framework.dispersionA ∧
            0 ≤ framework.rmsDispersionValueAt framework.dispersionB ∧
              framework.rmsDispersionValueAt framework.dispersionA ^ 2 =
                  framework.centeredSquareExpectationIntegralFormulaValueAt
                    framework.observableA framework.meanA
                      framework.selectedState ∧
                framework.CenteredSquareExpectationRealityFormulaAt
                    framework.observableA framework.meanA
                      framework.selectedState ∧
                  framework.rmsDispersionValueAt framework.dispersionB ^ 2 =
                      framework.centeredSquareExpectationIntegralFormulaValueAt
                        framework.observableB framework.meanB
                          framework.selectedState ∧
                    framework.CenteredSquareExpectationRealityFormulaAt
                      framework.observableB framework.meanB
                        framework.selectedState

/--
Journal pp. 163-164: Robertson retains the normalized commutator action,
the real coefficient mean, the absolute commutator expectation, the selected
half-commutator bound, and the rms product inequality. The integral
evaluation and Schwarz step remain explicit imported mathematics.
-/
def GeneralCommutatorFormulaPackageAt
    (framework : RobertsonFramework T) : Prop :=
  framework.NormalizedCommutatorActionFormulaAt ∧
    framework.meanValueAt framework.commutatorCoefficientMean =
      framework.expectationIntegralFormulaValueAt
        framework.commutatorCoefficient framework.selectedState ∧
      framework.ExpectationIntegralRealityFormulaAt
          framework.commutatorCoefficient framework.selectedState ∧
        0 < framework.planckConstantValue ∧
          0 ≤ framework.commutatorExpectationMagnitudeFormulaValueAt ∧
            framework.commutatorExpectationMagnitudeFormulaValueAt =
              framework.planckConstantValue *
                  abs (framework.meanValueAt
                    framework.commutatorCoefficientMean) /
                (2 * Real.pi) ∧
              framework.boundValueAt framework.lowerBound =
                framework.commutatorExpectationMagnitudeFormulaValueAt / 2 ∧
                framework.boundValueAt framework.lowerBound ≤
                  framework.rmsDispersionValueAt framework.dispersionA *
                    framework.rmsDispersionValueAt framework.dispersionB

/-- Calibration of commutator readouts, without the desired product bound. -/
def GeneralCommutatorCalibrationAt
    (framework : RobertsonFramework T) : Prop :=
  framework.commutatorCalculatedAt
      framework.commutatorAB framework.observableA framework.observableB
        framework.selectedRegime ∧
    framework.commutatorMeanRepresentsExpectationAt
      framework.commutatorMean framework.commutatorAB
        framework.selectedState framework.selectedRegime ∧
    framework.lowerBoundIsHalfAbsoluteCommutatorMeanAt
      framework.lowerBound framework.commutatorMean framework.commutatorAB
        framework.selectedState framework.selectedRegime ∧
    framework.NormalizedCommutatorActionFormulaAt ∧
    framework.meanValueAt framework.commutatorCoefficientMean =
      framework.expectationIntegralFormulaValueAt
        framework.commutatorCoefficient framework.selectedState ∧
    framework.ExpectationIntegralRealityFormulaAt
      framework.commutatorCoefficient framework.selectedState ∧
    0 < framework.planckConstantValue ∧
    framework.commutatorExpectationMagnitudeFormulaValueAt =
      framework.planckConstantValue *
          abs (framework.meanValueAt framework.commutatorCoefficientMean) /
        (2 * Real.pi) ∧
    framework.boundValueAt framework.lowerBound =
      framework.commutatorExpectationMagnitudeFormulaValueAt / 2

/-- The selected product relation means the inequality between its rms readouts. -/
def DispersionProductReadoutAgreementAt
    (framework : RobertsonFramework T) : Prop :=
  framework.dispersionProductBoundedBelowAt
      framework.dispersionA framework.dispersionB framework.lowerBound
        framework.selectedState framework.selectedDescription
          framework.selectedSystem framework.selectedRegime ↔
    framework.boundValueAt framework.lowerBound ≤
      framework.rmsDispersionValueAt framework.dispersionA *
        framework.rmsDispersionValueAt framework.dispersionB

/--
The two displayed normalizations on pp. 163-164 imply Robertson's familiar
h |C0| / (4 pi) value for the selected lower bound. This is checked algebra
over the retained readouts; it does not prove the imported Schwarz step.
-/
theorem general_formula_package_identifies_robertson_bound
    (framework : RobertsonFramework T)
    (formulas : framework.GeneralCommutatorFormulaPackageAt) :
    framework.boundValueAt framework.lowerBound =
      framework.planckConstantValue *
          abs (framework.meanValueAt framework.commutatorCoefficientMean) /
        (4 * Real.pi) := by
  rcases formulas with
    ⟨_normalizedCommutator, _coefficientMean, _coefficientReality,
      _positiveH, _nonnegativeCommutator, commutatorFormula,
      boundFormula, _productFormula⟩
  rw [boundFormula, commutatorFormula]
  ring

def MeanRmsSetup
    (framework : RobertsonFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.selectedRegime ∧
    framework.statePreparedAt
        framework.selectedState framework.selectedDescription
          framework.selectedSystem framework.selectedRegime ∧
      framework.observableSelectedAt
          framework.observableA framework.selectedDescription
            framework.selectedSystem framework.selectedRegime ∧
        framework.observableSelectedAt
            framework.observableB framework.selectedDescription
              framework.selectedSystem framework.selectedRegime ∧
          framework.hermitianAt
              framework.observableA framework.selectedDescription
                framework.selectedRegime ∧
            framework.hermitianAt
                framework.observableB framework.selectedDescription
                  framework.selectedRegime ∧
              framework.meanRepresentsExpectationAt
                  framework.meanA framework.observableA
                    framework.selectedState framework.selectedRegime ∧
                framework.meanRepresentsExpectationAt
                    framework.meanB framework.observableB
                      framework.selectedState framework.selectedRegime ∧
                  framework.rmsDispersionRepresentsDeviationAt
                      framework.dispersionA framework.meanA
                        framework.observableA framework.selectedState
                          framework.selectedRegime ∧
                    framework.rmsDispersionRepresentsDeviationAt
                      framework.dispersionB framework.meanB
                        framework.observableB framework.selectedState
                          framework.selectedRegime ∧
                      framework.MeanRmsFormulaPackageAt ∧
                        framework.DispersionProductReadoutAgreementAt

/-- The definition route itself retains Robertson's printed mean/rms
equalities, not merely the older representation predicates. -/
theorem mean_rms_setup_retains_printed_formulas
    (framework : RobertsonFramework T)
    (setup : framework.MeanRmsSetup) :
    framework.MeanRmsFormulaPackageAt := by
  rcases setup with
    ⟨_valid, _prepared, _selectedA, _selectedB, _hermitianA, _hermitianB,
      _meanA, _meanB, _spreadA, _spreadB, formulas⟩
  exact formulas.1

def OneParticleLinearOperatorProofLocalSetup
    (framework : RobertsonFramework T) : Prop :=
  framework.oneParticleSystemAt
      framework.selectedSystem framework.selectedRegime ∧
    framework.operatorLinearInMomentaAt
        framework.observableA framework.selectedRegime ∧
      framework.operatorLinearInMomentaAt
          framework.observableB framework.selectedRegime ∧
        framework.hermiticityCoefficientConditionsAt
            framework.observableA framework.selectedRegime ∧
          framework.hermiticityCoefficientConditionsAt
              framework.observableB framework.selectedRegime ∧
            framework.integrationByPartsBoundaryTermVanishesAt
                framework.selectedState framework.observableA
                  framework.selectedRegime ∧
              framework.integrationByPartsBoundaryTermVanishesAt
                  framework.selectedState framework.observableB
                    framework.selectedRegime ∧
                framework.schwarzInequalityApplicableAt
                  framework.selectedState framework.observableA
                    framework.observableB framework.selectedRegime ∧
                  framework.CenteredSchwarzProofFormulaPackageAt

def OneParticleLinearOperatorProofSetup
    (framework : RobertsonFramework T) : Prop :=
  framework.MeanRmsSetup ∧
    framework.OneParticleLinearOperatorProofLocalSetup

/-- Direct physical outputs of Robertson's sketched proof. -/
def GeneralCommutatorUncertaintyResult
    (framework : RobertsonFramework T) : Prop :=
  framework.commutatorCalculatedAt
        framework.commutatorAB framework.observableA framework.observableB
          framework.selectedRegime ∧
    framework.commutatorMeanRepresentsExpectationAt
        framework.commutatorMean framework.commutatorAB
          framework.selectedState framework.selectedRegime ∧
      framework.lowerBoundIsHalfAbsoluteCommutatorMeanAt
          framework.lowerBound framework.commutatorMean
            framework.commutatorAB framework.selectedState
              framework.selectedRegime ∧
        framework.dispersionProductBoundedBelowAt
          framework.dispersionA framework.dispersionB framework.lowerBound
            framework.selectedState framework.selectedDescription
              framework.selectedSystem framework.selectedRegime ∧
          framework.GeneralCommutatorFormulaPackageAt

/-- The remaining commutator calibration, not a supplied uncertainty bound. -/
def SchwarzCommutatorCalculation
    (framework : RobertsonFramework T) : Prop :=
  framework.OneParticleLinearOperatorProofSetup →
    framework.GeneralCommutatorCalibrationAt

/-- The doubled Schwarz norms give the factor four before taking square roots. -/
theorem proof_setup_bounds_actual_doubled_overlap
    (framework : RobertsonFramework T)
    (setup : framework.OneParticleLinearOperatorProofSetup) :
    Complex.normSq framework.centeredSchwarzOverlapComplexValueAt ≤
      4 * (framework.rmsDispersionValueAt framework.dispersionA *
        framework.rmsDispersionValueAt framework.dispersionB) ^ 2 := by
  rcases framework.mean_rms_setup_retains_printed_formulas setup.1 with
    ⟨_normalization, _meanA, _realityA, _meanB, _realityB,
      _nonnegativeA, _nonnegativeB, varianceA, _centeredRealityA,
      varianceB, _centeredRealityB⟩
  rcases setup.2 with
    ⟨_oneParticle, _linearA, _linearB, _coefficientsA, _coefficientsB,
      _boundaryA, _boundaryB, _applicable, norms, schwarz, _reduction⟩
  rcases norms with ⟨normA, normB⟩
  unfold CenteredSchwarzInequalityFormulaAt at schwarz
  rw [normA, normB, ← varianceA, ← varianceB] at schwarz
  nlinarith [schwarz]

/-- The final half-absolute-commutator bound follows from the source setup alone. -/
theorem proof_setup_derives_half_absolute_commutator_bound
    (framework : RobertsonFramework T)
    (setup : framework.OneParticleLinearOperatorProofSetup) :
    framework.commutatorExpectationMagnitudeFormulaValueAt / 2 ≤
      framework.rmsDispersionValueAt framework.dispersionA *
        framework.rmsDispersionValueAt framework.dispersionB := by
  have squareBound := framework.proof_setup_bounds_actual_doubled_overlap setup
  rcases framework.mean_rms_setup_retains_printed_formulas setup.1 with
    ⟨_normalization, _meanA, _realityA, _meanB, _realityB,
      nonnegativeA, nonnegativeB, _varianceA, _centeredRealityA,
      _varianceB, _centeredRealityB⟩
  rcases setup.2 with
    ⟨_oneParticle, _linearA, _linearB, _coefficientsA, _coefficientsB,
      _boundaryA, _boundaryB, _applicable, _norms, _schwarz, reduction⟩
  unfold commutatorExpectationMagnitudeFormulaValueAt
  rw [reduction]
  have productNonnegative := mul_nonneg nonnegativeA nonnegativeB
  have squareRoot := Real.sq_sqrt
    (Complex.normSq_nonneg framework.centeredSchwarzOverlapComplexValueAt)
  have squareRootNonnegative := Real.sqrt_nonneg
    (Complex.normSq framework.centeredSchwarzOverlapComplexValueAt)
  nlinarith [sq_nonneg
    (Real.sqrt (Complex.normSq framework.centeredSchwarzOverlapComplexValueAt) -
      2 * (framework.rmsDispersionValueAt framework.dispersionA *
        framework.rmsDispersionValueAt framework.dispersionB))]

/-- Named outputs are calibrated to the inequality deduced from doubled Schwarz. -/
theorem schwarz_commutator_calculation_derives_general_result
    (framework : RobertsonFramework T)
    (setup : framework.OneParticleLinearOperatorProofSetup)
    (calculation : framework.SchwarzCommutatorCalculation) :
    framework.GeneralCommutatorUncertaintyResult := by
  rcases calculation setup with
    ⟨commutator, mean, lowerBound, normalized, coefficientMean,
      coefficientReality, positiveH, magnitude, bound⟩
  have product := framework.proof_setup_derives_half_absolute_commutator_bound setup
  rw [← bound] at product
  rcases setup.1 with
    ⟨_valid, _prepared, _selectedA, _selectedB, _hermitianA, _hermitianB,
      _meanA, _meanB, _spreadA, _spreadB, _formulas, agreement⟩
  exact ⟨commutator, mean, lowerBound, agreement.mpr product,
    normalized, coefficientMean, coefficientReality, positiveH,
    Real.sqrt_nonneg _, magnitude, bound, product⟩

/-- Terminal consumers recover calibration from direct outputs without a proof contract. -/
theorem general_commutator_result_retains_calibration
    (framework : RobertsonFramework T)
    (result : framework.GeneralCommutatorUncertaintyResult) :
    framework.GeneralCommutatorCalibrationAt := by
  rcases result with
    ⟨commutator, mean, lowerBound, _product, normalized, coefficientMean,
      coefficientReality, positiveH, _nonnegativeMagnitude, magnitude, bound,
      _productFormula⟩
  exact ⟨commutator, mean, lowerBound, normalized, coefficientMean,
    coefficientReality, positiveH, magnitude, bound⟩

def EstablishedGeneralCommutatorUncertainty
    (framework : RobertsonFramework T) : Prop :=
  framework.OneParticleLinearOperatorProofSetup ∧
    framework.GeneralCommutatorUncertaintyResult

theorem schwarz_commutator_calculation_establishes_general_uncertainty
    (framework : RobertsonFramework T)
    (setup : framework.OneParticleLinearOperatorProofSetup)
    (calculation : framework.SchwarzCommutatorCalculation) :
    framework.EstablishedGeneralCommutatorUncertainty := by
  exact ⟨setup,
    framework.schwarz_commutator_calculation_derives_general_result setup calculation⟩

/--
The established general route retains the printed real-valued formula
package, rather than only the named commutator and product relations.
-/
theorem established_general_uncertainty_retains_printed_formulas
    (framework : RobertsonFramework T)
    (general : framework.EstablishedGeneralCommutatorUncertainty) :
    framework.GeneralCommutatorFormulaPackageAt := by
  rcases general with
    ⟨_setup, _commutator, _mean, _bound, _product, formulas⟩
  exact formulas

/-- The selected state is normalized by its conjugate-weighted integral. -/
theorem established_general_uncertainty_retains_normalized_wavefunction
    (framework : RobertsonFramework T)
    (general : framework.EstablishedGeneralCommutatorUncertainty) :
    framework.NormalizedPreparedStateFormulaAt :=
  (framework.mean_rms_setup_retains_printed_formulas general.1.1).1

/-- The paper route retains the centered overlap, not only a named Schwarz rule. -/
theorem established_general_uncertainty_retains_centered_schwarz_formulas
    (framework : RobertsonFramework T)
    (general : framework.EstablishedGeneralCommutatorUncertainty) :
    framework.CenteredSchwarzProofFormulaPackageAt := by
  rcases general.1.2 with
    ⟨_oneParticle, _linearA, _linearB, _coefficientsA, _coefficientsB,
      _boundaryA, _boundaryB, _schwarzApplicable, centeredFormulas⟩
  exact centeredFormulas

/-- The source's doubled overlap is the actual commutator expectation. -/
theorem established_general_uncertainty_retains_centered_commutator_reduction
    (framework : RobertsonFramework T)
    (general : framework.EstablishedGeneralCommutatorUncertainty) :
    framework.CenteredCommutatorReductionFormulaAt :=
  (framework.established_general_uncertainty_retains_centered_schwarz_formulas
    general).2.2

/-- The doubled-vector inequality retains both factors of two in the rms values. -/
theorem established_general_uncertainty_bounds_actual_centered_overlap
    (framework : RobertsonFramework T)
    (general : framework.EstablishedGeneralCommutatorUncertainty) :
    Complex.normSq framework.centeredSchwarzOverlapComplexValueAt ≤
      4 * (framework.rmsDispersionValueAt framework.dispersionA *
        framework.rmsDispersionValueAt framework.dispersionB) ^ 2 :=
  framework.proof_setup_bounds_actual_doubled_overlap general.1

def toStateDispersionUncertaintyContext
    (framework : RobertsonFramework T) :
    StateDispersionUncertaintyContext
      T.Description T.System T.State T.Observable
        T.Dispersion T.Bound T.Regime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.selectedSystem
  selectedState := framework.selectedState
  selectedLeftObservable := framework.observableA
  selectedRightObservable := framework.observableB
  selectedLeftDispersion := framework.dispersionA
  selectedRightDispersion := framework.dispersionB
  selectedLowerBound := framework.lowerBound
  selectedRegime := framework.selectedRegime
  validity := framework.validity
  statePreparedAt := framework.statePreparedAt
  observableSelectedAt := framework.observableSelectedAt
  dispersionRepresentsStateSpreadAt :=
    fun dispersion observable state _ _ regime =>
      ∃ mean,
        framework.meanRepresentsExpectationAt mean observable state regime ∧
          framework.rmsDispersionRepresentsDeviationAt
            dispersion mean observable state regime
  lowerBoundForPairInStateAt :=
    fun bound left right state _ _ regime =>
      ∃ commutator mean,
        framework.commutatorCalculatedAt
            commutator left right regime ∧
          framework.commutatorMeanRepresentsExpectationAt
              mean commutator state regime ∧
            framework.lowerBoundIsHalfAbsoluteCommutatorMeanAt
              bound mean commutator state regime
  dispersionProductBoundedBelowAt :=
    framework.dispersionProductBoundedBelowAt
  strictlyPositiveBoundAt := framework.boundStrictlyPositiveAt

def sharedStateDispersionModel
    (framework : RobertsonFramework T) :
    StateDispersionUncertaintyModel
      T.Description T.System T.State T.Observable
        T.Dispersion T.Bound T.Regime :=
  framework.toStateDispersionUncertaintyContext.selectedModel

theorem state_dispersion_uncertainty_model_retains_paper_semantics
    (framework : RobertsonFramework T) :
    framework.toStateDispersionUncertaintyContext
      |>.SelectedStateDispersionUncertaintySemanticsAt
        framework.sharedStateDispersionModel :=
  rfl

/-!
Robertson's raw one-particle setup and Schwarz-commutator calculation build
the shared route before the paper-local established result is packaged.
-/
theorem robertson_source_inputs_make_shared_dispersion_route_applicable
    (framework : RobertsonFramework T)
    (setup : framework.OneParticleLinearOperatorProofSetup)
    (calculation : framework.SchwarzCommutatorCalculation) :
    framework.toStateDispersionUncertaintyContext
      |>.StateDispersionUncertaintyRouteApplicableAt
        framework.sharedStateDispersionModel := by
  let context := framework.toStateDispersionUncertaintyContext
  let model := framework.sharedStateDispersionModel
  have retained :
      context.SelectedStateDispersionUncertaintySemanticsAt model :=
    framework.state_dispersion_uncertainty_model_retains_paper_semantics
  rcases framework.schwarz_commutator_calculation_derives_general_result
      setup calculation with
    ⟨commutatorCalculated, commutatorMean, lowerBound, product, _formulas⟩
  rcases setup.1 with
    ⟨valid, prepared, selectedA, selectedB, hermitianA, hermitianB,
      meanA, meanB, spreadA, spreadB, _meanRmsFormulas⟩
  have selected :
      context.SelectedStateObservableSetupAt model :=
    ⟨valid, prepared, selectedA, selectedB⟩
  have dispersions :
      context.DispersionReadoutCalculationAt model := by
    intro _
    exact
      ⟨⟨framework.meanA, meanA, spreadA⟩,
        ⟨framework.meanB, meanB, spreadB⟩⟩
  have lowerBound :
      context.LowerBoundCalculationAt model := by
    intro _
    exact
      ⟨framework.commutatorAB, framework.commutatorMean,
        commutatorCalculated, commutatorMean, lowerBound⟩
  have product :
      context.DispersionProductCalculationAt model := by
    intro _ _ _ _
    exact product
  exact
    context.setup_and_calculations_make_dispersion_route_applicable
      retained selected dispersions lowerBound product

theorem robertson_inputs_make_shared_dispersion_route_applicable
    (framework : RobertsonFramework T)
    (general : framework.EstablishedGeneralCommutatorUncertainty) :
    framework.toStateDispersionUncertaintyContext
      |>.StateDispersionUncertaintyRouteApplicableAt
        framework.sharedStateDispersionModel :=
  framework
    |>.robertson_source_inputs_make_shared_dispersion_route_applicable
      general.1 (fun _setup =>
        framework.general_commutator_result_retains_calibration general.2)

/--
Robertson's prepared-state commutator calculation structurally explains the
selected state-dependent dispersion bound. The adapter starts from the
source-local route and does not consume the established shared uncertainty
endpoint.
-/
theorem
    robertson_general_result_realizes_structural_state_dispersion_bound_explanation
    (framework : RobertsonFramework T)
    (general : framework.EstablishedGeneralCommutatorUncertainty) :
    framework.toStateDispersionUncertaintyContext
      |>.RouteStructuralStateDispersionBoundExplanationAt
        framework.sharedStateDispersionModel :=
  framework.toStateDispersionUncertaintyContext
    |>.applicable_route_realizes_structural_state_dispersion_bound_explanation
      (framework.robertson_inputs_make_shared_dispersion_route_applicable
        general)

/-!
Robertson's source relation preserves the route on journal pp. 163-164: the
Hermitian rms setup for a one-particle system and the integration-by-parts,
Schwarz, and commutator calculation.
-/
def robertsonStateDispersionDerivationObtains
    (framework : RobertsonFramework T) :
    RobertsonStateDispersionDerivation -> Prop
  | .schwarzCommutatorWithIntegrationByParts =>
      framework.OneParticleLinearOperatorProofSetup ∧
        framework.SchwarzCommutatorCalculation

/-!
The Schwarz-commutator route realizes Robertson's source-sensitive
state-dispersion explanation. It consumes neither the paper-local established
result, established shared uncertainty, nor the ordinary explanation.
-/
theorem
    schwarz_commutator_route_realizes_source_structural_state_dispersion_bound_explanation
    (framework : RobertsonFramework T)
    (setup : framework.OneParticleLinearOperatorProofSetup)
    (calculation : framework.SchwarzCommutatorCalculation) :
    framework.toStateDispersionUncertaintyContext
      |>.RouteSourceStructuralStateDispersionBoundExplanationAt
        framework.sharedStateDispersionModel
          .schwarzCommutatorWithIntegrationByParts
            framework.robertsonStateDispersionDerivationObtains := by
  exact
    framework.toStateDispersionUncertaintyContext
      |>.source_derivation_and_applicable_route_realize_source_structural_state_dispersion_bound_explanation
        .schwarzCommutatorWithIntegrationByParts
          framework.robertsonStateDispersionDerivationObtains
            ⟨setup, calculation⟩
              (framework
                |>.robertson_source_inputs_make_shared_dispersion_route_applicable
                  setup calculation)

theorem robertson_general_result_realizes_shared_state_dispersion_uncertainty
    (framework : RobertsonFramework T)
    (general : framework.EstablishedGeneralCommutatorUncertainty) :
    framework.toStateDispersionUncertaintyContext
      |>.EstablishedStateDispersionUncertaintyAt
        framework.sharedStateDispersionModel := by
  rcases general with ⟨setup, calculated⟩
  rcases setup.1 with
    ⟨valid, prepared, selectedA, selectedB, _hermitianA, _hermitianB,
      meanA, meanB, spreadA, spreadB, _meanRmsFormulas⟩
  rcases calculated with
    ⟨commutatorCalculated, commutatorMean, lowerBound, product, _formulas⟩
  have retained :=
    framework.state_dispersion_uncertainty_model_retains_paper_semantics
  exact
    ⟨retained, valid, prepared, selectedA, selectedB,
      ⟨framework.meanA, meanA, spreadA⟩,
      ⟨framework.meanB, meanB, spreadB⟩,
      ⟨framework.commutatorAB, framework.commutatorMean,
        commutatorCalculated, commutatorMean, lowerBound⟩,
      product⟩

/--
Robertson's original journal pp. 163-164 defines rms deviations, states the
half-absolute-commutator lower bound, and derives the product relation by the
Schwarz and integration-by-parts calculation. This adapter records only the
shared direct prepared-state dispersion conclusion after those paper-local
inputs have been consumed.
-/
theorem
    robertson_general_result_exhibits_nonvacuous_shared_state_dispersion_uncertainty
    (framework : RobertsonFramework T)
    (general : framework.EstablishedGeneralCommutatorUncertainty) :
    framework.sharedStateDispersionModel
      |>.NonvacuousStateDispersionUncertaintyAt := by
  exact
    framework.toStateDispersionUncertaintyContext
      |>.established_uncertainty_exhibits_nonvacuous_state_dispersion_uncertainty
        (framework
          |>.robertson_general_result_realizes_shared_state_dispersion_uncertainty
            general)

def toStateDispersionUncertaintyInterpretation
    (framework : RobertsonFramework T) :
    StateDispersionUncertaintyInterpretation
      RobertsonTheory RobertsonWorld
      T.Description T.System T.State T.Observable
        T.Dispersion T.Bound T.Regime where
  theoryUsesStateDispersionModel := fun theory model =>
    theory = .operatorQuantumMechanics ∧
      model = framework.sharedStateDispersionModel
  stateDispersionModelRepresentsWorld := fun model world =>
    world = .selectedPreparedQuantumSystem ∧
      model = framework.sharedStateDispersionModel
  theoryClaim := fun _ model claim =>
    framework.toStateDispersionUncertaintyContext.SharedClaimHoldsAt
      model claim
  physicalClaim := fun _ model claim =>
    framework.toStateDispersionUncertaintyContext.SharedClaimHoldsAt
      model claim

theorem robertson_state_dispersion_model_inputs_establish_theory_model_grounding
    (framework : RobertsonFramework T)
    (setup :
      framework.toStateDispersionUncertaintyContext
        |>.SelectedStateObservableSetupAt
          framework.sharedStateDispersionModel) :
    framework.toStateDispersionUncertaintyContext
      |>.TheoryModelGroundingAt
        framework.toStateDispersionUncertaintyInterpretation
        .operatorQuantumMechanics .selectedPreparedQuantumSystem
        framework.sharedStateDispersionModel := by
  let context := framework.toStateDispersionUncertaintyContext
  let interpretation := framework.toStateDispersionUncertaintyInterpretation
  have theoryUse :
      interpretation.theoryUsesStateDispersionModel
        .operatorQuantumMechanics
        framework.sharedStateDispersionModel :=
    ⟨rfl, rfl⟩
  have represents :
      interpretation.stateDispersionModelRepresentsWorld
        framework.sharedStateDispersionModel
        .selectedPreparedQuantumSystem :=
    ⟨rfl, rfl⟩
  apply
    context.theory_model_inputs_establish_grounding
      interpretation .operatorQuantumMechanics
        .selectedPreparedQuantumSystem framework.sharedStateDispersionModel
  · exact
      ⟨framework.state_dispersion_uncertainty_model_retains_paper_semantics,
        setup⟩
  · exact theoryUse
  · exact represents
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem robertson_general_result_establishes_grounded_shared_uncertainty
    (framework : RobertsonFramework T)
    (general : framework.EstablishedGeneralCommutatorUncertainty) :
    framework.toStateDispersionUncertaintyContext
      |>.TheoryModelGroundedStateDispersionUncertaintyAt
        framework.toStateDispersionUncertaintyInterpretation
        .operatorQuantumMechanics .selectedPreparedQuantumSystem
        framework.sharedStateDispersionModel := by
  have established :=
    framework
      |>.robertson_general_result_realizes_shared_state_dispersion_uncertainty
        general
  have sharedSetup :
      framework.toStateDispersionUncertaintyContext
        |>.SelectedStateObservableSetupAt
          framework.sharedStateDispersionModel := by
    rcases general.1.1 with
      ⟨valid, prepared, selectedA, selectedB, _hermitianA,
        _hermitianB, _meanA, _meanB, _spreadA, _spreadB,
        _meanRmsFormulas⟩
    exact ⟨valid, prepared, selectedA, selectedB⟩
  exact
    framework.toStateDispersionUncertaintyContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toStateDispersionUncertaintyInterpretation
        established
        (framework
          |>.robertson_state_dispersion_model_inputs_establish_theory_model_grounding
            sharedSetup)

theorem grounded_robertson_uncertainty_transfers_every_shared_claim
    (framework : RobertsonFramework T)
    (grounded :
      framework.toStateDispersionUncertaintyContext
        |>.TheoryModelGroundedStateDispersionUncertaintyAt
          framework.toStateDispersionUncertaintyInterpretation
          .operatorQuantumMechanics .selectedPreparedQuantumSystem
          framework.sharedStateDispersionModel) :
    ∀ claim,
      (framework.toStateDispersionUncertaintyContext
        |>.toTheoryModelContext
          framework.toStateDispersionUncertaintyInterpretation
        |>.theoryEntails
          (StateDispersionUncertaintyContext.theoryAt
            RobertsonTheory.operatorQuantumMechanics
            framework.sharedStateDispersionModel)
          claim ()) ∧
        (framework.toStateDispersionUncertaintyContext
          |>.toTheoryModelContext
            framework.toStateDispersionUncertaintyInterpretation
          |>.trueIn
            (StateDispersionUncertaintyContext.worldAt
              RobertsonWorld.selectedPreparedQuantumSystem
              framework.sharedStateDispersionModel)
            claim ()) :=
  framework.toStateDispersionUncertaintyContext
    |>.grounded_uncertainty_transfers_all_claims_to_theory_and_world
      framework.toStateDispersionUncertaintyInterpretation grounded

/--
Journal p. 164: for a canonically conjugate pair the normalized
commutator coefficient has unit magnitude.
-/
def ConjugateCoefficientFormulaAt
    (framework : RobertsonFramework T) : Prop :=
  abs (framework.meanValueAt framework.commutatorCoefficientMean) = 1

/-- Journal p. 164: the selected conjugate-pair bound is h / (4 pi). -/
def HeisenbergLowerBoundFormulaAt
    (framework : RobertsonFramework T) : Prop :=
  framework.boundValueAt framework.lowerBound =
    framework.planckConstantValue / (4 * Real.pi)

/--
Substituting the unit normalized coefficient into Robertson's retained
general formula produces the selected Heisenberg value.
-/
theorem general_formula_and_unit_coefficient_identify_heisenberg_value
    (framework : RobertsonFramework T)
    (generalFormulas : framework.GeneralCommutatorFormulaPackageAt)
    (unitCoefficient : framework.ConjugateCoefficientFormulaAt) :
    framework.HeisenbergLowerBoundFormulaAt := by
  unfold HeisenbergLowerBoundFormulaAt
  calc
    framework.boundValueAt framework.lowerBound =
        framework.planckConstantValue *
            abs (framework.meanValueAt framework.commutatorCoefficientMean) /
          (4 * Real.pi) :=
      framework.general_formula_package_identifies_robertson_bound
        generalFormulas
    _ = framework.planckConstantValue / (4 * Real.pi) := by
      rw [unitCoefficient]
      ring

def ConjugateSpecializationSetup
    (framework : RobertsonFramework T) : Prop :=
  framework.canonicalConjugateAt
      framework.observableA framework.observableB framework.selectedRegime ∧
    framework.conjugateCommutatorHasUnitCoefficientAt
      framework.commutatorAB framework.selectedRegime ∧
      framework.ConjugateCoefficientFormulaAt

def ConjugateSpecializationCalculation
    (framework : RobertsonFramework T) : Prop :=
  framework.EstablishedGeneralCommutatorUncertainty →
    framework.ConjugateSpecializationSetup →
      framework.conjugateLowerBoundIsHeisenbergValueAt
        framework.lowerBound framework.selectedRegime

def EstablishedConjugateSpecialization
    (framework : RobertsonFramework T) : Prop :=
  framework.EstablishedGeneralCommutatorUncertainty ∧
    framework.ConjugateSpecializationSetup ∧
      framework.conjugateLowerBoundIsHeisenbergValueAt
        framework.lowerBound framework.selectedRegime ∧
        framework.HeisenbergLowerBoundFormulaAt ∧
          framework.dispersionProductBoundedBelowAt
            framework.dispersionA framework.dispersionB framework.lowerBound
              framework.selectedState framework.selectedDescription
                framework.selectedSystem framework.selectedRegime

theorem conjugate_variables_recover_heisenberg_lower_bound
    (framework : RobertsonFramework T)
    (general : framework.EstablishedGeneralCommutatorUncertainty)
    (setup : framework.ConjugateSpecializationSetup)
    (calculation : framework.ConjugateSpecializationCalculation) :
    framework.EstablishedConjugateSpecialization := by
  have heisenbergFormula :=
    framework.general_formula_and_unit_coefficient_identify_heisenberg_value
      (framework.established_general_uncertainty_retains_printed_formulas
        general)
      setup.2.2
  exact
    ⟨general, setup, calculation general setup, heisenbergFormula,
      general.2.2.2.2.1⟩

/-- The conjugate specialization retains the explicit h / (4 pi) formula. -/
theorem established_conjugate_specialization_retains_heisenberg_formula
    (framework : RobertsonFramework T)
    (conjugate : framework.EstablishedConjugateSpecialization) :
    framework.HeisenbergLowerBoundFormulaAt := by
  rcases conjugate with
    ⟨_general, _setup, _namedValue, formula, _product⟩
  exact formula

/-- The h / (2 pi) unit used in Robertson's angular-momentum formulas. -/
noncomputable def angularPlanckUnitValueAt
    (framework : RobertsonFramework T) : ℝ :=
  framework.planckConstantValue / (2 * Real.pi)

/-- Journal p. 164: the displayed l-m reduction of the angular bound. -/
def AngularReducedQuantumNumberFormulaAt
    (framework : RobertsonFramework T) : Prop :=
  framework.quantumNumberValueAt framework.angularQuantumNumberM *
      (framework.quantumNumberValueAt framework.angularQuantumNumberM + 1) ≤
    framework.quantumNumberValueAt framework.angularQuantumNumberL *
      (framework.quantumNumberValueAt framework.angularQuantumNumberL + 1)

/--
Journal p. 164: Robertson's angular example keeps the selected component
means, total-square value, transverse rms squares, vanishing z dispersion,
the displayed oriented lower bound, and the final l-m relation. These are
paper-local readouts; no spherical-harmonic or angular-operator theorem is
silently imported into the shared uncertainty framework.
-/
def AngularMomentumFormulaPackageAt
    (framework : RobertsonFramework T) : Prop :=
  0 ≤ framework.rmsDispersionValueAt framework.angularDispersionX ∧
    0 ≤ framework.rmsDispersionValueAt framework.angularDispersionY ∧
      0 ≤ framework.rmsDispersionValueAt framework.angularDispersionZ ∧
        framework.angularMeanValueAt
            framework.angularObservableZ framework.angularState =
          framework.quantumNumberValueAt framework.angularQuantumNumberM *
            framework.angularPlanckUnitValueAt ∧
          framework.angularTotalSquareValueAt framework.angularState =
            framework.quantumNumberValueAt framework.angularQuantumNumberL *
                (framework.quantumNumberValueAt
                    framework.angularQuantumNumberL + 1) *
              framework.angularPlanckUnitValueAt ^ 2 ∧
            framework.angularMeanValueAt
                framework.angularObservableX framework.angularState = 0 ∧
              framework.angularMeanValueAt
                  framework.angularObservableY framework.angularState = 0 ∧
                framework.rmsDispersionValueAt
                    framework.angularDispersionX ^ 2 =
                  (framework.quantumNumberValueAt
                        framework.angularQuantumNumberL *
                      (framework.quantumNumberValueAt
                          framework.angularQuantumNumberL + 1) -
                    framework.quantumNumberValueAt
                        framework.angularQuantumNumberM ^ 2) / 2 *
                    framework.angularPlanckUnitValueAt ^ 2 ∧
                  framework.rmsDispersionValueAt
                      framework.angularDispersionY ^ 2 =
                    (framework.quantumNumberValueAt
                          framework.angularQuantumNumberL *
                        (framework.quantumNumberValueAt
                            framework.angularQuantumNumberL + 1) -
                      framework.quantumNumberValueAt
                          framework.angularQuantumNumberM ^ 2) / 2 *
                      framework.angularPlanckUnitValueAt ^ 2 ∧
                    framework.rmsDispersionValueAt
                        framework.angularDispersionZ = 0 ∧
                      framework.boundValueAt framework.angularBound =
                        framework.planckConstantValue / (4 * Real.pi) *
                          framework.angularMeanValueAt
                            framework.angularObservableZ
                              framework.angularState ∧
                        framework.boundValueAt framework.angularBound ≤
                          framework.rmsDispersionValueAt
                              framework.angularDispersionX *
                            framework.rmsDispersionValueAt
                              framework.angularDispersionY ∧
                          framework.AngularReducedQuantumNumberFormulaAt

/-- Journal p. 164: the extremal state is the value-level choice m = l. -/
def ExtremalMagneticFormulaAt
    (framework : RobertsonFramework T) : Prop :=
  framework.quantumNumberValueAt framework.angularQuantumNumberM =
    framework.quantumNumberValueAt framework.angularQuantumNumberL

/-- The reduced l-m inequality is an equality on Robertson's m = l branch. -/
def ReducedAngularRelationSaturatedAt
    (framework : RobertsonFramework T) : Prop :=
  framework.quantumNumberValueAt framework.angularQuantumNumberM *
      (framework.quantumNumberValueAt framework.angularQuantumNumberM + 1) =
    framework.quantumNumberValueAt framework.angularQuantumNumberL *
      (framework.quantumNumberValueAt framework.angularQuantumNumberL + 1)

theorem extremal_magnetic_formula_saturates_reduced_relation
    (framework : RobertsonFramework T)
    (extremal : framework.ExtremalMagneticFormulaAt) :
    framework.ReducedAngularRelationSaturatedAt := by
  unfold ReducedAngularRelationSaturatedAt
  rw [extremal]

/--
Journal p. 164: Mx My - My Mx = -h Mz / (2 pi i), retained as
an equality of the selected component actions on every state and coordinate.
-/
def AngularMomentumCommutatorActionFormulaAt
    (framework : RobertsonFramework T) : Prop :=
  ∀ state coordinate,
    framework.observableActionValueAt
        (framework.commutatorObservableAt
          framework.angularObservableX framework.angularObservableY)
        state coordinate =
      -(Complex.ofReal framework.planckConstantValue /
          (Complex.ofReal (2 * Real.pi) * Complex.I)) *
        framework.observableActionValueAt
          framework.angularObservableZ state coordinate

def AngularMomentumSetup
    (framework : RobertsonFramework T) : Prop :=
  framework.angularStateRepresentsPreparedStateAt
      framework.angularState framework.selectedState framework.selectedRegime ∧
    framework.angularMomentumCommutationAt
        framework.angularObservableX framework.angularObservableY
          framework.angularObservableZ framework.selectedRegime ∧
      framework.AngularMomentumCommutatorActionFormulaAt ∧
        framework.angularStateHasQuantumNumbersAt
            framework.angularState framework.angularQuantumNumberL
              framework.angularQuantumNumberM framework.selectedRegime

def AngularMomentumCalculation
    (framework : RobertsonFramework T) : Prop :=
  framework.EstablishedGeneralCommutatorUncertainty →
    framework.AngularMomentumSetup →
      framework.angularMeansCalculatedAt
          framework.angularState framework.angularObservableX
            framework.angularObservableY framework.angularObservableZ
              framework.selectedRegime ∧
        framework.angularDispersionsCalculatedAt
            framework.angularState framework.angularDispersionX
              framework.angularDispersionY framework.angularDispersionZ
                framework.selectedRegime ∧
          framework.angularUncertaintyBoundAt
              framework.angularDispersionX framework.angularDispersionY
                framework.angularBound framework.angularState
                  framework.selectedRegime ∧
            framework.angularInequalityReducesToQuantumNumberRelationAt
              framework.angularQuantumNumberL framework.angularQuantumNumberM
                framework.selectedRegime ∧
              framework.AngularMomentumFormulaPackageAt

def EstablishedAngularMomentumUncertainty
    (framework : RobertsonFramework T) : Prop :=
  framework.EstablishedGeneralCommutatorUncertainty ∧
    framework.AngularMomentumSetup ∧
      framework.angularMeansCalculatedAt
          framework.angularState framework.angularObservableX
            framework.angularObservableY framework.angularObservableZ
              framework.selectedRegime ∧
        framework.angularDispersionsCalculatedAt
            framework.angularState framework.angularDispersionX
              framework.angularDispersionY framework.angularDispersionZ
                framework.selectedRegime ∧
          framework.angularUncertaintyBoundAt
              framework.angularDispersionX framework.angularDispersionY
                framework.angularBound framework.angularState
                  framework.selectedRegime ∧
            framework.angularInequalityReducesToQuantumNumberRelationAt
              framework.angularQuantumNumberL framework.angularQuantumNumberM
                framework.selectedRegime ∧
              framework.AngularMomentumFormulaPackageAt

theorem angular_momentum_commutator_yields_quantum_number_inequality
    (framework : RobertsonFramework T)
    (general : framework.EstablishedGeneralCommutatorUncertainty)
    (setup : framework.AngularMomentumSetup)
    (calculation : framework.AngularMomentumCalculation) :
    framework.EstablishedAngularMomentumUncertainty :=
  ⟨general, setup, calculation general setup⟩

/-- The angular route retains Robertson's displayed component formulas. -/
theorem established_angular_uncertainty_retains_printed_formulas
    (framework : RobertsonFramework T)
    (angular : framework.EstablishedAngularMomentumUncertainty) :
    framework.AngularMomentumFormulaPackageAt := by
  rcases angular with
    ⟨_general, _setup, _means, _dispersions, _bound, _relation, formulas⟩
  exact formulas

def ExtremalMagneticStateSetup
    (framework : RobertsonFramework T) : Prop :=
  framework.extremalMagneticStateAt
      framework.angularState framework.angularQuantumNumberL
        framework.angularQuantumNumberM framework.selectedRegime ∧
    framework.ExtremalMagneticFormulaAt

def AngularSaturationCalculation
    (framework : RobertsonFramework T) : Prop :=
  framework.EstablishedAngularMomentumUncertainty →
    framework.ExtremalMagneticStateSetup →
      framework.angularBoundSaturatedAt
          framework.angularState framework.angularDispersionX
            framework.angularDispersionY framework.angularBound
              framework.selectedRegime ∧
        framework.angularInequalityMostRestrictiveAt
          framework.angularObservableX framework.angularObservableY
            framework.selectedRegime

def EstablishedAngularSaturation
    (framework : RobertsonFramework T) : Prop :=
  framework.angularBoundSaturatedAt
      framework.angularState framework.angularDispersionX
        framework.angularDispersionY framework.angularBound
          framework.selectedRegime ∧
    framework.angularInequalityMostRestrictiveAt
      framework.angularObservableX framework.angularObservableY
        framework.selectedRegime ∧
      framework.ReducedAngularRelationSaturatedAt

theorem extremal_magnetic_state_saturates_angular_uncertainty_bound
    (framework : RobertsonFramework T)
    (angular : framework.EstablishedAngularMomentumUncertainty)
    (extremal : framework.ExtremalMagneticStateSetup)
    (calculation : framework.AngularSaturationCalculation) :
    framework.EstablishedAngularSaturation := by
  rcases calculation angular extremal with ⟨saturated, restrictive⟩
  exact
    ⟨saturated, restrictive,
      framework.extremal_magnetic_formula_saturates_reduced_relation
        extremal.2⟩

/-- The saturation result retains the value-level equality of the reduced
l-m relation, not only the named optimality assessment. -/
theorem established_angular_saturation_retains_reduced_equality
    (framework : RobertsonFramework T)
    (saturation : framework.EstablishedAngularSaturation) :
    framework.ReducedAngularRelationSaturatedAt :=
  saturation.2.2

def PolynomialOperatorScopeAssessment
    (framework : RobertsonFramework T) : Prop :=
  framework.operatorsExpandableInMomentumPowersAt
      framework.observableA framework.observableB framework.selectedRegime →
    framework.generalProofFollowsSameLinesAt
      framework.observableA framework.observableB framework.selectedRegime

theorem polynomial_operator_extension_retains_author_scope_assessment
    (framework : RobertsonFramework T)
    (assessment : framework.PolynomialOperatorScopeAssessment)
    (expandable :
      framework.operatorsExpandableInMomentumPowersAt
        framework.observableA framework.observableB framework.selectedRegime) :
    framework.generalProofFollowsSameLinesAt
      framework.observableA framework.observableB framework.selectedRegime :=
  assessment expandable

namespace Countermodels

structure ReducedGeneralCommutatorReadout where
  dispersionAUnits : Nat
  dispersionBUnits : Nat
  lowerBoundUnits : Nat
  planckOverFourPiUnits : Nat
  commutatorCoefficientMagnitude : Nat
  commutatorMagnitudeUnits : Nat

def ReducedGeneralCommutatorReadout.HasDispersionProductBound
    (readout : ReducedGeneralCommutatorReadout) : Prop :=
  0 < readout.dispersionAUnits ∧
    0 < readout.dispersionBUnits ∧
      readout.lowerBoundUnits ≤
        readout.dispersionAUnits * readout.dispersionBUnits

def ReducedGeneralCommutatorReadout.RetainsPrintedCommutatorFormulas
    (readout : ReducedGeneralCommutatorReadout) : Prop :=
  readout.commutatorMagnitudeUnits =
      2 * readout.planckOverFourPiUnits *
        readout.commutatorCoefficientMagnitude ∧
    readout.lowerBoundUnits =
      readout.planckOverFourPiUnits *
        readout.commutatorCoefficientMagnitude

def boundedProductWithWrongCommutator : ReducedGeneralCommutatorReadout where
  dispersionAUnits := 2
  dispersionBUnits := 2
  lowerBoundUnits := 1
  planckOverFourPiUnits := 1
  commutatorCoefficientMagnitude := 2
  commutatorMagnitudeUnits := 1

theorem
    named_general_uncertainty_relations_do_not_supply_printed_formulas :
    boundedProductWithWrongCommutator.HasDispersionProductBound ∧
      ¬boundedProductWithWrongCommutator.RetainsPrintedCommutatorFormulas := by
  simp [ReducedGeneralCommutatorReadout.HasDispersionProductBound,
    ReducedGeneralCommutatorReadout.RetainsPrintedCommutatorFormulas,
    boundedProductWithWrongCommutator]

structure ReducedAngularMomentumReadout where
  quantumNumberL : Nat
  quantumNumberM : Nat
  hbarUnits : Nat
  meanXUnits : Nat
  meanYUnits : Nat
  meanZUnits : Nat
  dispersionXSquaredUnits : Nat
  dispersionYSquaredUnits : Nat
  dispersionZUnits : Nat
  transverseProductUnits : Nat
  angularBoundUnits : Nat

def ReducedAngularMomentumReadout.HasAngularProductBound
    (readout : ReducedAngularMomentumReadout) : Prop :=
  readout.angularBoundUnits ≤ readout.transverseProductUnits

def ReducedAngularMomentumReadout.RetainsPrintedAngularFormulas
    (readout : ReducedAngularMomentumReadout) : Prop :=
  readout.meanXUnits = 0 ∧
    readout.meanYUnits = 0 ∧
      readout.meanZUnits = readout.quantumNumberM * readout.hbarUnits ∧
        2 * readout.dispersionXSquaredUnits =
            (readout.quantumNumberL * (readout.quantumNumberL + 1) -
              readout.quantumNumberM ^ 2) * readout.hbarUnits ^ 2 ∧
          readout.dispersionYSquaredUnits =
            readout.dispersionXSquaredUnits ∧
            readout.dispersionZUnits = 0 ∧
              readout.quantumNumberM * (readout.quantumNumberM + 1) ≤
                readout.quantumNumberL * (readout.quantumNumberL + 1)

def angularBoundWithWrongMean : ReducedAngularMomentumReadout where
  quantumNumberL := 1
  quantumNumberM := 1
  hbarUnits := 2
  meanXUnits := 0
  meanYUnits := 0
  meanZUnits := 0
  dispersionXSquaredUnits := 2
  dispersionYSquaredUnits := 2
  dispersionZUnits := 0
  transverseProductUnits := 2
  angularBoundUnits := 1

theorem named_angular_relations_do_not_supply_printed_formulas :
    angularBoundWithWrongMean.HasAngularProductBound ∧
      ¬angularBoundWithWrongMean.RetainsPrintedAngularFormulas := by
  norm_num [ReducedAngularMomentumReadout.HasAngularProductBound,
    ReducedAngularMomentumReadout.RetainsPrintedAngularFormulas,
    angularBoundWithWrongMean]

structure ReducedSchwarzProofReadout where
  preparedStateCount : Nat
  hermitianObservableCount : Nat
  boundaryTermMagnitudeUnits : Nat
  availableSchwarzPairs : Nat
  dispersionProductUnits : Nat
  lowerBoundUnits : Nat

def ReducedSchwarzProofReadout.HasProofSetup
    (readout : ReducedSchwarzProofReadout) : Prop :=
  0 < readout.preparedStateCount ∧
    2 ≤ readout.hermitianObservableCount ∧
      readout.boundaryTermMagnitudeUnits = 0 ∧
        0 < readout.availableSchwarzPairs

def ReducedSchwarzProofReadout.HasUncertaintyResult
    (readout : ReducedSchwarzProofReadout) : Prop :=
  readout.lowerBoundUnits ≤ readout.dispersionProductUnits

def ReducedSchwarzProofReadout.HasSchwarzCalculation
    (readout : ReducedSchwarzProofReadout) : Prop :=
  readout.HasProofSetup → readout.HasUncertaintyResult

def unavailableSchwarzPair : ReducedSchwarzProofReadout where
  preparedStateCount := 1
  hermitianObservableCount := 2
  boundaryTermMagnitudeUnits := 0
  availableSchwarzPairs := 0
  dispersionProductUnits := 0
  lowerBoundUnits := 1

theorem vacuous_schwarz_calculation_does_not_establish_uncertainty :
    unavailableSchwarzPair.HasSchwarzCalculation ∧
      ¬(unavailableSchwarzPair.HasProofSetup ∧
        unavailableSchwarzPair.HasUncertaintyResult) := by
  simp [ReducedSchwarzProofReadout.HasProofSetup,
    ReducedSchwarzProofReadout.HasUncertaintyResult,
    ReducedSchwarzProofReadout.HasSchwarzCalculation,
    unavailableSchwarzPair]

structure ReducedMeanRmsReadout where
  representedExpectationSamples : Nat
  meanAUnits : Int
  meanBUnits : Int
  dispersionAUnits : Nat
  dispersionBUnits : Nat
  lowerBoundUnits : Nat

def ReducedMeanRmsReadout.HasMeanAndRmsDefinitions
    (readout : ReducedMeanRmsReadout) : Prop :=
  0 < readout.representedExpectationSamples

def ReducedMeanRmsReadout.HasCommutatorInequality
    (readout : ReducedMeanRmsReadout) : Prop :=
  readout.lowerBoundUnits ≤
    readout.dispersionAUnits * readout.dispersionBUnits

def definedMeansWithoutProductBound : ReducedMeanRmsReadout where
  representedExpectationSamples := 1
  meanAUnits := 0
  meanBUnits := 0
  dispersionAUnits := 0
  dispersionBUnits := 0
  lowerBoundUnits := 1

theorem mean_and_rms_definitions_do_not_supply_commutator_inequality :
    definedMeansWithoutProductBound.HasMeanAndRmsDefinitions ∧
      ¬definedMeansWithoutProductBound.HasCommutatorInequality := by
  simp [ReducedMeanRmsReadout.HasMeanAndRmsDefinitions,
    ReducedMeanRmsReadout.HasCommutatorInequality,
    definedMeansWithoutProductBound]

structure ReducedCommutatorBoundReadout where
  calculatedCommutatorSamples : Nat
  commutatorExpectationMagnitudeUnits : Nat
  lowerBoundUnits : Nat

def ReducedCommutatorBoundReadout.HasCalculatedCommutator
    (readout : ReducedCommutatorBoundReadout) : Prop :=
  0 < readout.calculatedCommutatorSamples

def ReducedCommutatorBoundReadout.HasPositiveStateBound
    (readout : ReducedCommutatorBoundReadout) : Prop :=
  0 < readout.commutatorExpectationMagnitudeUnits ∧
    0 < readout.lowerBoundUnits

def vanishingCommutatorExpectation : ReducedCommutatorBoundReadout where
  calculatedCommutatorSamples := 1
  commutatorExpectationMagnitudeUnits := 0
  lowerBoundUnits := 0

theorem a_calculated_commutator_need_not_give_a_positive_state_bound :
    vanishingCommutatorExpectation.HasCalculatedCommutator ∧
      ¬vanishingCommutatorExpectation.HasPositiveStateBound := by
  simp [ReducedCommutatorBoundReadout.HasCalculatedCommutator,
    ReducedCommutatorBoundReadout.HasPositiveStateBound,
    vanishingCommutatorExpectation]

structure ReducedAngularBoundReadout where
  dispersionProductUnits : Nat
  angularLowerBoundUnits : Nat

def ReducedAngularBoundReadout.SatisfiesAngularUncertainty
    (readout : ReducedAngularBoundReadout) : Prop :=
  readout.angularLowerBoundUnits ≤ readout.dispersionProductUnits

def ReducedAngularBoundReadout.SaturatesAngularUncertainty
    (readout : ReducedAngularBoundReadout) : Prop :=
  readout.dispersionProductUnits = readout.angularLowerBoundUnits

def strictAngularBound : ReducedAngularBoundReadout where
  dispersionProductUnits := 2
  angularLowerBoundUnits := 1

theorem angular_uncertainty_does_not_imply_saturation :
    strictAngularBound.SatisfiesAngularUncertainty ∧
      ¬strictAngularBound.SaturatesAngularUncertainty := by
  simp [ReducedAngularBoundReadout.SatisfiesAngularUncertainty,
    ReducedAngularBoundReadout.SaturatesAngularUncertainty,
    strictAngularBound]

structure ReducedOperatorScopeReadout where
  linearMomentumOperatorCount : Nat
  maximumMomentumPower : Nat
  analyzedMomentumPower : Nat

def ReducedOperatorScopeReadout.HasLinearMomentumProof
    (readout : ReducedOperatorScopeReadout) : Prop :=
  2 ≤ readout.linearMomentumOperatorCount

def ReducedOperatorScopeReadout.IsExpandableInMomentumPowers
    (readout : ReducedOperatorScopeReadout) : Prop :=
  1 < readout.maximumMomentumPower

def ReducedOperatorScopeReadout.HasPolynomialExtension
    (readout : ReducedOperatorScopeReadout) : Prop :=
  readout.maximumMomentumPower ≤ readout.analyzedMomentumPower

def linearProofWithUnanalyzedQuadraticTerms : ReducedOperatorScopeReadout where
  linearMomentumOperatorCount := 2
  maximumMomentumPower := 2
  analyzedMomentumPower := 1

theorem linear_operator_proof_does_not_establish_polynomial_extension :
    linearProofWithUnanalyzedQuadraticTerms.HasLinearMomentumProof ∧
      linearProofWithUnanalyzedQuadraticTerms.IsExpandableInMomentumPowers ∧
      ¬linearProofWithUnanalyzedQuadraticTerms.HasPolynomialExtension := by
  simp [ReducedOperatorScopeReadout.HasLinearMomentumProof,
    ReducedOperatorScopeReadout.IsExpandableInMomentumPowers,
    ReducedOperatorScopeReadout.HasPolynomialExtension,
    linearProofWithUnanalyzedQuadraticTerms]

end Countermodels

end RobertsonFramework

end PhysicsLogic.Papers.Robertson1929
