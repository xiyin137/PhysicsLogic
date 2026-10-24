import PhysicsLogic.Framework.ProjectorValuationObstruction
import PhysicsLogic.Paradigm.Contextuality
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sign
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Bell's 1966 Hidden-Variable Analysis

Bell separates four questions that are often conflated:

1. whether quantum statistics can be decomposed into dispersion-free states;
2. whether those states must obey linearity across incompatible experiments;
3. whether projector values may be independent of the complete compatible
   measurement arrangement;
4. whether a physically serious completion can retain locality.

The mathematical no-go calculations remain explicit hypotheses. Lean checks
the logical conclusions Bell draws from them and the qualifications he keeps.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.Bell1966

open PhysicsLogic.Paradigm.Contextuality
open PhysicsLogic.Framework.ProjectorValuationObstruction

universe uState uObservable uContext uHidden

inductive BellProjectorTheory where
  | dimensionGreaterThanTwoQuantumTheory

inductive BellProjectorWorld where
  | selectedProjectorMeasurementSituation

/-- Bell's Gleason-to-apparatus-dependence derivation in section V. -/
inductive BellProjectorContextualityDerivation where
  | gleasonApparatusDependence

/--
Value-level readout for Bell's section-II spin-one-half construction.  The
readout keeps the 2-by-2 observable, its spectrum, the hidden outcome as a
function of Bell's parameter, and the uniform average separate from the
generic hidden-variable vocabulary below.
-/
structure SpinHalfFormulaReadout where
  observableMatrixValueAt : Fin 2 -> Fin 2 -> Complex
  spectralValueAt : Real -> Prop
  hiddenOutcomeValueAt : Real -> Real
  alphaValue : Real
  betaXValue : Real
  betaYValue : Real
  betaZValue : Real
  uniformAverageValue : Real

namespace SpinHalfFormulaReadout

/-- The Euclidean length of Bell's rotated coefficient vector `beta`. -/
noncomputable def betaNormValue
    (readout : SpinHalfFormulaReadout) : Real :=
  Real.sqrt
    (readout.betaXValue ^ 2 +
      readout.betaYValue ^ 2 + readout.betaZValue ^ 2)

/--
Bell's `X`: use the first nonzero rotated component in the order
`beta_z`, `beta_x`, `beta_y`.
-/
def directionComponentValue
    (readout : SpinHalfFormulaReadout) : Real :=
  if readout.betaZValue ≠ 0 then readout.betaZValue
  else if readout.betaXValue ≠ 0 then readout.betaXValue
  else readout.betaYValue

/--
Bell's hidden outcome has only two spectral choices. The isolated threshold
therefore needs a binary sign convention; `Real.sign 0 = 0` would instead
manufacture a third, nonspectral outcome and make the entire construction
uninhabitable. Its choice at one hidden-parameter value does not affect the
uniform average.
-/
def binaryThresholdSignValue (value : Real) : Real :=
  if value < 0 then -1 else 1

theorem binary_threshold_sign_always_selects_an_eigenvalue_sign
    (value : Real) :
    binaryThresholdSignValue value = -1 ∨
      binaryThresholdSignValue value = 1 := by
  by_cases negative : value < 0
  · exact Or.inl (by simp [binaryThresholdSignValue, negative])
  · exact Or.inr (by simp [binaryThresholdSignValue, negative])

theorem ternary_real_sign_at_threshold_is_not_a_binary_spin_outcome :
    Real.sign (0 : Real) ≠ (-1 : Real) ∧
      Real.sign (0 : Real) ≠ (1 : Real) := by
  norm_num

/--
Entrywise form of equation (1), `alpha + beta dot sigma`, in the Pauli
convention used by Bell after rotating the spinor to `(1, 0)`.
-/
noncomputable def pauliObservableEntryValueAt
    (readout : SpinHalfFormulaReadout)
    (row column : Fin 2) : Complex :=
  if row = (0 : Fin 2) then
    if column = (0 : Fin 2) then
      Complex.ofReal (readout.alphaValue + readout.betaZValue)
    else
      Complex.ofReal readout.betaXValue -
        Complex.I * Complex.ofReal readout.betaYValue
  else
    if column = (0 : Fin 2) then
      Complex.ofReal readout.betaXValue +
        Complex.I * Complex.ofReal readout.betaYValue
    else
      Complex.ofReal (readout.alphaValue - readout.betaZValue)

/-- SLAC preprint p. 4, equation (1): the selected Hermitian observable is
literally the 2-by-2 matrix `alpha + beta dot sigma`. -/
def EquationOnePauliObservableAt
    (readout : SpinHalfFormulaReadout) : Prop :=
  forall row column,
    readout.observableMatrixValueAt row column =
      readout.pauliObservableEntryValueAt row column

/-- SLAC preprint p. 4, equation (2): the only two spectral values are
`alpha + |beta|` and `alpha - |beta|`. -/
def EquationTwoSpectrumAt
    (readout : SpinHalfFormulaReadout) : Prop :=
  forall value,
    readout.spectralValueAt value ↔
      value = readout.alphaValue + readout.betaNormValue ∨
        value = readout.alphaValue - readout.betaNormValue

/--
SLAC preprint p. 5, equation (3): for every hidden parameter in Bell's
interval, the chosen eigenvalue is fixed by the two sign factors.  The
positive-norm and nonzero-direction clauses select the nontrivial branch on
which Bell's printed sign rule is defined.
-/
def EquationThreeHiddenOutcomeAt
    (readout : SpinHalfFormulaReadout) : Prop :=
  0 < readout.betaNormValue ∧
    readout.directionComponentValue ≠ 0 ∧
      forall lambda,
        -(1 / 2 : Real) ≤ lambda ->
          lambda ≤ (1 / 2 : Real) ->
            readout.hiddenOutcomeValueAt lambda =
              readout.alphaValue +
                readout.betaNormValue *
                  binaryThresholdSignValue
                    (lambda * readout.betaNormValue +
                      (1 / 2 : Real) * abs readout.betaZValue) *
                  Real.sign readout.directionComponentValue ∧
              readout.spectralValueAt
                (readout.hiddenOutcomeValueAt lambda)

/--
SLAC preprint p. 5: uniform averaging over `lambda` in
`[-1/2, 1/2]` returns the quantum expectation `alpha + beta_z`.
Integrability is retained as imported mathematics rather than silently
proved in the paper parser.
-/
noncomputable def UniformAverageFormulaAt
    (readout : SpinHalfFormulaReadout) : Prop :=
  IntervalIntegrable readout.hiddenOutcomeValueAt MeasureTheory.volume
      (-(1 / 2 : Real)) (1 / 2 : Real) ∧
    readout.uniformAverageValue =
      intervalIntegral readout.hiddenOutcomeValueAt
        (-(1 / 2 : Real)) (1 / 2 : Real) MeasureTheory.volume ∧
      readout.uniformAverageValue =
        readout.alphaValue + readout.betaZValue

/-- Bell's complete section-II value-level formula package. -/
def EquationsOneThroughThreeAndUniformAverageFormulaAt
    (readout : SpinHalfFormulaReadout) : Prop :=
  readout.EquationOnePauliObservableAt ∧
    readout.EquationTwoSpectrumAt ∧
      readout.EquationThreeHiddenOutcomeAt ∧
        readout.UniformAverageFormulaAt

theorem source_formula_retains_equations_one_through_three_and_average
    (readout : SpinHalfFormulaReadout)
    (formula : readout.EquationsOneThroughThreeAndUniformAverageFormulaAt) :
    readout.EquationOnePauliObservableAt ∧
      readout.EquationTwoSpectrumAt ∧
        readout.EquationThreeHiddenOutcomeAt ∧
          readout.UniformAverageFormulaAt :=
  formula

/-- An actual spin-up system with the measured Pauli observable `sigma_z`. -/
def alignedPhysicalSpinHalfReadout : SpinHalfFormulaReadout where
  observableMatrixValueAt := fun row column =>
    if row = column then
      if row = (0 : Fin 2) then 1 else -1
    else 0
  spectralValueAt := fun value => value = 1 ∨ value = -1
  hiddenOutcomeValueAt := fun _ => 1
  alphaValue := 0
  betaXValue := 0
  betaYValue := 0
  betaZValue := 1
  uniformAverageValue := 1

/--
The printed spin model is inhabited, including the previously problematic
endpoint `lambda = -1/2`, its exact Pauli spectrum, and its literal uniform
hidden-variable integral.
-/
theorem aligned_spin_half_readout_realizes_all_printed_formulas :
    alignedPhysicalSpinHalfReadout
      |>.EquationsOneThroughThreeAndUniformAverageFormulaAt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row column
    fin_cases row <;> fin_cases column <;>
      norm_num [EquationOnePauliObservableAt,
        alignedPhysicalSpinHalfReadout, pauliObservableEntryValueAt]
  · intro value
    simp [alignedPhysicalSpinHalfReadout, betaNormValue]
  · refine ⟨by norm_num [alignedPhysicalSpinHalfReadout, betaNormValue],
      by norm_num [alignedPhysicalSpinHalfReadout, directionComponentValue], ?_⟩
    intro parameter lower _upper
    have nonnegative : 0 ≤ parameter + (1 / 2 : Real) := by
      linarith
    have thresholdNonnegative : 0 ≤ parameter + (2 : Real)⁻¹ := by
      norm_num at nonnegative ⊢
      exact nonnegative
    constructor
    · simp [alignedPhysicalSpinHalfReadout, betaNormValue,
        directionComponentValue, binaryThresholdSignValue,
        not_lt.mpr thresholdNonnegative]
    · norm_num [alignedPhysicalSpinHalfReadout]
  · refine ⟨?_, ?_, ?_⟩
    · change
        IntervalIntegrable (fun _ : Real => (1 : Real))
          MeasureTheory.volume (-(1 / 2 : Real)) (1 / 2 : Real)
      exact intervalIntegrable_const
    · norm_num [alignedPhysicalSpinHalfReadout]
      rfl
    · norm_num [alignedPhysicalSpinHalfReadout]

theorem aligned_spin_half_threshold_is_still_a_spectral_outcome :
    alignedPhysicalSpinHalfReadout.hiddenOutcomeValueAt
        (-(1 / 2 : Real)) = 1 ∧
      alignedPhysicalSpinHalfReadout.spectralValueAt
        (alignedPhysicalSpinHalfReadout.hiddenOutcomeValueAt
          (-(1 / 2 : Real))) := by
  norm_num [alignedPhysicalSpinHalfReadout]

end SpinHalfFormulaReadout

/-- The three distinct Stern-Gerlach arrangements in Bell's section III. -/
structure IncompatibleSpinAdditionReadout where
  firstOrientationValueAt : Fin 2 -> Real
  secondOrientationValueAt : Fin 2 -> Real
  summedOrientationValueAt : Fin 2 -> Real
  firstOutcomeValue : Real
  secondOutcomeValue : Real
  summedOutcomeValue : Real

namespace IncompatibleSpinAdditionReadout

def RetainsPrintedSternGerlachArrangements
    (readout : IncompatibleSpinAdditionReadout) : Prop :=
  readout.firstOrientationValueAt 0 = 1 ∧
    readout.firstOrientationValueAt 1 = 0 ∧
      readout.secondOrientationValueAt 0 = 0 ∧
        readout.secondOrientationValueAt 1 = 1 ∧
          readout.summedOrientationValueAt 0 = 1 ∧
            readout.summedOrientationValueAt 1 = 1 ∧
              readout.firstOutcomeValue = 1 ∧
                readout.secondOutcomeValue = 1 ∧
                  0 < readout.summedOutcomeValue ∧
                    readout.summedOutcomeValue ^ 2 = 2

theorem incompatible_sum_eigenvalue_is_not_the_sum_of_individual_values
    (readout : IncompatibleSpinAdditionReadout)
    (source : readout.RetainsPrintedSternGerlachArrangements) :
    readout.summedOutcomeValue ≠
      readout.firstOutcomeValue + readout.secondOutcomeValue := by
  intro additive
  have first := source.2.2.2.2.2.2.1
  have second := source.2.2.2.2.2.2.2.1
  have square := source.2.2.2.2.2.2.2.2.2
  rw [first, second] at additive
  nlinarith

end IncompatibleSpinAdditionReadout

/-- The noncollinear rank-one projectors used against Jauch-Piron axiom B. -/
structure NoncommutingProjectorMeetReadout where
  firstProjectorEntryValueAt : Fin 2 -> Fin 2 -> Real
  secondProjectorEntryValueAt : Fin 2 -> Fin 2 -> Real
  meetProjectorEntryValueAt : Fin 2 -> Fin 2 -> Real
  firstAssignedValue : Real
  secondAssignedValue : Real
  meetAssignedValue : Real

namespace NoncommutingProjectorMeetReadout

def RetainsPrintedNoncollinearProjectors
    (readout : NoncommutingProjectorMeetReadout) : Prop :=
  readout.firstProjectorEntryValueAt 0 0 = 1 ∧
    readout.firstProjectorEntryValueAt 0 1 = 0 ∧
      readout.firstProjectorEntryValueAt 1 0 = 0 ∧
        readout.firstProjectorEntryValueAt 1 1 = 0 ∧
          readout.secondProjectorEntryValueAt 0 0 = 9 / 25 ∧
            readout.secondProjectorEntryValueAt 0 1 = 12 / 25 ∧
              readout.secondProjectorEntryValueAt 1 0 = 12 / 25 ∧
                readout.secondProjectorEntryValueAt 1 1 = 16 / 25 ∧
                  (∀ first second,
                    readout.meetProjectorEntryValueAt first second = 0) ∧
                    readout.firstAssignedValue = 1 ∧
                      readout.secondAssignedValue = 1 ∧
                        readout.meetAssignedValue = 0

def ProjectorsCommute
    (readout : NoncommutingProjectorMeetReadout) : Prop :=
  readout.firstProjectorEntryValueAt 0 0 *
      readout.secondProjectorEntryValueAt 0 1 +
    readout.firstProjectorEntryValueAt 0 1 *
      readout.secondProjectorEntryValueAt 1 1 =
  readout.secondProjectorEntryValueAt 0 0 *
      readout.firstProjectorEntryValueAt 0 1 +
    readout.secondProjectorEntryValueAt 0 1 *
      readout.firstProjectorEntryValueAt 1 1

theorem printed_noncollinear_projectors_do_not_commute
    (readout : NoncommutingProjectorMeetReadout)
    (source : readout.RetainsPrintedNoncollinearProjectors) :
    ¬readout.ProjectorsCommute := by
  intro commute
  change
    readout.firstProjectorEntryValueAt 0 0 *
        readout.secondProjectorEntryValueAt 0 1 +
      readout.firstProjectorEntryValueAt 0 1 *
        readout.secondProjectorEntryValueAt 1 1 =
    readout.secondProjectorEntryValueAt 0 0 *
        readout.firstProjectorEntryValueAt 0 1 +
      readout.secondProjectorEntryValueAt 0 1 *
        readout.firstProjectorEntryValueAt 1 1 at commute
  rw [source.1, source.2.1, source.2.2.2.1,
    source.2.2.2.2.1, source.2.2.2.2.2.1,
    source.2.2.2.2.2.2.2.1] at commute
  have nonzero : (12 / 25 : Real) ≠ 0 := by norm_num
  simp only [one_mul, zero_mul, mul_zero, add_zero] at commute
  exact nonzero commute

end NoncommutingProjectorMeetReadout

/--
Section V's uniform hidden parameter and the cumulative Born-weight interval
for one selected projector in two complete apparatus dispositions.
-/
structure ContextualProjectorPartitionReadout where
  hiddenParameterValue : Real
  firstPrecedingWeightValue : Real
  firstSelectedWeightValue : Real
  firstFollowingWeightValue : Real
  secondPrecedingWeightValue : Real
  secondSelectedWeightValue : Real
  secondFollowingWeightValue : Real
  selectedBornProbabilityValue : Real
  firstAssignedValue : Real
  secondAssignedValue : Real

namespace ContextualProjectorPartitionReadout

def RetainsPrintedCumulativeIntervals
    (readout : ContextualProjectorPartitionReadout) : Prop :=
  0 ≤ readout.hiddenParameterValue ∧
    readout.hiddenParameterValue < 1 ∧
      0 ≤ readout.firstPrecedingWeightValue ∧
        0 ≤ readout.firstSelectedWeightValue ∧
          0 ≤ readout.firstFollowingWeightValue ∧
            0 ≤ readout.secondPrecedingWeightValue ∧
              0 ≤ readout.secondSelectedWeightValue ∧
                0 ≤ readout.secondFollowingWeightValue ∧
                  readout.firstPrecedingWeightValue +
                      readout.firstSelectedWeightValue +
                        readout.firstFollowingWeightValue = 1 ∧
                    readout.secondPrecedingWeightValue +
                        readout.secondSelectedWeightValue +
                          readout.secondFollowingWeightValue = 1 ∧
                      readout.firstSelectedWeightValue =
                          readout.selectedBornProbabilityValue ∧
                        readout.secondSelectedWeightValue =
                            readout.selectedBornProbabilityValue ∧
                          readout.firstAssignedValue =
                            (if readout.firstPrecedingWeightValue ≤
                                  readout.hiddenParameterValue ∧
                                  readout.hiddenParameterValue <
                                    readout.firstPrecedingWeightValue +
                                      readout.firstSelectedWeightValue
                              then 1 else 0) ∧
                            readout.secondAssignedValue =
                              (if readout.secondPrecedingWeightValue ≤
                                    readout.hiddenParameterValue ∧
                                    readout.hiddenParameterValue <
                                      readout.secondPrecedingWeightValue +
                                        readout.secondSelectedWeightValue
                                then 1 else 0)

def SameSelectedBornProbability
    (readout : ContextualProjectorPartitionReadout) : Prop :=
  readout.firstSelectedWeightValue =
      readout.selectedBornProbabilityValue ∧
    readout.secondSelectedWeightValue =
      readout.selectedBornProbabilityValue

def ContextIndependentSelectedValue
    (readout : ContextualProjectorPartitionReadout) : Prop :=
  readout.firstAssignedValue = readout.secondAssignedValue

theorem source_partition_preserves_context_independent_quantum_probability
    (readout : ContextualProjectorPartitionReadout)
    (partition : readout.RetainsPrintedCumulativeIntervals) :
    readout.SameSelectedBornProbability :=
  ⟨partition.2.2.2.2.2.2.2.2.2.2.1,
    partition.2.2.2.2.2.2.2.2.2.2.2.1⟩

end ContextualProjectorPartitionReadout

/-- Bell's two-particle positions in section VI are ordinary spatial vectors. -/
abbrev BohmPosition := Fin 3 -> Real

/--
Value-level readout for Bell's section-VI sketch of Bohm's two-spin-particle
completion. The differential values are imported mathematical readouts; the
displayed density, Schrödinger equation, and guidance laws remain literal.
-/
structure BohmEquationReadout where
  waveComponentValueAt :
    Fin 2 -> Fin 2 -> BohmPosition -> BohmPosition -> Real -> Complex
  densityValueAt : BohmPosition -> BohmPosition -> Real -> Real
  timeDerivativeValueAt :
    Fin 2 -> Fin 2 -> BohmPosition -> BohmPosition -> Real -> Complex
  firstLaplacianValueAt :
    Fin 2 -> Fin 2 -> BohmPosition -> BohmPosition -> Real -> Complex
  secondLaplacianValueAt :
    Fin 2 -> Fin 2 -> BohmPosition -> BohmPosition -> Real -> Complex
  interactionPotentialValueAt : BohmPosition -> Real
  firstAnalyzingFieldComponentValueAt : BohmPosition -> Fin 3 -> Real
  secondAnalyzingFieldComponentValueAt : BohmPosition -> Fin 3 -> Real
  firstMagneticMomentValue : Real
  secondMagneticMomentValue : Real
  firstGradientComponentValueAt :
    Fin 2 -> Fin 2 -> Fin 3 ->
      BohmPosition -> BohmPosition -> Real -> Complex
  secondGradientComponentValueAt :
    Fin 2 -> Fin 2 -> Fin 3 ->
      BohmPosition -> BohmPosition -> Real -> Complex
  firstVelocityComponentValueAt :
    Fin 3 -> BohmPosition -> BohmPosition -> Real -> Real
  secondVelocityComponentValueAt :
    Fin 3 -> BohmPosition -> BohmPosition -> Real -> Real

namespace BohmEquationReadout

def relativePositionValue
    (firstPosition secondPosition : BohmPosition) : BohmPosition :=
  fun axis => firstPosition axis - secondPosition axis

/-- The three Pauli matrices, used entrywise in Bell's equation (8). -/
def pauliMatrixEntryValueAt
    (axis : Fin 3) (row column : Fin 2) : Complex :=
  if axis = (0 : Fin 3) then
    if row = column then 0 else 1
  else if axis = (1 : Fin 3) then
    if row = column then 0
    else if row = (0 : Fin 2) then -Complex.I else Complex.I
  else
    if row = column then
      if row = (0 : Fin 2) then 1 else -1
    else 0

/-- The first-particle spin-field action in Bell's equation (8). -/
noncomputable def firstSpinFieldActionValueAt
    (readout : BohmEquationReadout)
    (firstSpin secondSpin : Fin 2)
    (firstPosition secondPosition : BohmPosition)
    (time : Real) : Complex :=
  Finset.sum Finset.univ fun sourceSpin =>
    Finset.sum Finset.univ fun axis =>
      pauliMatrixEntryValueAt axis firstSpin sourceSpin *
        Complex.ofReal
          (readout.firstAnalyzingFieldComponentValueAt
            firstPosition axis) *
          readout.waveComponentValueAt sourceSpin secondSpin
            firstPosition secondPosition time

/-- The second-particle spin-field action in Bell's equation (8). -/
noncomputable def secondSpinFieldActionValueAt
    (readout : BohmEquationReadout)
    (firstSpin secondSpin : Fin 2)
    (firstPosition secondPosition : BohmPosition)
    (time : Real) : Complex :=
  Finset.sum Finset.univ fun sourceSpin =>
    Finset.sum Finset.univ fun axis =>
      pauliMatrixEntryValueAt axis secondSpin sourceSpin *
        Complex.ofReal
          (readout.secondAnalyzingFieldComponentValueAt
            secondPosition axis) *
          readout.waveComponentValueAt firstSpin sourceSpin
            firstPosition secondPosition time

/--
SLAC preprint p. 16: the configuration-space probability density is the sum
of squared moduli over both spin indices.
-/
def DensityFormulaAt
    (readout : BohmEquationReadout) : Prop :=
  forall firstPosition secondPosition time,
    readout.densityValueAt firstPosition secondPosition time =
      Finset.sum Finset.univ fun firstSpin =>
        Finset.sum Finset.univ fun secondSpin =>
          Complex.normSq
            (readout.waveComponentValueAt firstSpin secondSpin
              firstPosition secondPosition time)

/--
SLAC preprint p. 15, equation (8), componentwise. The time derivative,
two Laplacians, and potential are retained as imported readouts; the
Hamiltonian's two Pauli-field actions are explicit finite sums.
-/
def EquationEightSchrodingerFormulaAt
    (readout : BohmEquationReadout) : Prop :=
  forall firstSpin secondSpin firstPosition secondPosition time,
    readout.timeDerivativeValueAt firstSpin secondSpin
        firstPosition secondPosition time =
      (-Complex.I) *
        (-readout.firstLaplacianValueAt firstSpin secondSpin
            firstPosition secondPosition time -
          readout.secondLaplacianValueAt firstSpin secondSpin
            firstPosition secondPosition time +
          Complex.ofReal
              (readout.interactionPotentialValueAt
                (relativePositionValue firstPosition secondPosition)) *
            readout.waveComponentValueAt firstSpin secondSpin
              firstPosition secondPosition time +
          Complex.ofReal readout.firstMagneticMomentValue *
            readout.firstSpinFieldActionValueAt firstSpin secondSpin
              firstPosition secondPosition time +
          Complex.ofReal readout.secondMagneticMomentValue *
            readout.secondSpinFieldActionValueAt firstSpin secondSpin
              firstPosition secondPosition time)

/-- The numerator of the first guidance equation in Bell's equation (9). -/
noncomputable def firstGuidanceNumeratorValueAt
    (readout : BohmEquationReadout)
    (axis : Fin 3)
    (firstPosition secondPosition : BohmPosition)
    (time : Real) : Real :=
  (Finset.sum Finset.univ fun firstSpin =>
      Finset.sum Finset.univ fun secondSpin =>
        star
            (readout.waveComponentValueAt firstSpin secondSpin
              firstPosition secondPosition time) *
          readout.firstGradientComponentValueAt firstSpin secondSpin axis
            firstPosition secondPosition time).im

/-- The numerator of the second guidance equation in Bell's equation (9). -/
noncomputable def secondGuidanceNumeratorValueAt
    (readout : BohmEquationReadout)
    (axis : Fin 3)
    (firstPosition secondPosition : BohmPosition)
    (time : Real) : Real :=
  (Finset.sum Finset.univ fun firstSpin =>
      Finset.sum Finset.univ fun secondSpin =>
        star
            (readout.waveComponentValueAt firstSpin secondSpin
              firstPosition secondPosition time) *
          readout.secondGradientComponentValueAt firstSpin secondSpin axis
            firstPosition secondPosition time).im

/--
SLAC preprint p. 16, equation (9): both hidden positions follow the
configuration-space current divided by the same nonzero density.
-/
def EquationNineGuidanceFormulaAt
    (readout : BohmEquationReadout) : Prop :=
  forall firstPosition secondPosition time,
    readout.densityValueAt firstPosition secondPosition time ≠ 0 ->
      forall axis,
        readout.firstVelocityComponentValueAt axis
            firstPosition secondPosition time =
          (readout.densityValueAt
              firstPosition secondPosition time)⁻¹ *
            readout.firstGuidanceNumeratorValueAt axis
              firstPosition secondPosition time ∧
          readout.secondVelocityComponentValueAt axis
              firstPosition secondPosition time =
            (readout.densityValueAt
                firstPosition secondPosition time)⁻¹ *
              readout.secondGuidanceNumeratorValueAt axis
                firstPosition secondPosition time

/-- Bell's complete value-level equations-(8)-(9) package. -/
def EquationsEightAndNineFormulaAt
    (readout : BohmEquationReadout) : Prop :=
  readout.DensityFormulaAt ∧
    readout.EquationEightSchrodingerFormulaAt ∧
      readout.EquationNineGuidanceFormulaAt

theorem source_formula_retains_equations_eight_and_nine
    (readout : BohmEquationReadout)
    (formula : readout.EquationsEightAndNineFormulaAt) :
    readout.DensityFormulaAt ∧
      readout.EquationEightSchrodingerFormulaAt ∧
        readout.EquationNineGuidanceFormulaAt :=
  formula

end BohmEquationReadout

/-- Paper-local semantic data for Bell's discussion. -/
structure HiddenVariableFramework
    (State : Type uState) (Observable : Type uObservable)
    (Context : Type uContext) (HiddenState : Type uHidden) where
  availableIn : Observable → Context → Prop
  compatibleIn : Observable → Observable → Context → Prop
  sumObservable : Observable → Observable → Observable
  meetObservable : Observable → Observable → Observable
  referenceContext : Observable → Context
  quantumExpectation : State → Observable → Real
  hiddenValue : HiddenState → Observable → Context → Real
  spectralValue : Observable → Real → Prop
  hiddenAverage : State → (HiddenState → Real) → Real
  projectorConstraint : Context → (Observable → Real) → Prop
  completeProjectorContext : Context → Prop
  quantumStateSpaceDimension : Nat
  selectedSpinState : State
  selectedSpinHiddenState : HiddenState
  selectedSpinObservable : Observable
  selectedSpinContext : Context
  spinHalfFormulaReadout : SpinHalfFormulaReadout
  incompatibleSpinAdditionReadout : IncompatibleSpinAdditionReadout
  noncommutingProjectorMeetReadout : NoncommutingProjectorMeetReadout
  contextualProjectorPartitionReadout : ContextualProjectorPartitionReadout
  selectedProjectorFirstContext : Context
  selectedProjectorSecondContext : Context
  spinObservableMatrixValueAt : Observable -> Fin 2 -> Fin 2 -> Complex
  hiddenParameterValue : HiddenState -> Real
  selectedProjector : Observable
  selectedBohmState : State
  selectedLeftArrangement : Context
  selectedRightArrangement : Context
  bohmEquationReadout : BohmEquationReadout
  bohmWaveComponentValueAt :
    State -> Fin 2 -> Fin 2 -> BohmPosition -> BohmPosition -> Real -> Complex
  bohmDensityValueAt :
    State -> BohmPosition -> BohmPosition -> Real -> Real
  bohmInteractionPotentialValueAt : State -> BohmPosition -> Real
  bohmFirstAnalyzingFieldComponentValueAt :
    Context -> BohmPosition -> Fin 3 -> Real
  bohmSecondAnalyzingFieldComponentValueAt :
    Context -> BohmPosition -> Fin 3 -> Real
  bohmFirstMagneticMomentValueAt : State -> Real
  bohmSecondMagneticMomentValueAt : State -> Real
  bohmDifferentialReadoutRepresentsAt :
    BohmEquationReadout -> State -> Prop
  configurationDistributedByState : State → Prop
  guidanceLawDeterministicAt : State → Prop
  reproducesPositionStatisticsAt : State → Prop
  waveFunctionFactorizes : State → Prop
  analyzingArrangement : Context → Prop
  distantArrangementAffectsLocalTrajectory :
    State → Context → Context → Prop

namespace HiddenVariableFramework

variable
  {State : Type uState} {Observable : Type uObservable}
  {Context : Type uContext} {HiddenState : Type uHidden}

def QuantumExpectationsRecoveredAt
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (state : State) : Prop :=
  ∀ observable context,
    framework.availableIn observable context →
      framework.hiddenAverage state
          (fun hiddenState =>
            framework.hiddenValue hiddenState observable context) =
        framework.quantumExpectation state observable

def DispersionFree
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (hiddenState : HiddenState) : Prop :=
  ∀ observable context,
    framework.availableIn observable context →
      framework.spectralValue observable
        (framework.hiddenValue hiddenState observable context)

def HasDispersionFreeDecompositionAt
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (state : State) : Prop :=
  framework.QuantumExpectationsRecoveredAt state ∧
    ∃ hiddenState, framework.DispersionFree hiddenState

def ContextIndependentAt
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (hiddenState : HiddenState) : Prop :=
  ∀ observable firstContext secondContext,
    framework.availableIn observable firstContext →
      framework.availableIn observable secondContext →
        framework.hiddenValue hiddenState observable firstContext =
          framework.hiddenValue hiddenState observable secondContext

def UnrestrictedValueAdditivityAt
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (hiddenState : HiddenState) : Prop :=
  ∀ left right,
    framework.availableIn left (framework.referenceContext left) →
      framework.availableIn right (framework.referenceContext right) →
        framework.availableIn
            (framework.sumObservable left right)
            (framework.referenceContext
              (framework.sumObservable left right)) →
          framework.hiddenValue hiddenState
              (framework.sumObservable left right)
              (framework.referenceContext
                (framework.sumObservable left right)) =
            framework.hiddenValue hiddenState left
                (framework.referenceContext left) +
              framework.hiddenValue hiddenState right
                (framework.referenceContext right)

def CompatibleValueAdditivityAt
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (hiddenState : HiddenState) : Prop :=
  ∀ left right context,
    framework.compatibleIn left right context →
      framework.availableIn left context →
        framework.availableIn right context →
          framework.availableIn (framework.sumObservable left right) context →
            framework.hiddenValue hiddenState
                (framework.sumObservable left right) context =
              framework.hiddenValue hiddenState left context +
                framework.hiddenValue hiddenState right context

def ArrangementIndependentMeetRuleAt
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (hiddenState : HiddenState) : Prop :=
  ∀ left right leftContext rightContext meetContext,
    framework.availableIn left leftContext →
      framework.availableIn right rightContext →
        framework.availableIn
            (framework.meetObservable left right) meetContext →
          framework.hiddenValue hiddenState left leftContext = 1 →
            framework.hiddenValue hiddenState right rightContext = 1 →
              framework.hiddenValue hiddenState
                  (framework.meetObservable left right) meetContext = 1

def EveryObservableHasReferenceContext
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) : Prop :=
  ∀ observable,
    framework.completeProjectorContext
        (framework.referenceContext observable) ∧
      framework.availableIn observable
        (framework.referenceContext observable)

def toContextualityScenario
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) :
    ContextualityScenario Observable Context Real HiddenState where
  availableIn := framework.availableIn
  assignedValue := framework.hiddenValue
  contextConstraint := framework.projectorConstraint

def binaryProjectorValue
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (hiddenState : HiddenState) (observable : Observable)
    (context : Context) : Bool :=
  if framework.hiddenValue hiddenState observable context = 1 then
    true
  else
    false

def toProjectorValuationScenario
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) :
    ProjectorValuationScenario Observable Context HiddenState where
  availableIn := framework.availableIn
  completeCompatible := framework.completeProjectorContext
  assignedValue := framework.binaryProjectorValue
  referenceContext := framework.referenceContext

def projectorValuationModel
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) :
    ProjectorValuationCalculationModel Observable Context HiddenState :=
  projectorValuationCalculationModelAt
    framework.toProjectorValuationScenario

theorem projector_valuation_model_retains_paper_semantics
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) :
    SelectedProjectorValuationSemanticsAt
      framework.toProjectorValuationScenario
        framework.projectorValuationModel :=
  rfl

def SharedProjectorReferenceContextsAvailable
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) :
    Prop :=
  framework.toProjectorValuationScenario
    |>.EveryProjectorHasReferenceContext

def SatisfiesProjectorConstraints
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (hiddenState : HiddenState) : Prop :=
  framework.toContextualityScenario.SatisfiesEveryContext hiddenState

def ProjectorConstraintsAreExtensional
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) : Prop :=
  framework.toContextualityScenario
    |>.ConstraintsDependOnlyOnAvailableObservables

/--
Bell's real-valued projector constraint implies the shared exactly-one binary
rule on every complete compatible projector context.
-/
def PaperConstraintImpliesCompleteProjectorColoring
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) :
    Prop :=
  ∀ hiddenState context,
    framework.completeProjectorContext context →
      framework.projectorConstraint context
        (fun observable =>
          framework.hiddenValue hiddenState observable context) →
        (framework.toProjectorValuationScenario
          |>.ExactlyOneSelectedIn context
            (fun observable =>
              framework.binaryProjectorValue
                hiddenState observable context))

/--
A global binary coloring would conversely provide a real-valued assignment
of the kind excluded by Bell's Gleason calculation.
-/
def GlobalProjectorColoringImpliesPaperConstraints
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) :
    Prop :=
  ∀ assignment,
    framework.toProjectorValuationScenario.GlobalColoring assignment →
      ∀ context,
        framework.projectorConstraint context
          (fun observable => if assignment observable then 1 else 0)

def GleasonDimensionCondition
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) : Prop :=
  3 ≤ framework.quantumStateSpaceDimension

def GleasonObstructionCalculation
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) : Prop :=
  framework.GleasonDimensionCondition ∧
    framework.toContextualityScenario.NoGlobalAssignmentSatisfiesConstraints

/--
The section-II readout is tied to Bell's selected spin state, hidden state,
observable, and apparatus context.  The readout's literal lambda integral is
therefore not a free real identity disconnected from the hidden-variable
model.
-/
def SpinHalfFormulaReadoutRepresentsSelectedPhysicsAt
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) : Prop :=
  let readout := framework.spinHalfFormulaReadout
  framework.availableIn
      framework.selectedSpinObservable framework.selectedSpinContext ∧
    readout.observableMatrixValueAt =
      framework.spinObservableMatrixValueAt framework.selectedSpinObservable ∧
      readout.spectralValueAt =
        framework.spectralValue framework.selectedSpinObservable ∧
        -(1 / 2 : Real) ≤
          framework.hiddenParameterValue framework.selectedSpinHiddenState ∧
          framework.hiddenParameterValue framework.selectedSpinHiddenState ≤
            (1 / 2 : Real) ∧
            framework.hiddenValue framework.selectedSpinHiddenState
                framework.selectedSpinObservable framework.selectedSpinContext =
              readout.hiddenOutcomeValueAt
                (framework.hiddenParameterValue
                  framework.selectedSpinHiddenState) ∧
              framework.hiddenAverage framework.selectedSpinState
                  (fun hiddenState =>
                    framework.hiddenValue hiddenState
                      framework.selectedSpinObservable
                        framework.selectedSpinContext) =
                readout.uniformAverageValue ∧
                framework.quantumExpectation framework.selectedSpinState
                    framework.selectedSpinObservable =
                  readout.uniformAverageValue

def SelectedSpinHalfEquationsOneThroughThreeFormulaAt
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) : Prop :=
  framework.SpinHalfFormulaReadoutRepresentsSelectedPhysicsAt ∧
    (framework.spinHalfFormulaReadout
      |>.EquationsOneThroughThreeAndUniformAverageFormulaAt)

/--
Bell's paper-local interpretation distinguishes the binary coloring
calculation from the dimension-greater-than-two quantum theory using it and
from the projector-measurement situation represented by his real-valued
constraint.

Primary-source anchors: sections III-IV for the Gleason obstruction,
complete projector families, and the dependence of values on the complete
experimental arrangement.
-/
def toProjectorValuationInterpretation
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) :
    ProjectorValuationInterpretation
      BellProjectorTheory BellProjectorWorld
      Observable Context HiddenState where
  theoryUsesProjectorScenario := fun theory scenario =>
    theory = .dimensionGreaterThanTwoQuantumTheory ∧
      scenario = framework.toProjectorValuationScenario ∧
        framework.GleasonDimensionCondition
  projectorScenarioRepresentsWorld := fun scenario world =>
    scenario = framework.toProjectorValuationScenario ∧
      world = .selectedProjectorMeasurementSituation ∧
        framework.PaperConstraintImpliesCompleteProjectorColoring ∧
          framework.GlobalProjectorColoringImpliesPaperConstraints
  theoryEveryProjectorHasReferenceContext := fun _ scenario =>
    scenario.EveryProjectorHasReferenceContext
  theoryNoGlobalExactlyOneColoring := fun _ scenario =>
    scenario.ProjectorColoringObstruction
  theoryNoContextIndependentModel := fun _ scenario =>
    ¬scenario.HasContextIndependentModel
  theoryGenericContextualObstruction := fun _ scenario =>
    scenario.toContextualityScenario
      |>.NoGlobalAssignmentSatisfiesConstraints
  theoryEveryLocallyConsistentModelHasContextualValue := fun _ scenario =>
    scenario.EveryLocallyConsistentModelHasContextualValue
  theoryNonvacuousObstruction := fun _ scenario =>
    (projectorValuationCalculationModelAt scenario)
      |>.NonvacuousProjectorValuationObstructionAt
  physicalEveryProjectorHasReferenceContext := fun _ scenario =>
    scenario.EveryProjectorHasReferenceContext
  physicalNoGlobalExactlyOneColoring := fun _ scenario =>
    scenario.ProjectorColoringObstruction
  physicalNoContextIndependentModel := fun _ scenario =>
    ¬scenario.HasContextIndependentModel
  physicalGenericContextualObstruction := fun _ scenario =>
    scenario.toContextualityScenario
      |>.NoGlobalAssignmentSatisfiesConstraints
  physicalEveryLocallyConsistentModelHasContextualValue := fun _ scenario =>
    scenario.EveryLocallyConsistentModelHasContextualValue
  physicalNonvacuousObstruction := fun _ scenario =>
    (projectorValuationCalculationModelAt scenario)
      |>.NonvacuousProjectorValuationObstructionAt

def SpinHalfConstructionCalculation
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) : Prop :=
  framework.QuantumExpectationsRecoveredAt framework.selectedSpinState ∧
    framework.DispersionFree framework.selectedSpinHiddenState ∧
      ¬framework.UnrestrictedValueAdditivityAt
        framework.selectedSpinHiddenState ∧
        framework.SelectedSpinHalfEquationsOneThroughThreeFormulaAt ∧
          (framework.incompatibleSpinAdditionReadout
            |>.RetainsPrintedSternGerlachArrangements)

def VonNeumannNoGoCalculation
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) : Prop :=
  ∀ hiddenState,
    framework.DispersionFree hiddenState →
      framework.UnrestrictedValueAdditivityAt hiddenState →
        False

def JauchPironNoGoCalculation
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) : Prop :=
  (framework.noncommutingProjectorMeetReadout
    |>.RetainsPrintedNoncollinearProjectors) ∧
    ∀ hiddenState,
      framework.DispersionFree hiddenState →
        framework.CompatibleValueAdditivityAt hiddenState →
          framework.ArrangementIndependentMeetRuleAt hiddenState →
            False

/-- The selected interval readout refers to the same hidden state and projector. -/
def ContextualProjectorPartitionRepresentsSelectedPhysicsAt
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (hiddenState : HiddenState) : Prop :=
  framework.contextualProjectorPartitionReadout.hiddenParameterValue =
      framework.hiddenParameterValue hiddenState ∧
    framework.availableIn
        framework.selectedProjector framework.selectedProjectorFirstContext ∧
      framework.availableIn
          framework.selectedProjector
            framework.selectedProjectorSecondContext ∧
        framework.hiddenValue hiddenState framework.selectedProjector
            framework.selectedProjectorFirstContext =
          framework.contextualProjectorPartitionReadout.firstAssignedValue ∧
          framework.hiddenValue hiddenState framework.selectedProjector
              framework.selectedProjectorSecondContext =
            framework.contextualProjectorPartitionReadout.secondAssignedValue

def ContextualProjectorDecompositionAt
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (state : State) : Prop :=
  framework.QuantumExpectationsRecoveredAt state ∧
    ∃ hiddenState,
      framework.DispersionFree hiddenState ∧
        framework.SatisfiesProjectorConstraints hiddenState ∧
          framework.toContextualityScenario.ContextualAt
            hiddenState framework.selectedProjector ∧
            framework.ContextualProjectorPartitionRepresentsSelectedPhysicsAt
              hiddenState ∧
              (framework.contextualProjectorPartitionReadout
                |>.RetainsPrintedCumulativeIntervals) ∧
                ¬(framework.contextualProjectorPartitionReadout
                  |>.ContextIndependentSelectedValue)

def BohmCompletionAt
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (state : State) : Prop :=
  framework.configurationDistributedByState state ∧
    framework.guidanceLawDeterministicAt state ∧
      framework.reproducesPositionStatisticsAt state

def BohmNonfactorableSetup
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) : Prop :=
  ¬framework.waveFunctionFactorizes framework.selectedBohmState ∧
    framework.analyzingArrangement framework.selectedLeftArrangement ∧
      framework.analyzingArrangement framework.selectedRightArrangement

def BohmEquationReadoutRepresentsSelectedPhysicsAt
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) : Prop :=
  let readout := framework.bohmEquationReadout
  readout.waveComponentValueAt =
      framework.bohmWaveComponentValueAt framework.selectedBohmState ∧
    readout.densityValueAt =
      framework.bohmDensityValueAt framework.selectedBohmState ∧
      readout.interactionPotentialValueAt =
        framework.bohmInteractionPotentialValueAt framework.selectedBohmState ∧
        readout.firstAnalyzingFieldComponentValueAt =
          framework.bohmFirstAnalyzingFieldComponentValueAt
            framework.selectedLeftArrangement ∧
          readout.secondAnalyzingFieldComponentValueAt =
            framework.bohmSecondAnalyzingFieldComponentValueAt
              framework.selectedRightArrangement ∧
            readout.firstMagneticMomentValue =
              framework.bohmFirstMagneticMomentValueAt
                framework.selectedBohmState ∧
              readout.secondMagneticMomentValue =
                framework.bohmSecondMagneticMomentValueAt
                  framework.selectedBohmState ∧
                framework.bohmDifferentialReadoutRepresentsAt
                  readout framework.selectedBohmState

def SelectedBohmEquationsEightAndNineFormulaAt
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) : Prop :=
  framework.BohmEquationReadoutRepresentsSelectedPhysicsAt ∧
    (framework.bohmEquationReadout |>.EquationsEightAndNineFormulaAt)

def BohmTrajectoryCalculation
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) : Prop :=
  framework.SelectedBohmEquationsEightAndNineFormulaAt ∧
    framework.distantArrangementAffectsLocalTrajectory
      framework.selectedBohmState
      framework.selectedLeftArrangement
      framework.selectedRightArrangement

theorem bohm_trajectory_calculation_retains_equations_eight_and_nine
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (calculation : framework.BohmTrajectoryCalculation) :
    framework.SelectedBohmEquationsEightAndNineFormulaAt :=
  calculation.1

def UniversalHiddenVariableNonlocality
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) : Prop :=
  ∀ state,
    framework.HasDispersionFreeDecompositionAt state →
      ∃ leftArrangement rightArrangement,
        framework.distantArrangementAffectsLocalTrajectory
          state leftArrangement rightArrangement

theorem spin_half_construction_supplies_dispersion_free_decomposition
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (calculation : framework.SpinHalfConstructionCalculation) :
    framework.HasDispersionFreeDecompositionAt
      framework.selectedSpinState := by
  exact ⟨calculation.1, framework.selectedSpinHiddenState, calculation.2.1⟩

/--
The section-II construction retains Bell's displayed equations and uniform
average, rather than allowing the construction label alone to stand for them.
-/
theorem spin_half_construction_retains_equations_one_through_three
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (calculation : framework.SpinHalfConstructionCalculation) :
    framework.SelectedSpinHalfEquationsOneThroughThreeFormulaAt :=
  calculation.2.2.2.1

theorem spin_half_construction_retains_incompatible_stern_gerlach_spectrum
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (calculation : framework.SpinHalfConstructionCalculation) :
    (framework.incompatibleSpinAdditionReadout
      |>.RetainsPrintedSternGerlachArrangements) ∧
      framework.incompatibleSpinAdditionReadout.summedOutcomeValue ≠
        framework.incompatibleSpinAdditionReadout.firstOutcomeValue +
          framework.incompatibleSpinAdditionReadout.secondOutcomeValue := by
  have source := calculation.2.2.2.2
  exact
    ⟨source,
      framework.incompatibleSpinAdditionReadout
        |>.incompatible_sum_eigenvalue_is_not_the_sum_of_individual_values
          source⟩

theorem spin_half_construction_rejects_unqualified_impossibility
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (calculation : framework.SpinHalfConstructionCalculation) :
    framework.HasDispersionFreeDecompositionAt
        framework.selectedSpinState ∧
      ¬framework.UnrestrictedValueAdditivityAt
        framework.selectedSpinHiddenState :=
  ⟨framework.spin_half_construction_supplies_dispersion_free_decomposition
      calculation,
    calculation.2.2.1⟩

theorem von_neumann_conclusion_is_conditional_on_unrestricted_additivity
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (noGo : framework.VonNeumannNoGoCalculation)
    (dispersionFree :
      framework.DispersionFree framework.selectedSpinHiddenState) :
    ¬framework.UnrestrictedValueAdditivityAt
      framework.selectedSpinHiddenState := by
  intro additive
  exact noGo framework.selectedSpinHiddenState dispersionFree additive

theorem spin_half_model_escapes_von_neumann_by_failing_extra_premise
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (construction : framework.SpinHalfConstructionCalculation)
    (noGo : framework.VonNeumannNoGoCalculation) :
    framework.HasDispersionFreeDecompositionAt
        framework.selectedSpinState ∧
      ¬framework.UnrestrictedValueAdditivityAt
        framework.selectedSpinHiddenState := by
  constructor
  · exact
      framework.spin_half_construction_supplies_dispersion_free_decomposition
        construction
  · exact
      framework
        |>.von_neumann_conclusion_is_conditional_on_unrestricted_additivity
          noGo construction.2.1

theorem spin_half_decomposition_and_conditional_conclusion_establish_escape
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (construction : framework.SpinHalfConstructionCalculation)
    (conditional :
      ¬framework.UnrestrictedValueAdditivityAt
        framework.selectedSpinHiddenState) :
    framework.HasDispersionFreeDecompositionAt
        framework.selectedSpinState ∧
      ¬framework.UnrestrictedValueAdditivityAt
        framework.selectedSpinHiddenState :=
  ⟨framework.spin_half_construction_supplies_dispersion_free_decomposition
      construction,
    conditional⟩

theorem jauch_piron_conclusion_requires_arrangement_independent_meet_rule
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (noGo : framework.JauchPironNoGoCalculation)
    (dispersionFree :
      framework.DispersionFree framework.selectedSpinHiddenState)
    (compatibleAdditivity :
      framework.CompatibleValueAdditivityAt
        framework.selectedSpinHiddenState) :
    ¬framework.ArrangementIndependentMeetRuleAt
      framework.selectedSpinHiddenState := by
  intro meetRule
  exact
    noGo.2 framework.selectedSpinHiddenState dispersionFree
      compatibleAdditivity meetRule

theorem jauch_piron_route_retains_noncommuting_zero_meet_projectors
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (calculation : framework.JauchPironNoGoCalculation) :
    (framework.noncommutingProjectorMeetReadout
      |>.RetainsPrintedNoncollinearProjectors) ∧
      ¬(framework.noncommutingProjectorMeetReadout
        |>.ProjectorsCommute) ∧
        framework.noncommutingProjectorMeetReadout.firstAssignedValue = 1 ∧
          framework.noncommutingProjectorMeetReadout.secondAssignedValue = 1 ∧
            framework.noncommutingProjectorMeetReadout.meetAssignedValue = 0 := by
  have projectors := calculation.1
  exact
    ⟨projectors,
      framework.noncommutingProjectorMeetReadout
        |>.printed_noncollinear_projectors_do_not_commute projectors,
      projectors.2.2.2.2.2.2.2.2.2.1,
      projectors.2.2.2.2.2.2.2.2.2.2.1,
      projectors.2.2.2.2.2.2.2.2.2.2.2⟩

theorem context_independent_projector_state_realizes_generic_model
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (hiddenState : HiddenState)
    (referenceAvailable : framework.EveryObservableHasReferenceContext)
    (satisfies : framework.SatisfiesProjectorConstraints hiddenState)
    (independent : framework.ContextIndependentAt hiddenState) :
    framework.toContextualityScenario.HasNoncontextualModel := by
  refine
    ⟨hiddenState,
      fun observable =>
        framework.hiddenValue hiddenState observable
          (framework.referenceContext observable),
      satisfies, ?_⟩
  intro observable context available
  exact
    independent observable context
      (framework.referenceContext observable)
      available (referenceAvailable observable).2

theorem paper_projector_state_realizes_shared_complete_contexts
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (hiddenState : HiddenState)
    (satisfies : framework.SatisfiesProjectorConstraints hiddenState)
    (bridge :
      framework.PaperConstraintImpliesCompleteProjectorColoring) :
    framework.toProjectorValuationScenario
      |>.SatisfiesEveryCompleteContext hiddenState := by
  intro context complete
  exact bridge hiddenState context complete (satisfies context)

theorem context_independence_realizes_shared_context_independence
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (hiddenState : HiddenState)
    (independent : framework.ContextIndependentAt hiddenState) :
    framework.toProjectorValuationScenario.ContextIndependentAt
      hiddenState := by
  intro observable firstContext secondContext firstAvailable secondAvailable
  simp only [toProjectorValuationScenario, binaryProjectorValue]
  rw [
    independent observable firstContext secondContext
      firstAvailable secondAvailable]

theorem gleason_obstruction_realizes_shared_projector_coloring_obstruction
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (calculation : framework.GleasonObstructionCalculation)
    (bridge :
      framework.GlobalProjectorColoringImpliesPaperConstraints) :
    framework.toProjectorValuationScenario
      |>.ProjectorColoringObstruction := by
  intro assignment globalColoring
  exact
    calculation.2
      (fun observable => if assignment observable then 1 else 0)
      (bridge assignment globalColoring)

/--
Bell's source derivation retains the complete reference arrangements, both
translations between his real-valued constraints and the shared binary
coloring, and the dimension-greater-than-two Gleason obstruction. It contains
no established shared no-go endpoint.
-/
def bellProjectorContextualityDerivationObtains
    (framework :
      HiddenVariableFramework State Observable Context HiddenState) :
    BellProjectorContextualityDerivation → Prop
  | .gleasonApparatusDependence =>
      framework.EveryObservableHasReferenceContext ∧
        framework.PaperConstraintImpliesCompleteProjectorColoring ∧
          framework.GlobalProjectorColoringImpliesPaperConstraints ∧
            framework.GleasonObstructionCalculation

theorem bell_reference_contexts_realize_shared_selected_projector_setup
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (referenceAvailable : framework.EveryObservableHasReferenceContext) :
    framework.toProjectorValuationScenario
      |>.SelectedProjectorValuationSetupAt
        framework.projectorValuationModel := by
  refine
    ⟨framework.projector_valuation_model_retains_paper_semantics, ?_, ?_⟩
  · change
      framework.toProjectorValuationScenario
        |>.HasAvailableProjectorInCompleteContext
    exact
      ⟨framework.selectedProjector,
        framework.referenceContext framework.selectedProjector,
        (referenceAvailable framework.selectedProjector).1,
        (referenceAvailable framework.selectedProjector).2⟩
  · change framework.SharedProjectorReferenceContextsAvailable
    exact referenceAvailable

theorem bell_projector_inputs_make_shared_route_applicable
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (referenceAvailable : framework.EveryObservableHasReferenceContext)
    (sharedToPaper :
      framework.GlobalProjectorColoringImpliesPaperConstraints)
    (calculation : framework.GleasonObstructionCalculation) :
    framework.toProjectorValuationScenario
      |>.ProjectorValuationObstructionRouteApplicableAt
        framework.projectorValuationModel := by
  have setup :=
    framework
      |>.bell_reference_contexts_realize_shared_selected_projector_setup
        referenceAvailable
  have obstruction :=
    framework
      |>.gleason_obstruction_realizes_shared_projector_coloring_obstruction
        calculation sharedToPaper
  exact
    framework.toProjectorValuationScenario
      |>.reference_contexts_and_coloring_obstruction_make_route_applicable
        framework.projectorValuationModel
          framework.projector_valuation_model_retains_paper_semantics
            setup.2.1 setup.2.2 obstruction

/--
Bell's complete-projector route ordinarily explains apparatus-dependent
projector values without asserting indeterminism, consuming the completed
shared obstruction, or retaining paper provenance.
-/
theorem bell_source_inputs_realize_structural_projector_contextuality
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (referenceAvailable : framework.EveryObservableHasReferenceContext)
    (sharedToPaper :
      framework.GlobalProjectorColoringImpliesPaperConstraints)
    (calculation : framework.GleasonObstructionCalculation) :
    framework.toProjectorValuationScenario
      |>.DirectStructuralProjectorContextualityExplanationAt
        framework.projectorValuationModel := by
  exact
    framework.toProjectorValuationScenario
      |>.applicable_route_realizes_structural_projector_contextuality
        framework.projectorValuationModel
        (framework.bell_projector_inputs_make_shared_route_applicable
          referenceAvailable sharedToPaper calculation)

/--
Bell's section V source route retains the Gleason calculation, both
real/binary coloring bridges, and complete apparatus reference arrangements
while source-sensitively explaining the same selected phenomenon.
-/
theorem bell_source_inputs_realize_source_structural_projector_contextuality
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (referenceAvailable : framework.EveryObservableHasReferenceContext)
    (paperToShared :
      framework.PaperConstraintImpliesCompleteProjectorColoring)
    (sharedToPaper :
      framework.GlobalProjectorColoringImpliesPaperConstraints)
    (calculation : framework.GleasonObstructionCalculation) :
    framework.toProjectorValuationScenario
      |>.DirectSourceStructuralProjectorContextualityExplanationAt
        framework.projectorValuationModel
        .gleasonApparatusDependence
        framework.bellProjectorContextualityDerivationObtains := by
  exact
    framework.toProjectorValuationScenario
      |>.source_derivation_and_applicable_route_realize_source_structural_projector_contextuality
        framework.projectorValuationModel
        BellProjectorContextualityDerivation.gleasonApparatusDependence
        framework.bellProjectorContextualityDerivationObtains
        ⟨referenceAvailable, paperToShared, sharedToPaper, calculation⟩
        (framework.bell_projector_inputs_make_shared_route_applicable
          referenceAvailable sharedToPaper calculation)

theorem bell_projector_route_realizes_shared_technical_obstruction
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (referenceAvailable : framework.EveryObservableHasReferenceContext)
    (sharedToPaper :
      framework.GlobalProjectorColoringImpliesPaperConstraints)
    (calculation : framework.GleasonObstructionCalculation) :
    framework.toProjectorValuationScenario
      |>.EstablishedProjectorValuationObstructionAt
        framework.projectorValuationModel :=
  framework.toProjectorValuationScenario
    |>.applicable_route_establishes_projector_valuation_obstruction
      framework.projectorValuationModel
        (framework.bell_projector_inputs_make_shared_route_applicable
          referenceAvailable sharedToPaper calculation)

theorem bell_projector_route_exhibits_nonvacuous_shared_projector_obstruction
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (referenceAvailable : framework.EveryObservableHasReferenceContext)
    (sharedToPaper :
      framework.GlobalProjectorColoringImpliesPaperConstraints)
    (calculation : framework.GleasonObstructionCalculation) :
    framework.projectorValuationModel
      |>.NonvacuousProjectorValuationObstructionAt :=
  framework.toProjectorValuationScenario
    |>.established_obstruction_exhibits_nonvacuous_projector_valuation_obstruction
      framework.projectorValuationModel
        (framework.bell_projector_route_realizes_shared_technical_obstruction
          referenceAvailable sharedToPaper calculation)

theorem bell_projector_route_realizes_every_shared_projector_claim
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (referenceAvailable : framework.EveryObservableHasReferenceContext)
    (sharedToPaper :
      framework.GlobalProjectorColoringImpliesPaperConstraints)
    (calculation : framework.GleasonObstructionCalculation) :
    ∀ claim,
      framework.toProjectorValuationScenario
        |>.ProjectorValuationClaimHoldsAt
          framework.projectorValuationModel claim :=
  framework.toProjectorValuationScenario
    |>.established_obstruction_realizes_every_shared_claim
      framework.projectorValuationModel
        (framework.bell_projector_route_realizes_shared_technical_obstruction
          referenceAvailable sharedToPaper calculation)

theorem bell_projector_model_inputs_establish_theory_model_grounding
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (referenceAvailable : framework.EveryObservableHasReferenceContext)
    (dimension : framework.GleasonDimensionCondition)
    (paperToShared :
      framework.PaperConstraintImpliesCompleteProjectorColoring)
    (sharedToPaper :
      framework.GlobalProjectorColoringImpliesPaperConstraints) :
    framework.toProjectorValuationScenario
      |>.TheoryModelGroundingAt
        framework.toProjectorValuationInterpretation
        .dimensionGreaterThanTwoQuantumTheory
        .selectedProjectorMeasurementSituation
        framework.projectorValuationModel := by
  have selectedSetup :=
    framework
      |>.bell_reference_contexts_realize_shared_selected_projector_setup
        referenceAvailable
  have theoryUse :
      framework.toProjectorValuationInterpretation
        |>.theoryUsesProjectorScenario
          .dimensionGreaterThanTwoQuantumTheory
          framework.toProjectorValuationScenario :=
    ⟨rfl, rfl, dimension⟩
  have represents :
      framework.toProjectorValuationInterpretation
        |>.projectorScenarioRepresentsWorld
          framework.toProjectorValuationScenario
          .selectedProjectorMeasurementSituation :=
    ⟨rfl, rfl, paperToShared, sharedToPaper⟩
  apply
    framework.toProjectorValuationScenario
      |>.theory_model_inputs_establish_grounding
        framework.projectorValuationModel
          framework.toProjectorValuationInterpretation
            .dimensionGreaterThanTwoQuantumTheory
              .selectedProjectorMeasurementSituation
  · exact
      ⟨framework.projector_valuation_model_retains_paper_semantics,
        selectedSetup.2.1, selectedSetup.2.2⟩
  · exact theoryUse
  · exact represents
  · intro claim modelConclusion
    cases claim <;> exact modelConclusion.2
  · intro claim modelConclusion
    cases claim <;> exact modelConclusion.2

theorem bell_projector_route_establishes_theory_model_grounded_obstruction
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (referenceAvailable : framework.EveryObservableHasReferenceContext)
    (paperToShared :
      framework.PaperConstraintImpliesCompleteProjectorColoring)
    (sharedToPaper :
      framework.GlobalProjectorColoringImpliesPaperConstraints)
    (calculation : framework.GleasonObstructionCalculation) :
    framework.toProjectorValuationScenario
      |>.TheoryModelGroundedProjectorValuationObstructionAt
        framework.toProjectorValuationInterpretation
        .dimensionGreaterThanTwoQuantumTheory
        .selectedProjectorMeasurementSituation
        framework.projectorValuationModel := by
  have established :=
    framework.bell_projector_route_realizes_shared_technical_obstruction
      referenceAvailable sharedToPaper calculation
  exact
    framework.toProjectorValuationScenario
      |>.established_obstruction_and_grounding_establish_theory_model_grounded_obstruction
        framework.projectorValuationModel
          framework.toProjectorValuationInterpretation
            established
              (framework
                |>.bell_projector_model_inputs_establish_theory_model_grounding
                  referenceAvailable calculation.1 paperToShared sharedToPaper)

theorem grounded_bell_projector_route_transfers_every_shared_projector_claim
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (grounded :
      framework.toProjectorValuationScenario
        |>.TheoryModelGroundedProjectorValuationObstructionAt
          framework.toProjectorValuationInterpretation
          .dimensionGreaterThanTwoQuantumTheory
          .selectedProjectorMeasurementSituation
          framework.projectorValuationModel) :
    ∀ claim,
      (framework.toProjectorValuationScenario
        |>.toTheoryModelContext framework.toProjectorValuationInterpretation
        |>.theoryEntails
          (projectorValuationTheoryAt
            BellProjectorTheory.dimensionGreaterThanTwoQuantumTheory
            framework.toProjectorValuationScenario)
          claim ()) ∧
        (framework.toProjectorValuationScenario
        |>.toTheoryModelContext framework.toProjectorValuationInterpretation
        |>.trueIn
          (projectorValuationWorldAt
            BellProjectorWorld.selectedProjectorMeasurementSituation
            framework.toProjectorValuationScenario)
          claim ()) :=
  framework.toProjectorValuationScenario
    |>.grounded_obstruction_transfers_all_claims_to_theory_and_world
      framework.projectorValuationModel grounded

theorem bell_contextual_hidden_state_cannot_become_shared_noncontextual
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (hiddenState : HiddenState)
    (referenceAvailable : framework.EveryObservableHasReferenceContext)
    (satisfies : framework.SatisfiesProjectorConstraints hiddenState)
    (paperToShared :
      framework.PaperConstraintImpliesCompleteProjectorColoring)
    (sharedToPaper :
      framework.GlobalProjectorColoringImpliesPaperConstraints)
    (calculation : framework.GleasonObstructionCalculation) :
    ¬framework.ContextIndependentAt hiddenState := by
  intro independent
  have sharedSatisfies :=
    framework.paper_projector_state_realizes_shared_complete_contexts
      hiddenState satisfies paperToShared
  have sharedIndependent :=
    framework
      |>.context_independence_realizes_shared_context_independence
        hiddenState independent
  have established :=
    framework
      |>.bell_projector_route_realizes_shared_technical_obstruction
        referenceAvailable sharedToPaper calculation
  exact
    (framework.toProjectorValuationScenario
      |>.established_route_excludes_context_independent_model
        framework.projectorValuationModel established)
      ⟨hiddenState, sharedSatisfies, sharedIndependent⟩

/--
Section V, manuscript pp. 13-14: if one hidden state satisfies every
compatible projector constraint, the Gleason obstruction forces at least one
observable to receive different values in two available apparatus contexts.
This conclusion identifies context dependence; it does not infer
indeterminism.
-/
theorem gleason_obstruction_forces_some_apparatus_dependent_value
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (hiddenState : HiddenState)
    (referenceAvailable : framework.EveryObservableHasReferenceContext)
    (satisfies : framework.SatisfiesProjectorConstraints hiddenState)
    (paperToShared :
      framework.PaperConstraintImpliesCompleteProjectorColoring)
    (sharedToPaper :
      framework.GlobalProjectorColoringImpliesPaperConstraints)
    (calculation : framework.GleasonObstructionCalculation) :
    framework.toContextualityScenario.HasContextualValue hiddenState :=
  (contextual_value_iff_not_context_independent
    framework.toContextualityScenario hiddenState).2
      (framework.bell_contextual_hidden_state_cannot_become_shared_noncontextual
        hiddenState referenceAvailable satisfies paperToShared sharedToPaper
        calculation)

theorem gleason_obstruction_excludes_context_independent_projector_state
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (referenceAvailable : framework.EveryObservableHasReferenceContext)
    (extensional : framework.ProjectorConstraintsAreExtensional)
    (calculation : framework.GleasonObstructionCalculation) :
    ¬∃ hiddenState,
      framework.SatisfiesProjectorConstraints hiddenState ∧
        framework.ContextIndependentAt hiddenState := by
  intro candidate
  obtain ⟨hiddenState, satisfies, independent⟩ := candidate
  have noncontextual :=
    framework.context_independent_projector_state_realizes_generic_model
      hiddenState referenceAvailable satisfies independent
  exact
    contextual_obstruction_excludes_noncontextual_model
      framework.toContextualityScenario extensional calculation.2
      noncontextual

theorem contextual_assignment_escapes_only_the_noncontextual_conclusion
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (state : State)
    (contextual : framework.ContextualProjectorDecompositionAt state)
    (extensional : framework.ProjectorConstraintsAreExtensional)
    (calculation : framework.GleasonObstructionCalculation) :
    framework.HasDispersionFreeDecompositionAt state ∧
      ¬framework.toContextualityScenario.HasNoncontextualModel := by
  obtain ⟨recovered, hiddenState, dispersionFree, satisfies, _varies,
    _representation, _partition, _contextDependent⟩ := contextual
  constructor
  · exact ⟨recovered, hiddenState, dispersionFree⟩
  · exact
      contextual_obstruction_excludes_noncontextual_model
        framework.toContextualityScenario extensional calculation.2

theorem contextual_escape_retains_printed_cumulative_born_intervals
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (state : State)
    (construction : framework.ContextualProjectorDecompositionAt state) :
    (framework.contextualProjectorPartitionReadout
      |>.RetainsPrintedCumulativeIntervals) ∧
      (framework.contextualProjectorPartitionReadout
        |>.SameSelectedBornProbability) ∧
        ¬(framework.contextualProjectorPartitionReadout
          |>.ContextIndependentSelectedValue) := by
  obtain ⟨_, _, _, _, _, _, partition, varies⟩ := construction
  exact
    ⟨partition,
      framework.contextualProjectorPartitionReadout
        |>.source_partition_preserves_context_independent_quantum_probability
          partition,
      varies⟩

theorem complete_apparatus_disposition_can_change_assigned_value
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (hiddenState : HiddenState)
    (contextual :
      framework.toContextualityScenario.ContextualAt
        hiddenState framework.selectedProjector) :
    ∃ firstContext secondContext,
      framework.availableIn framework.selectedProjector firstContext ∧
        framework.availableIn framework.selectedProjector secondContext ∧
          framework.hiddenValue hiddenState
              framework.selectedProjector firstContext ≠
            framework.hiddenValue hiddenState
              framework.selectedProjector secondContext :=
  contextual

theorem bohm_nonfactorability_and_trajectory_calculation_give_nonlocal_model
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (completion : framework.BohmCompletionAt framework.selectedBohmState)
    (setup : framework.BohmNonfactorableSetup)
    (calculation : framework.BohmTrajectoryCalculation) :
    framework.BohmCompletionAt framework.selectedBohmState ∧
      ¬framework.waveFunctionFactorizes framework.selectedBohmState ∧
        framework.distantArrangementAffectsLocalTrajectory
          framework.selectedBohmState
          framework.selectedLeftArrangement
          framework.selectedRightArrangement :=
  ⟨completion, setup.1, calculation.2⟩

theorem bohm_example_retains_bells_universal_qualification
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (completion : framework.BohmCompletionAt framework.selectedBohmState)
    (setup : framework.BohmNonfactorableSetup)
    (calculation : framework.BohmTrajectoryCalculation)
    (noUniversalProof : ¬framework.UniversalHiddenVariableNonlocality) :
    framework.distantArrangementAffectsLocalTrajectory
        framework.selectedBohmState
        framework.selectedLeftArrangement
        framework.selectedRightArrangement ∧
      ¬framework.UniversalHiddenVariableNonlocality := by
  exact
    ⟨(framework
      |>.bohm_nonfactorability_and_trajectory_calculation_give_nonlocal_model
        completion setup calculation).2.2,
      noUniversalProof⟩

theorem
    bohm_nonlocal_model_and_universal_qualification_establish_locality_conclusion
    (framework :
      HiddenVariableFramework State Observable Context HiddenState)
    (nonlocal :
      framework.BohmCompletionAt framework.selectedBohmState ∧
        ¬framework.waveFunctionFactorizes framework.selectedBohmState ∧
          framework.distantArrangementAffectsLocalTrajectory
            framework.selectedBohmState
            framework.selectedLeftArrangement
            framework.selectedRightArrangement)
    (noUniversalProof : ¬framework.UniversalHiddenVariableNonlocality) :
    framework.distantArrangementAffectsLocalTrajectory
        framework.selectedBohmState
        framework.selectedLeftArrangement
        framework.selectedRightArrangement ∧
      ¬framework.UniversalHiddenVariableNonlocality :=
  ⟨nonlocal.2.2, noUniversalProof⟩

end HiddenVariableFramework

namespace Countermodels

/-- The actual `sigma_x`, `sigma_y`, and `sigma_x + sigma_y` experiments. -/
noncomputable def physicalIncompatibleSternGerlachReadout :
    IncompatibleSpinAdditionReadout where
  firstOrientationValueAt := fun axis => if axis = 0 then 1 else 0
  secondOrientationValueAt := fun axis => if axis = 0 then 0 else 1
  summedOrientationValueAt := fun _ => 1
  firstOutcomeValue := 1
  secondOutcomeValue := 1
  summedOutcomeValue := Real.sqrt 2

theorem original_stern_gerlach_arrangements_realize_nonadditive_spectra :
    physicalIncompatibleSternGerlachReadout
      |>.RetainsPrintedSternGerlachArrangements := by
  norm_num [IncompatibleSpinAdditionReadout.RetainsPrintedSternGerlachArrangements,
    physicalIncompatibleSternGerlachReadout, Real.sq_sqrt]

theorem individual_spin_outcomes_do_not_add_for_a_distinct_sum_apparatus :
    (physicalIncompatibleSternGerlachReadout
      |>.RetainsPrintedSternGerlachArrangements) ∧
      physicalIncompatibleSternGerlachReadout.summedOutcomeValue ≠
        physicalIncompatibleSternGerlachReadout.firstOutcomeValue +
          physicalIncompatibleSternGerlachReadout.secondOutcomeValue :=
  ⟨original_stern_gerlach_arrangements_realize_nonadditive_spectra,
    physicalIncompatibleSternGerlachReadout
      |>.incompatible_sum_eigenvalue_is_not_the_sum_of_individual_values
        original_stern_gerlach_arrangements_realize_nonadditive_spectra⟩

/-- Rank-one projections onto `(1,0)` and `(3/5,4/5)` have zero meet. -/
def physicalNoncommutingProjectorMeetReadout :
    NoncommutingProjectorMeetReadout where
  firstProjectorEntryValueAt := fun first second =>
    if first = 0 ∧ second = 0 then 1 else 0
  secondProjectorEntryValueAt := fun first second =>
    if first = 0 then
      if second = 0 then 9 / 25 else 12 / 25
    else
      if second = 0 then 12 / 25 else 16 / 25
  meetProjectorEntryValueAt := fun _ _ => 0
  firstAssignedValue := 1
  secondAssignedValue := 1
  meetAssignedValue := 0

theorem original_noncollinear_projectors_have_zero_meet :
    physicalNoncommutingProjectorMeetReadout
      |>.RetainsPrintedNoncollinearProjectors := by
  norm_num [NoncommutingProjectorMeetReadout.RetainsPrintedNoncollinearProjectors,
    physicalNoncommutingProjectorMeetReadout]

def IndividuallyCertainProjectors
    (readout : NoncommutingProjectorMeetReadout) : Prop :=
  readout.firstAssignedValue = 1 ∧ readout.secondAssignedValue = 1

def CertainProjectorMeet
    (readout : NoncommutingProjectorMeetReadout) : Prop :=
  readout.meetAssignedValue = 1

theorem individually_certain_noncommuting_projectors_do_not_have_certain_meet :
    (physicalNoncommutingProjectorMeetReadout
      |>.RetainsPrintedNoncollinearProjectors) ∧
      IndividuallyCertainProjectors physicalNoncommutingProjectorMeetReadout ∧
        ¬physicalNoncommutingProjectorMeetReadout.ProjectorsCommute ∧
          ¬CertainProjectorMeet physicalNoncommutingProjectorMeetReadout := by
  refine ⟨original_noncollinear_projectors_have_zero_meet, ?_, ?_, ?_⟩
  · norm_num [IndividuallyCertainProjectors,
      physicalNoncommutingProjectorMeetReadout]
  · exact
      physicalNoncommutingProjectorMeetReadout
        |>.printed_noncollinear_projectors_do_not_commute
          original_noncollinear_projectors_have_zero_meet
  · norm_num [CertainProjectorMeet,
      physicalNoncommutingProjectorMeetReadout]

/-- The same projector occupies different cumulative intervals in two contexts. -/
noncomputable def physicalContextualProjectorPartition :
    ContextualProjectorPartitionReadout where
  hiddenParameterValue := 1 / 4
  firstPrecedingWeightValue := 0
  firstSelectedWeightValue := 1 / 2
  firstFollowingWeightValue := 1 / 2
  secondPrecedingWeightValue := 1 / 2
  secondSelectedWeightValue := 1 / 2
  secondFollowingWeightValue := 0
  selectedBornProbabilityValue := 1 / 2
  firstAssignedValue := 1
  secondAssignedValue := 0

theorem original_cumulative_projector_intervals_realize_contextual_values :
    (physicalContextualProjectorPartition
      |>.RetainsPrintedCumulativeIntervals) ∧
      physicalContextualProjectorPartition.SameSelectedBornProbability ∧
        ¬physicalContextualProjectorPartition.ContextIndependentSelectedValue := by
  constructor
  · norm_num [ContextualProjectorPartitionReadout.RetainsPrintedCumulativeIntervals,
      physicalContextualProjectorPartition]
  constructor
  · norm_num [ContextualProjectorPartitionReadout.SameSelectedBornProbability,
      physicalContextualProjectorPartition]
  · norm_num [ContextualProjectorPartitionReadout.ContextIndependentSelectedValue,
      physicalContextualProjectorPartition]

theorem equal_quantum_projector_probabilities_do_not_fix_hidden_values :
    physicalContextualProjectorPartition.SameSelectedBornProbability ∧
      ¬physicalContextualProjectorPartition.ContextIndependentSelectedValue :=
  original_cumulative_projector_intervals_realize_contextual_values.2

def wrongContextualProjectorIntervalAssignment :
    ContextualProjectorPartitionReadout :=
  { physicalContextualProjectorPartition with
    firstAssignedValue := 0 }

theorem normalized_born_weights_do_not_supply_cumulative_interval_assignment :
    wrongContextualProjectorIntervalAssignment.SameSelectedBornProbability ∧
      ¬(wrongContextualProjectorIntervalAssignment
        |>.RetainsPrintedCumulativeIntervals) := by
  constructor
  · norm_num [ContextualProjectorPartitionReadout.SameSelectedBornProbability,
      wrongContextualProjectorIntervalAssignment,
      physicalContextualProjectorPartition]
  · intro partition
    have firstInterval := partition.2.2.2.2.2.2.2.2.2.2.2.2.1
    norm_num [wrongContextualProjectorIntervalAssignment,
      physicalContextualProjectorPartition] at firstInterval

/-- Equal positive hidden-ensemble weights recover an expectation of zero. -/
structure DispersionFreeEnsembleReadout where
  firstWeightValue : Real
  secondWeightValue : Real
  firstDispersionFreeValue : Real
  secondDispersionFreeValue : Real
  quantumExpectationValue : Real

def DispersionFreeEnsembleReadout.RecoversQuantumExpectation
    (readout : DispersionFreeEnsembleReadout) : Prop :=
  0 < readout.firstWeightValue ∧
    0 < readout.secondWeightValue ∧
      readout.firstWeightValue + readout.secondWeightValue = 1 ∧
        readout.quantumExpectationValue =
          readout.firstWeightValue * readout.firstDispersionFreeValue +
            readout.secondWeightValue * readout.secondDispersionFreeValue

def DispersionFreeEnsembleReadout.EveryIndividualValueEqualsQuantumAverage
    (readout : DispersionFreeEnsembleReadout) : Prop :=
  readout.firstDispersionFreeValue = readout.quantumExpectationValue ∧
    readout.secondDispersionFreeValue = readout.quantumExpectationValue

noncomputable def oppositeDispersionFreeSpinOutcomes :
    DispersionFreeEnsembleReadout where
  firstWeightValue := 1 / 2
  secondWeightValue := 1 / 2
  firstDispersionFreeValue := -1
  secondDispersionFreeValue := 1
  quantumExpectationValue := 0

theorem recovered_quantum_average_does_not_equal_each_hidden_spin_value :
    oppositeDispersionFreeSpinOutcomes.RecoversQuantumExpectation ∧
      ¬(oppositeDispersionFreeSpinOutcomes
        |>.EveryIndividualValueEqualsQuantumAverage) := by
  norm_num [DispersionFreeEnsembleReadout.RecoversQuantumExpectation,
    DispersionFreeEnsembleReadout.EveryIndividualValueEqualsQuantumAverage,
    oppositeDispersionFreeSpinOutcomes]

def GleasonDimensionApplicable (dimension : Nat) : Prop :=
  3 ≤ dimension

theorem physical_spin_half_dimension_does_not_satisfy_gleason_hypothesis :
    (SpinHalfFormulaReadout.alignedPhysicalSpinHalfReadout
      |>.EquationsOneThroughThreeAndUniformAverageFormulaAt) ∧
      ¬GleasonDimensionApplicable 2 :=
  ⟨SpinHalfFormulaReadout.aligned_spin_half_readout_realizes_all_printed_formulas,
    by norm_num [GleasonDimensionApplicable]⟩

theorem three_dimensional_gleason_domain_does_not_include_spin_half_system :
    GleasonDimensionApplicable 3 ∧
      ¬GleasonDimensionApplicable 2 := by
  norm_num [GleasonDimensionApplicable]

def IsAllowedSpinEigenvalueSign (value : Real) : Prop :=
  value = -1 ∨ value = 1

theorem ordinary_ternary_sign_at_threshold_is_not_a_spin_eigenvalue :
    Real.sign (0 : Real) = 0 ∧
      ¬IsAllowedSpinEigenvalueSign (Real.sign (0 : Real)) := by
  norm_num [IsAllowedSpinEigenvalueSign]

def BinaryContextualProjectorValues
    (readout : ContextualProjectorPartitionReadout) : Prop :=
  (readout.firstAssignedValue = 0 ∨ readout.firstAssignedValue = 1) ∧
    (readout.secondAssignedValue = 0 ∨ readout.secondAssignedValue = 1)

theorem contextual_cumulative_intervals_still_have_determinate_binary_values :
    (physicalContextualProjectorPartition
      |>.RetainsPrintedCumulativeIntervals) ∧
      BinaryContextualProjectorValues physicalContextualProjectorPartition ∧
        ¬physicalContextualProjectorPartition.ContextIndependentSelectedValue := by
  refine ⟨original_cumulative_projector_intervals_realize_contextual_values.1,
    ?_, original_cumulative_projector_intervals_realize_contextual_values.2.2⟩
  norm_num [BinaryContextualProjectorValues, physicalContextualProjectorPartition]

inductive AdditiveObservable where
  | left
  | right
  | sum
deriving DecidableEq

inductive AdditiveContext where
  | separate
  | joint
deriving DecidableEq

def sumObservable : AdditiveObservable → AdditiveObservable → AdditiveObservable
  | .left, .right => .sum
  | observable, _ => observable

def assignmentValue :
    AdditiveObservable → AdditiveContext → Real
  | .left, _ => 0
  | .right, _ => 0
  | .sum, .separate => 0
  | .sum, .joint => 1

def compatibleIn :
    AdditiveObservable → AdditiveObservable → AdditiveContext → Prop
  | .left, .right, .separate => True
  | _, _, _ => False

def UnrestrictedAdditive : Prop :=
  ∀ context,
    assignmentValue (sumObservable .left .right) context =
      assignmentValue .left context + assignmentValue .right context

def CompatibleAdditive : Prop :=
  ∀ context,
    compatibleIn .left .right context →
      assignmentValue (sumObservable .left .right) context =
        assignmentValue .left context + assignmentValue .right context

theorem compatible_additivity_holds :
    CompatibleAdditive := by
  intro context compatible
  cases context with
  | separate => norm_num [assignmentValue, sumObservable]
  | joint => exact False.elim compatible

theorem unrestricted_additivity_fails :
    ¬UnrestrictedAdditive := by
  intro additive
  have joint := additive .joint
  norm_num [assignmentValue, sumObservable] at joint

theorem commuting_additivity_does_not_imply_incompatible_additivity :
    CompatibleAdditive ∧ ¬UnrestrictedAdditive :=
  ⟨compatible_additivity_holds, unrestricted_additivity_fails⟩

inductive ContextualObservable where
  | selected
deriving DecidableEq

inductive ApparatusContext where
  | first
  | second
deriving DecidableEq

def deterministicContextualScenario :
    ContextualityScenario
      ContextualObservable ApparatusContext Bool Unit where
  availableIn := fun _ _ => True
  assignedValue := fun _ _ context =>
    match context with
    | .first => false
    | .second => true
  contextConstraint := fun _ _ => True

def OutcomeDeterminateInEveryContext : Prop :=
  ∀ model observable context,
    ∃! value,
      deterministicContextualScenario.assignedValue
        model observable context = value

theorem contextual_assignment_is_determinate :
    OutcomeDeterminateInEveryContext := by
  intro model observable context
  refine
    ⟨deterministicContextualScenario.assignedValue
        model observable context, rfl, ?_⟩
  intro value equality
  exact equality.symm

theorem deterministic_assignment_varies_with_apparatus :
    deterministicContextualScenario.ContextualAt () .selected := by
  refine ⟨.first, .second, trivial, trivial, ?_⟩
  intro equality
  cases equality

theorem contextuality_does_not_imply_indeterminism :
    OutcomeDeterminateInEveryContext ∧
      deterministicContextualScenario.ContextualAt () .selected :=
  ⟨contextual_assignment_is_determinate,
    deterministic_assignment_varies_with_apparatus⟩

/-- Bell's two-spin amplitudes, density, remote fields, and local guidance. -/
structure ReducedBohmApparatusDependenceReadout where
  spinAmplitudeAt : Fin 2 → Fin 2 → Real
  selectedLocalPosition : Real
  selectedRemotePosition : Real
  configurationDensity : Real
  remoteAnalyzingFieldAt : Bool → Real
  localGuidanceCurrentAt : Bool → Real
  localGuidanceVelocityAt : Bool → Real

def HasFactorizableTwoSpinWave
    (readout : ReducedBohmApparatusDependenceReadout) : Prop :=
  ∃ first second : Fin 2 → Real,
    ∀ firstSpin secondSpin,
      readout.spinAmplitudeAt firstSpin secondSpin =
        first firstSpin * second secondSpin

def HasConfigurationDensityFormula
    (readout : ReducedBohmApparatusDependenceReadout) : Prop :=
  0 < readout.configurationDensity ∧
    readout.configurationDensity =
      readout.spinAmplitudeAt 0 0 ^ 2 +
        readout.spinAmplitudeAt 0 1 ^ 2 +
        readout.spinAmplitudeAt 1 0 ^ 2 +
        readout.spinAmplitudeAt 1 1 ^ 2

def HasDistinctRemoteAnalyzingFields
    (readout : ReducedBohmApparatusDependenceReadout) : Prop :=
  readout.remoteAnalyzingFieldAt false ≠
    readout.remoteAnalyzingFieldAt true

def HasLocalGuidanceEquation
    (readout : ReducedBohmApparatusDependenceReadout) : Prop :=
  ∀ remoteArrangement,
    readout.localGuidanceVelocityAt remoteArrangement =
      readout.localGuidanceCurrentAt remoteArrangement /
        readout.configurationDensity

def HasRemoteFieldCurrentCoupling
    (readout : ReducedBohmApparatusDependenceReadout) : Prop :=
  readout.localGuidanceCurrentAt false ≠
    readout.localGuidanceCurrentAt true

def HasDistantApparatusTrajectoryInfluence
    (readout : ReducedBohmApparatusDependenceReadout) : Prop :=
  readout.localGuidanceVelocityAt false ≠
    readout.localGuidanceVelocityAt true

def entangledWaveWithoutRemoteCurrentCoupling :
    ReducedBohmApparatusDependenceReadout where
  spinAmplitudeAt := fun firstSpin secondSpin =>
    if firstSpin = secondSpin then 0
    else if firstSpin = (0 : Fin 2) then 1 else -1
  selectedLocalPosition := 0
  selectedRemotePosition := 1
  configurationDensity := 2
  remoteAnalyzingFieldAt := fun arrangement => if arrangement then 1 else 0
  localGuidanceCurrentAt := fun _arrangement => 0
  localGuidanceVelocityAt := fun _arrangement => 0

def entangledWaveWithRemoteCurrentCoupling :
    ReducedBohmApparatusDependenceReadout :=
  { entangledWaveWithoutRemoteCurrentCoupling with
    localGuidanceCurrentAt := fun arrangement => if arrangement then 2 else 0
    localGuidanceVelocityAt := fun arrangement => if arrangement then 1 else 0 }

theorem selected_two_spin_wave_is_not_factorizable :
    ¬HasFactorizableTwoSpinWave entangledWaveWithoutRemoteCurrentCoupling := by
  rintro ⟨first, second, factor⟩
  have entry00 := factor (0 : Fin 2) (0 : Fin 2)
  have entry01 := factor (0 : Fin 2) (1 : Fin 2)
  have entry10 := factor (1 : Fin 2) (0 : Fin 2)
  have entry11 := factor (1 : Fin 2) (1 : Fin 2)
  change (0 : Real) = first 0 * second 0 at entry00
  change (1 : Real) = first 0 * second 1 at entry01
  change (-1 : Real) = first 1 * second 0 at entry10
  change (0 : Real) = first 1 * second 1 at entry11
  have cross :
      (first 0 * second 0) * (first 1 * second 1) =
        (first 0 * second 1) * (first 1 * second 0) := by
    ac_rfl
  rw [← entry00, ← entry11, ← entry01, ← entry10] at cross
  norm_num at cross

theorem remote_current_coupling_and_guidance_imply_apparatus_dependence
    (readout : ReducedBohmApparatusDependenceReadout)
    (density : HasConfigurationDensityFormula readout)
    (guidance : HasLocalGuidanceEquation readout)
    (coupling : HasRemoteFieldCurrentCoupling readout) :
    HasDistantApparatusTrajectoryInfluence readout := by
  intro sameVelocity
  have sameCurrentQuotients :
      readout.localGuidanceCurrentAt false / readout.configurationDensity =
        readout.localGuidanceCurrentAt true / readout.configurationDensity := by
    rw [← guidance false, ← guidance true]
    exact sameVelocity
  exact coupling ((div_left_inj' (ne_of_gt density.1)).mp
    sameCurrentQuotients)

theorem nonfactorable_wavefunction_without_dynamical_bridge_has_no_influence :
    ¬HasFactorizableTwoSpinWave entangledWaveWithoutRemoteCurrentCoupling ∧
      HasConfigurationDensityFormula entangledWaveWithoutRemoteCurrentCoupling ∧
      HasDistinctRemoteAnalyzingFields entangledWaveWithoutRemoteCurrentCoupling ∧
      HasLocalGuidanceEquation entangledWaveWithoutRemoteCurrentCoupling ∧
      ¬HasRemoteFieldCurrentCoupling entangledWaveWithoutRemoteCurrentCoupling ∧
      ¬HasDistantApparatusTrajectoryInfluence
        entangledWaveWithoutRemoteCurrentCoupling := by
  refine ⟨selected_two_spin_wave_is_not_factorizable, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [HasConfigurationDensityFormula,
      entangledWaveWithoutRemoteCurrentCoupling]
  · norm_num [HasDistinctRemoteAnalyzingFields,
      entangledWaveWithoutRemoteCurrentCoupling]
  · intro arrangement
    cases arrangement <;>
      norm_num [HasLocalGuidanceEquation,
        entangledWaveWithoutRemoteCurrentCoupling]
  · norm_num [HasRemoteFieldCurrentCoupling,
      entangledWaveWithoutRemoteCurrentCoupling]
  · norm_num [HasDistantApparatusTrajectoryInfluence,
      entangledWaveWithoutRemoteCurrentCoupling]

theorem distinct_remote_analyzing_fields_do_not_supply_guidance_current_coupling :
    HasDistinctRemoteAnalyzingFields entangledWaveWithoutRemoteCurrentCoupling ∧
      ¬HasRemoteFieldCurrentCoupling
        entangledWaveWithoutRemoteCurrentCoupling := by
  have witness :=
    nonfactorable_wavefunction_without_dynamical_bridge_has_no_influence
  exact ⟨witness.2.2.1, witness.2.2.2.2.1⟩

theorem positive_configuration_density_does_not_supply_remote_apparatus_influence :
    HasConfigurationDensityFormula entangledWaveWithoutRemoteCurrentCoupling ∧
      ¬HasDistantApparatusTrajectoryInfluence
        entangledWaveWithoutRemoteCurrentCoupling := by
  have witness :=
    nonfactorable_wavefunction_without_dynamical_bridge_has_no_influence
  exact ⟨witness.2.1, witness.2.2.2.2.2⟩

theorem entangled_wave_and_remote_current_coupling_exhibit_nonlocal_guidance :
    ¬HasFactorizableTwoSpinWave entangledWaveWithRemoteCurrentCoupling ∧
      HasConfigurationDensityFormula entangledWaveWithRemoteCurrentCoupling ∧
      HasDistinctRemoteAnalyzingFields entangledWaveWithRemoteCurrentCoupling ∧
      HasLocalGuidanceEquation entangledWaveWithRemoteCurrentCoupling ∧
      HasRemoteFieldCurrentCoupling entangledWaveWithRemoteCurrentCoupling ∧
      HasDistantApparatusTrajectoryInfluence
        entangledWaveWithRemoteCurrentCoupling := by
  have factorization :
      ¬HasFactorizableTwoSpinWave entangledWaveWithRemoteCurrentCoupling := by
    simpa [HasFactorizableTwoSpinWave,
      entangledWaveWithRemoteCurrentCoupling] using
        selected_two_spin_wave_is_not_factorizable
  refine ⟨factorization, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [HasConfigurationDensityFormula,
      entangledWaveWithRemoteCurrentCoupling,
      entangledWaveWithoutRemoteCurrentCoupling]
  · norm_num [HasDistinctRemoteAnalyzingFields,
      entangledWaveWithRemoteCurrentCoupling,
      entangledWaveWithoutRemoteCurrentCoupling]
  · intro arrangement
    cases arrangement <;>
      norm_num [HasLocalGuidanceEquation,
        entangledWaveWithRemoteCurrentCoupling,
        entangledWaveWithoutRemoteCurrentCoupling]
  · norm_num [HasRemoteFieldCurrentCoupling,
      entangledWaveWithRemoteCurrentCoupling,
      entangledWaveWithoutRemoteCurrentCoupling]
  · exact remote_current_coupling_and_guidance_imply_apparatus_dependence
      entangledWaveWithRemoteCurrentCoupling
      (by norm_num [HasConfigurationDensityFormula,
        entangledWaveWithRemoteCurrentCoupling,
        entangledWaveWithoutRemoteCurrentCoupling])
      (by
        intro arrangement
        cases arrangement <;>
          norm_num [HasLocalGuidanceEquation,
            entangledWaveWithRemoteCurrentCoupling,
            entangledWaveWithoutRemoteCurrentCoupling])
      (by norm_num [HasRemoteFieldCurrentCoupling,
        entangledWaveWithRemoteCurrentCoupling,
        entangledWaveWithoutRemoteCurrentCoupling])

def BothComparedTwoSpinScenariosAreNonlocal : Prop :=
  HasDistantApparatusTrajectoryInfluence
      entangledWaveWithRemoteCurrentCoupling ∧
    HasDistantApparatusTrajectoryInfluence
      entangledWaveWithoutRemoteCurrentCoupling

theorem one_nonlocal_two_spin_mechanism_does_not_prove_universal_nonlocality :
    HasDistantApparatusTrajectoryInfluence
        entangledWaveWithRemoteCurrentCoupling ∧
      ¬BothComparedTwoSpinScenariosAreNonlocal := by
  constructor
  · exact
      entangled_wave_and_remote_current_coupling_exhibit_nonlocal_guidance
        |>.2.2.2.2.2
  · intro universal
    exact
      nonfactorable_wavefunction_without_dynamical_bridge_has_no_influence
        |>.2.2.2.2.2 universal.2

def zeroBohmPosition : BohmPosition :=
  fun _ => 0

def wrongNamedBohmEquationReadout : BohmEquationReadout where
  waveComponentValueAt := fun _ _ _ _ _ => 0
  densityValueAt := fun _ _ _ => 1
  timeDerivativeValueAt := fun _ _ _ _ _ => 0
  firstLaplacianValueAt := fun _ _ _ _ _ => 0
  secondLaplacianValueAt := fun _ _ _ _ _ => 0
  interactionPotentialValueAt := fun _ => 0
  firstAnalyzingFieldComponentValueAt := fun _ _ => 0
  secondAnalyzingFieldComponentValueAt := fun _ _ => 0
  firstMagneticMomentValue := 0
  secondMagneticMomentValue := 0
  firstGradientComponentValueAt := fun _ _ _ _ _ _ => 0
  secondGradientComponentValueAt := fun _ _ _ _ _ _ => 0
  firstVelocityComponentValueAt := fun _ _ _ _ => 0
  secondVelocityComponentValueAt := fun _ _ _ _ => 0

def NamedBohmTrajectoryCalculationAt
    (readout : BohmEquationReadout) : Prop :=
  0 < readout.densityValueAt zeroBohmPosition zeroBohmPosition 0

/--
A selected positive-density trajectory setup does not supply Bell's equations
(8)-(9): this readout assigns density one to an identically zero two-spinor
wave function.
-/
theorem named_bohm_trajectory_calculation_does_not_supply_equations_eight_and_nine :
    NamedBohmTrajectoryCalculationAt wrongNamedBohmEquationReadout ∧
      ¬(wrongNamedBohmEquationReadout |>.EquationsEightAndNineFormulaAt) := by
  constructor
  · norm_num [NamedBohmTrajectoryCalculationAt,
      wrongNamedBohmEquationReadout]
  · intro formula
    have density :=
      formula.1 zeroBohmPosition zeroBohmPosition 0
    norm_num [BohmEquationReadout.DensityFormulaAt,
      wrongNamedBohmEquationReadout] at density

def wrongNamedSpinHalfFormula : SpinHalfFormulaReadout where
  observableMatrixValueAt := fun _ _ => 0
  spectralValueAt := fun _ => True
  hiddenOutcomeValueAt := fun _ => 0
  alphaValue := 1
  betaXValue := 1
  betaYValue := 0
  betaZValue := 0
  uniformAverageValue := 0

def NamedSpinHalfConstructionAt
    (readout : SpinHalfFormulaReadout) : Prop :=
  0 < readout.betaNormValue ∧
    readout.directionComponentValue ≠ 0

/--
A nontrivial spin-direction setup does not retain Bell's equations (1)-(3):
this readout has nonzero `beta` and selected direction while its `(0, 0)`
observable entry disagrees with the selected `alpha + beta dot sigma` matrix.
-/
theorem named_spin_half_construction_does_not_supply_equations_one_through_three :
    NamedSpinHalfConstructionAt wrongNamedSpinHalfFormula ∧
      ¬(wrongNamedSpinHalfFormula
        |>.EquationsOneThroughThreeAndUniformAverageFormulaAt) := by
  constructor
  · norm_num [NamedSpinHalfConstructionAt,
      SpinHalfFormulaReadout.betaNormValue,
      SpinHalfFormulaReadout.directionComponentValue,
      wrongNamedSpinHalfFormula]
  · intro formula
    have equationOne := formula.1 (0 : Fin 2) (0 : Fin 2)
    norm_num [SpinHalfFormulaReadout.EquationOnePauliObservableAt,
      SpinHalfFormulaReadout.pauliObservableEntryValueAt,
      wrongNamedSpinHalfFormula] at equationOne

end Countermodels

end PhysicsLogic.Papers.Bell1966
