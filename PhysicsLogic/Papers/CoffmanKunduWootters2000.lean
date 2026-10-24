import PhysicsLogic.Framework.TripartiteSharingConstraint
import PhysicsLogic.Framework.Entanglement
import PhysicsLogic.Paradigm.QuantumNonseparability
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic

/-!
# Formal Logic of Coffman-Kundu-Wootters 2000

This module parses the logic of *Distributed Entanglement*.  The spin-flip
construction, eigenvalue algebra, convex-roof minimization, polynomial
invariant, and example-state calculations remain explicit paper-local
hypotheses.  Lean checks the deductions from their exact outputs.

The paper's proved three-qubit and mixed-state inequalities are kept distinct
from its final conjecture for arbitrary numbers of qubits.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CoffmanKunduWootters2000

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.QuantumNonseparability
open scoped BigOperators

universe u

structure CKWTypes where
  Theory : Type u
  System : Type u
  State : Type u
  Qubit : Type u
  DensityMatrix : Type u
  Decomposition : Type u
  Regime : Type u

/-- Typed identity of the paper's pure-state monogamy derivation. -/
inductive CoffmanKunduWoottersTripartiteSharingDerivation where
  | spinFlipTraceDeterminantCompositeTangleAndSelectedPairSaturation
deriving DecidableEq, Repr

/-- Typed identity of the paper's selected AB entanglement-witness route. -/
inductive CoffmanKunduWoottersBipartiteEntanglementDerivation where
  | selectedABSpinFlipTangleWitness
deriving DecidableEq, Repr

/-- Typed identity of the selected AB tangle-to-sharing handoff. -/
inductive CoffmanKunduWoottersEntanglementSharingHandoffDerivation where
  | selectedABTangleMonogamySaturationHandoff
deriving DecidableEq, Repr

/--
Paper-local readout for author-TeX lines 149-176, equations (1)-(2).  It keeps
the standard two-qubit basis, the printed sigma-y matrix, its tensor-square
action, the entrywise complex conjugation in the spin flip, and the ordered
four-root tangle formula.  Matrix positivity and spectral existence remain
imported mathematics; their exact nonnegative-root output is retained here.
-/
structure TangleDefinitionFormulaReadout
    (DensityMatrix : Type u) where
  pairDensityMatrix : DensityMatrix
  spinFlippedDensityMatrix : DensityMatrix
  pairBasisIndexAt : Fin 2 -> Fin 2 -> Fin 4
  matrixEntryValueAt : DensityMatrix -> Fin 4 -> Fin 4 -> Complex
  sigmaYEntryValueAt : Fin 2 -> Fin 2 -> Complex
  sigmaYTensorEntryValueAt : Fin 4 -> Fin 4 -> Complex
  spinFlipProductEigenvalueValueAt :
    DensityMatrix -> DensityMatrix -> Fin 4 -> Real
  lambdaValueAt : Fin 4 -> Real
  tangleValue : Real

namespace TangleDefinitionFormulaReadout

variable {DensityMatrix : Type u}

def matrixOperator (readout : TangleDefinitionFormulaReadout DensityMatrix)
    (matrix : DensityMatrix) : FiniteQuantumState.Operator (Fin 4) :=
  readout.matrixEntryValueAt matrix

set_option backward.isDefEq.respectTransparency false in
/-- Positivity, normalization, and the spectrum of the actual spin-flip product. -/
def MatrixDomainAt (readout : TangleDefinitionFormulaReadout DensityMatrix) : Prop :=
  FiniteQuantumState.IsDensity (readout.matrixOperator readout.pairDensityMatrix) /\
    ((readout.matrixOperator readout.pairDensityMatrix) *
      (readout.matrixOperator readout.spinFlippedDensityMatrix)).charpoly =
        ∏ i, (Polynomial.X - Polynomial.C
          ((readout.spinFlipProductEigenvalueValueAt
            readout.pairDensityMatrix readout.spinFlippedDensityMatrix i : Real) : Complex))

/--
The standard pair basis is complete and noncollapsing, and the four retained
roots are nonnegative square roots of real nonnegative product eigenvalues in
decreasing order.
-/
def FormulaDomainAt
    (readout : TangleDefinitionFormulaReadout DensityMatrix) : Prop :=
  (∀ index,
      0 <=
        readout.spinFlipProductEigenvalueValueAt
          readout.pairDensityMatrix readout.spinFlippedDensityMatrix index /\
        0 <= readout.lambdaValueAt index /\
          readout.lambdaValueAt index ^ 2 =
            readout.spinFlipProductEigenvalueValueAt
              readout.pairDensityMatrix readout.spinFlippedDensityMatrix index) /\
    readout.lambdaValueAt 3 <= readout.lambdaValueAt 2 /\
      readout.lambdaValueAt 2 <= readout.lambdaValueAt 1 /\
        readout.lambdaValueAt 1 <= readout.lambdaValueAt 0 /\
          (∀ i j m n,
            readout.pairBasisIndexAt i j =
                readout.pairBasisIndexAt m n ->
              i = m /\ j = n) /\
            (∀ row, ∃ i j, readout.pairBasisIndexAt i j = row) /\
              readout.MatrixDomainAt

/-- The printed `sigma_y = [[0,-i],[i,0]]` convention. -/
def SigmaYMatrixAt
    (readout : TangleDefinitionFormulaReadout DensityMatrix) : Prop :=
  readout.sigmaYEntryValueAt 0 0 = 0 /\
    readout.sigmaYEntryValueAt 0 1 = -Complex.I /\
      readout.sigmaYEntryValueAt 1 0 = Complex.I /\
        readout.sigmaYEntryValueAt 1 1 = 0

/--
The selected four-by-four operator is literally the tensor square of the
printed two-by-two sigma-y matrix in the standard pair basis.
-/
def SigmaYTensorSquareAt
    (readout : TangleDefinitionFormulaReadout DensityMatrix) : Prop :=
  ∀ i j m n,
    readout.sigmaYTensorEntryValueAt
        (readout.pairBasisIndexAt i j)
        (readout.pairBasisIndexAt m n) =
      readout.sigmaYEntryValueAt i m *
        readout.sigmaYEntryValueAt j n

/--
Author TeX equation (1), entrywise:

`tilde rho_AB = (sigma_y tensor sigma_y) rho_AB^*
  (sigma_y tensor sigma_y)`.
-/
def EquationOneSpinFlipAt
    (readout : TangleDefinitionFormulaReadout DensityMatrix) : Prop :=
  ∀ row column,
    readout.matrixEntryValueAt
        readout.spinFlippedDensityMatrix row column =
      ∑ left : Fin 4, ∑ right : Fin 4,
        readout.sigmaYTensorEntryValueAt row left *
          star
            (readout.matrixEntryValueAt
              readout.pairDensityMatrix left right) *
            readout.sigmaYTensorEntryValueAt right column

/--
Author TeX equation (2):

`tau_AB = [max {lambda_1 - lambda_2 - lambda_3 - lambda_4, 0}]^2`.
-/
def EquationTwoTangleAt
    (readout : TangleDefinitionFormulaReadout DensityMatrix) : Prop :=
  readout.tangleValue =
    (max
      (readout.lambdaValueAt 0 -
        readout.lambdaValueAt 1 -
          readout.lambdaValueAt 2 -
            readout.lambdaValueAt 3)
      0) ^ 2

/-- The complete selected equations-(1)-(2) definition package. -/
def SourceFormulaAt
    (readout : TangleDefinitionFormulaReadout DensityMatrix) : Prop :=
  readout.FormulaDomainAt /\
    readout.SigmaYMatrixAt /\
      readout.SigmaYTensorSquareAt /\
        readout.EquationOneSpinFlipAt /\
          readout.EquationTwoTangleAt

theorem source_formula_retains_actual_matrix_domain
    (readout : TangleDefinitionFormulaReadout DensityMatrix)
    (source : readout.SourceFormulaAt) : readout.MatrixDomainAt :=
  source.1.2.2.2.2.2.2

theorem equation_two_gives_nonnegative_tangle
    (readout : TangleDefinitionFormulaReadout DensityMatrix)
    (equationTwo : readout.EquationTwoTangleAt) :
    0 <= readout.tangleValue := by
  unfold EquationTwoTangleAt at equationTwo
  rw [equationTwo]
  positivity

end TangleDefinitionFormulaReadout

/--
Paper-local readout for the pure three-qubit calculation in author-TeX
lines 207-317, equations (3)-(10).  The readout does not prove spectral
linear algebra or the coefficient contractions.  It keeps the actual
two-eigenvalue, coefficient-sum, and determinant formulas that the paper
imports into its physical argument.
-/
structure SpinFlipTraceFormulaReadout
    (State DensityMatrix : Type u) where
  pureState : State
  pairAB : DensityMatrix
  pairAC : DensityMatrix
  basisStateValueAt : Fin 2 -> Fin 2 -> Fin 2 -> State
  scaledBasisStateValueAt : Complex -> State -> State
  threeIndexStateSumValueAt :
    (Fin 2 -> Fin 2 -> Fin 2 -> State) -> State
  coefficientValueAt : Fin 2 -> Fin 2 -> Fin 2 -> Complex
  epsilonValueAt : Fin 2 -> Fin 2 -> Complex
  lambdaABFirst : Real
  lambdaABSecond : Real
  lambdaACFirst : Real
  lambdaACSecond : Real
  tangleABValue : Real
  tangleACValue : Real
  traceSpinFlipABValue : Real
  traceSpinFlipACValue : Real
  determinantAValue : Real
  determinantBValue : Real
  determinantCValue : Real
  traceRhoBSquaredValue : Real
  traceRhoCSquaredValue : Real

namespace SpinFlipTraceFormulaReadout

variable {State DensityMatrix : Type u}

/--
The two retained square roots are ordered and nonnegative, as they are the
square roots of the only possibly nonzero eigenvalues of the spin-flipped
pair products.
-/
def FormulaDomainAt
    (readout : SpinFlipTraceFormulaReadout State DensityMatrix) : Prop :=
  0 <= readout.lambdaABSecond /\
    readout.lambdaABSecond <= readout.lambdaABFirst /\
      0 <= readout.lambdaACSecond /\
        readout.lambdaACSecond <= readout.lambdaACFirst

/-- Author TeX convention immediately below equation (5). -/
def EpsilonConventionAt
    (readout : SpinFlipTraceFormulaReadout State DensityMatrix) : Prop :=
  readout.epsilonValueAt 0 1 = 1 /\
    readout.epsilonValueAt 1 0 = -1 /\
      readout.epsilonValueAt 0 0 = 0 /\
        readout.epsilonValueAt 1 1 = 0

/--
Author TeX equation (3), before the final inequality:

`tau_AB = (lambda_1 - lambda_2)^2` and
`Tr (rho_AB tilde rho_AB) = lambda_1^2 + lambda_2^2`.
-/
def EquationThreeABAt
    (readout : SpinFlipTraceFormulaReadout State DensityMatrix) : Prop :=
  readout.tangleABValue =
      (readout.lambdaABFirst - readout.lambdaABSecond) ^ 2 /\
    readout.traceSpinFlipABValue =
      readout.lambdaABFirst ^ 2 + readout.lambdaABSecond ^ 2

/-- The `AC` analogue of author TeX equation (3), used in equation (4). -/
def EquationThreeACAt
    (readout : SpinFlipTraceFormulaReadout State DensityMatrix) : Prop :=
  readout.tangleACValue =
      (readout.lambdaACFirst - readout.lambdaACSecond) ^ 2 /\
    readout.traceSpinFlipACValue =
      readout.lambdaACFirst ^ 2 + readout.lambdaACSecond ^ 2

/--
Author TeX equation (5):

`|xi> = sum_ijk a_ijk |ijk>`.

The abstract sum and scalar-action operations remain imported mathematics, but
the selected state, all three binary indices, basis states, and coefficients
are retained in the equation itself.
-/
def EquationFiveStateExpansionAt
    (readout : SpinFlipTraceFormulaReadout State DensityMatrix) : Prop :=
  readout.pureState =
    readout.threeIndexStateSumValueAt
      (fun i j k =>
        readout.scaledBasisStateValueAt
          (readout.coefficientValueAt i j k)
          (readout.basisStateValueAt i j k))

/--
Author TeX equation (6), with every binary index retained.  The expression is
the coefficient contraction for `Tr (rho_AB tilde rho_AB)` after tracing C.
-/
def EquationSixCoefficientTraceAt
    (readout : SpinFlipTraceFormulaReadout State DensityMatrix) : Prop :=
  Complex.ofReal readout.traceSpinFlipABValue =
    ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      ∑ m : Fin 2, ∑ n : Fin 2, ∑ m' : Fin 2,
        ∑ n' : Fin 2, ∑ p : Fin 2, ∑ i' : Fin 2, ∑ j' : Fin 2,
          readout.coefficientValueAt i j k *
            star (readout.coefficientValueAt m n k) *
              readout.epsilonValueAt m m' *
                readout.epsilonValueAt n n' *
                  star (readout.coefficientValueAt m' n' p) *
                    readout.coefficientValueAt i' j' p *
                      readout.epsilonValueAt i' i *
                        readout.epsilonValueAt j' j

/--
Author TeX equation (7), the explicit output of the epsilon substitutions in
the coefficient trace formula.
-/
def EquationSevenABAt
    (readout : SpinFlipTraceFormulaReadout State DensityMatrix) : Prop :=
  readout.traceSpinFlipABValue =
    2 * readout.determinantAValue -
      readout.traceRhoBSquaredValue +
        readout.traceRhoCSquaredValue

/--
The unit-trace two-by-two identity used between equations (7) and (8):
`Tr rho_X^2 = 1 - 2 det rho_X` for X = B, C.
-/
def UnitTraceDeterminantReductionAt
    (readout : SpinFlipTraceFormulaReadout State DensityMatrix) : Prop :=
  readout.traceRhoBSquaredValue =
      1 - 2 * readout.determinantBValue /\
    readout.traceRhoCSquaredValue =
      1 - 2 * readout.determinantCValue

/-- Author TeX equation (8), obtained from equation (7). -/
def EquationEightABAt
    (readout : SpinFlipTraceFormulaReadout State DensityMatrix) : Prop :=
  readout.traceSpinFlipABValue =
    2 *
      (readout.determinantAValue +
        readout.determinantBValue -
          readout.determinantCValue)

/-- Author TeX equation (9), the symmetric `AC` trace formula. -/
def EquationNineACAt
    (readout : SpinFlipTraceFormulaReadout State DensityMatrix) : Prop :=
  readout.traceSpinFlipACValue =
    2 *
      (readout.determinantAValue +
        readout.determinantCValue -
          readout.determinantBValue)

/-- Author TeX equation (10), the summed trace/determinant identity. -/
def EquationTenTraceSumAt
    (readout : SpinFlipTraceFormulaReadout State DensityMatrix) : Prop :=
  readout.traceSpinFlipABValue + readout.traceSpinFlipACValue =
    4 * readout.determinantAValue

/--
The complete equations-(3)-(10) source package.  Equation (8) and equation
(10) are deliberately not stored here: Lean derives them from the printed
equation (7), the unit-trace reduction, and the symmetric equation (9).
-/
def SourceFormulaAt
    (readout : SpinFlipTraceFormulaReadout State DensityMatrix) : Prop :=
  readout.FormulaDomainAt /\
    readout.EpsilonConventionAt /\
      readout.EquationThreeABAt /\
        readout.EquationThreeACAt /\
          readout.EquationFiveStateExpansionAt /\
            readout.EquationSixCoefficientTraceAt /\
              readout.EquationSevenABAt /\
                readout.UnitTraceDeterminantReductionAt /\
                  readout.EquationNineACAt

theorem equation_three_formulas_give_pair_trace_bounds
    (readout : SpinFlipTraceFormulaReadout State DensityMatrix)
    (domain : readout.FormulaDomainAt)
    (ab : readout.EquationThreeABAt)
    (ac : readout.EquationThreeACAt) :
    readout.tangleABValue <= readout.traceSpinFlipABValue /\
      readout.tangleACValue <= readout.traceSpinFlipACValue := by
  unfold FormulaDomainAt at domain
  unfold EquationThreeABAt at ab
  unfold EquationThreeACAt at ac
  rcases domain with ⟨abSecondNonnegative, abOrder,
    acSecondNonnegative, acOrder⟩
  rcases ab with ⟨abTangle, abTrace⟩
  rcases ac with ⟨acTangle, acTrace⟩
  constructor <;> nlinarith

theorem equation_seven_and_unit_trace_give_equation_eight
    (readout : SpinFlipTraceFormulaReadout State DensityMatrix)
    (seven : readout.EquationSevenABAt)
    (unitTrace : readout.UnitTraceDeterminantReductionAt) :
    readout.EquationEightABAt := by
  unfold EquationSevenABAt at seven
  unfold UnitTraceDeterminantReductionAt at unitTrace
  unfold EquationEightABAt
  rcases unitTrace with ⟨traceB, traceC⟩
  linarith

theorem equations_eight_and_nine_give_equation_ten
    (readout : SpinFlipTraceFormulaReadout State DensityMatrix)
    (eight : readout.EquationEightABAt)
    (nine : readout.EquationNineACAt) :
    readout.EquationTenTraceSumAt := by
  unfold EquationEightABAt at eight
  unfold EquationNineACAt at nine
  unfold EquationTenTraceSumAt
  linarith

end SpinFlipTraceFormulaReadout

structure ThreeQubitCoefficientVector where
  coefficient000 : Complex
  coefficient001 : Complex
  coefficient010 : Complex
  coefficient011 : Complex
  coefficient100 : Complex
  coefficient101 : Complex
  coefficient110 : Complex
  coefficient111 : Complex

namespace ThreeQubitCoefficientVector

def diagonalPolynomial (coefficients : ThreeQubitCoefficientVector) : Complex :=
  coefficients.coefficient000 ^ 2 * coefficients.coefficient111 ^ 2 +
    coefficients.coefficient001 ^ 2 * coefficients.coefficient110 ^ 2 +
      coefficients.coefficient010 ^ 2 * coefficients.coefficient101 ^ 2 +
        coefficients.coefficient100 ^ 2 * coefficients.coefficient011 ^ 2

def planarPolynomial (coefficients : ThreeQubitCoefficientVector) : Complex :=
  coefficients.coefficient000 * coefficients.coefficient111 *
        coefficients.coefficient011 * coefficients.coefficient100 +
    coefficients.coefficient000 * coefficients.coefficient111 *
        coefficients.coefficient101 * coefficients.coefficient010 +
      coefficients.coefficient000 * coefficients.coefficient111 *
          coefficients.coefficient110 * coefficients.coefficient001 +
        coefficients.coefficient011 * coefficients.coefficient100 *
            coefficients.coefficient101 * coefficients.coefficient010 +
          coefficients.coefficient011 * coefficients.coefficient100 *
              coefficients.coefficient110 * coefficients.coefficient001 +
            coefficients.coefficient101 * coefficients.coefficient010 *
              coefficients.coefficient110 * coefficients.coefficient001

def tetrahedralPolynomial
    (coefficients : ThreeQubitCoefficientVector) : Complex :=
  coefficients.coefficient000 * coefficients.coefficient110 *
        coefficients.coefficient101 * coefficients.coefficient011 +
    coefficients.coefficient111 * coefficients.coefficient001 *
      coefficients.coefficient010 * coefficients.coefficient100

def residualPolynomial (coefficients : ThreeQubitCoefficientVector) : Complex :=
  coefficients.diagonalPolynomial - 2 * coefficients.planarPolynomial +
    4 * coefficients.tetrahedralPolynomial

noncomputable def residualPolynomialMagnitude
    (coefficients : ThreeQubitCoefficientVector) : Real :=
  Real.sqrt (Complex.normSq coefficients.residualPolynomial)

def swapFirstSecond
    (coefficients : ThreeQubitCoefficientVector) :
    ThreeQubitCoefficientVector where
  coefficient000 := coefficients.coefficient000
  coefficient001 := coefficients.coefficient001
  coefficient010 := coefficients.coefficient100
  coefficient011 := coefficients.coefficient101
  coefficient100 := coefficients.coefficient010
  coefficient101 := coefficients.coefficient011
  coefficient110 := coefficients.coefficient110
  coefficient111 := coefficients.coefficient111

def swapSecondThird
    (coefficients : ThreeQubitCoefficientVector) :
    ThreeQubitCoefficientVector where
  coefficient000 := coefficients.coefficient000
  coefficient001 := coefficients.coefficient010
  coefficient010 := coefficients.coefficient001
  coefficient011 := coefficients.coefficient011
  coefficient100 := coefficients.coefficient100
  coefficient101 := coefficients.coefficient110
  coefficient110 := coefficients.coefficient101
  coefficient111 := coefficients.coefficient111

theorem printed_diagonal_polynomial_is_permutation_invariant
    (coefficients : ThreeQubitCoefficientVector) :
    coefficients.swapFirstSecond.diagonalPolynomial =
        coefficients.diagonalPolynomial ∧
      coefficients.swapSecondThird.diagonalPolynomial =
        coefficients.diagonalPolynomial := by
  constructor <;>
    simp only [diagonalPolynomial, swapFirstSecond, swapSecondThird] <;> ring

theorem printed_planar_polynomial_is_permutation_invariant
    (coefficients : ThreeQubitCoefficientVector) :
    coefficients.swapFirstSecond.planarPolynomial =
        coefficients.planarPolynomial ∧
      coefficients.swapSecondThird.planarPolynomial =
        coefficients.planarPolynomial := by
  constructor <;>
    simp only [planarPolynomial, swapFirstSecond, swapSecondThird] <;> ring

theorem printed_tetrahedral_polynomial_is_permutation_invariant
    (coefficients : ThreeQubitCoefficientVector) :
    coefficients.swapFirstSecond.tetrahedralPolynomial =
        coefficients.tetrahedralPolynomial ∧
      coefficients.swapSecondThird.tetrahedralPolynomial =
        coefficients.tetrahedralPolynomial := by
  constructor <;>
    simp only [tetrahedralPolynomial, swapFirstSecond, swapSecondThird] <;> ring

theorem printed_residual_polynomial_is_permutation_invariant
    (coefficients : ThreeQubitCoefficientVector) :
    coefficients.swapFirstSecond.residualPolynomial =
        coefficients.residualPolynomial ∧
      coefficients.swapSecondThird.residualPolynomial =
        coefficients.residualPolynomial := by
  obtain ⟨firstDiagonal, secondDiagonal⟩ :=
    coefficients.printed_diagonal_polynomial_is_permutation_invariant
  obtain ⟨firstPlanar, secondPlanar⟩ :=
    coefficients.printed_planar_polynomial_is_permutation_invariant
  obtain ⟨firstTetrahedral, secondTetrahedral⟩ :=
    coefficients.printed_tetrahedral_polynomial_is_permutation_invariant
  constructor
  · unfold residualPolynomial
    rw [firstDiagonal, firstPlanar, firstTetrahedral]
  · unfold residualPolynomial
    rw [secondDiagonal, secondPlanar, secondTetrahedral]

theorem printed_residual_magnitude_is_permutation_invariant
    (coefficients : ThreeQubitCoefficientVector) :
    coefficients.swapFirstSecond.residualPolynomialMagnitude =
        coefficients.residualPolynomialMagnitude ∧
      coefficients.swapSecondThird.residualPolynomialMagnitude =
        coefficients.residualPolynomialMagnitude := by
  obtain ⟨first, second⟩ :=
    coefficients.printed_residual_polynomial_is_permutation_invariant
  constructor
  · simp only [residualPolynomialMagnitude, first]
  · simp only [residualPolynomialMagnitude, second]

def normSquared (coefficients : ThreeQubitCoefficientVector) : Real :=
  Complex.normSq coefficients.coefficient000 +
    Complex.normSq coefficients.coefficient001 +
      Complex.normSq coefficients.coefficient010 +
        Complex.normSq coefficients.coefficient011 +
          Complex.normSq coefficients.coefficient100 +
            Complex.normSq coefficients.coefficient101 +
              Complex.normSq coefficients.coefficient110 +
                Complex.normSq coefficients.coefficient111

def coefficientValueAt (coefficients : ThreeQubitCoefficientVector)
    (first second third : Fin 2) : Complex :=
  match first.val, second.val, third.val with
  | 0, 0, 0 => coefficients.coefficient000
  | 0, 0, 1 => coefficients.coefficient001
  | 0, 1, 0 => coefficients.coefficient010
  | 0, 1, 1 => coefficients.coefficient011
  | 1, 0, 0 => coefficients.coefficient100
  | 1, 0, 1 => coefficients.coefficient101
  | 1, 1, 0 => coefficients.coefficient110
  | 1, 1, 1 => coefficients.coefficient111
  | _, _, _ => 0

noncomputable def normalizedGHZAmplitude : Complex :=
  Complex.ofReal (Real.sqrt (2 : Real) / 2)

noncomputable def normalizedGHZCoefficients : ThreeQubitCoefficientVector where
  coefficient000 := normalizedGHZAmplitude
  coefficient001 := 0
  coefficient010 := 0
  coefficient011 := 0
  coefficient100 := 0
  coefficient101 := 0
  coefficient110 := 0
  coefficient111 := normalizedGHZAmplitude

theorem normalized_ghz_amplitude_has_half_probability_and_square :
    Complex.normSq normalizedGHZAmplitude = (1 / 2 : Real) ∧
      normalizedGHZAmplitude ^ 2 = (1 / 2 : Complex) := by
  have squareRootSquare : Real.sqrt (2 : Real) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  constructor
  · norm_num [normalizedGHZAmplitude, Complex.normSq_apply]
  · have realSquare :
        (Real.sqrt (2 : Real) / 2) ^ 2 = (1 / 2 : Real) := by
      nlinarith
    calc
      normalizedGHZAmplitude ^ 2 =
          Complex.ofReal ((Real.sqrt (2 : Real) / 2) ^ 2) := by
            simp [normalizedGHZAmplitude]
      _ = (1 / 2 : Complex) := by
            rw [realSquare]
            norm_num

theorem original_normalized_ghz_state_has_unit_residual_tangle :
    normalizedGHZCoefficients.normSquared = 1 ∧
      normalizedGHZCoefficients.diagonalPolynomial = 1 / 4 ∧
        normalizedGHZCoefficients.planarPolynomial = 0 ∧
          normalizedGHZCoefficients.tetrahedralPolynomial = 0 ∧
            normalizedGHZCoefficients.residualPolynomial = 1 / 4 ∧
              4 * normalizedGHZCoefficients.residualPolynomialMagnitude = 1 := by
  obtain ⟨probability, square⟩ :=
    normalized_ghz_amplitude_has_half_probability_and_square
  norm_num [normalizedGHZCoefficients, normSquared, diagonalPolynomial,
    planarPolynomial, tetrahedralPolynomial, residualPolynomial,
    residualPolynomialMagnitude, probability, square,
    Complex.normSq_apply]
  rfl

def singleExcitationCoefficients
    (alpha beta gamma : Complex) : ThreeQubitCoefficientVector where
  coefficient000 := 0
  coefficient001 := gamma
  coefficient010 := beta
  coefficient011 := 0
  coefficient100 := alpha
  coefficient101 := 0
  coefficient110 := 0
  coefficient111 := 0

def singleExcitationABTangle
    (alpha beta : Complex) : Real :=
  4 * Complex.normSq alpha * Complex.normSq beta

def singleExcitationACTangle
    (alpha gamma : Complex) : Real :=
  4 * Complex.normSq alpha * Complex.normSq gamma

def singleExcitationAWithBCTangle
    (alpha beta gamma : Complex) : Real :=
  4 * Complex.normSq alpha *
    (Complex.normSq beta + Complex.normSq gamma)

theorem single_excitation_family_has_zero_residual_polynomial
    (alpha beta gamma : Complex) :
    (singleExcitationCoefficients alpha beta gamma).diagonalPolynomial = 0 ∧
      (singleExcitationCoefficients alpha beta gamma).planarPolynomial = 0 ∧
        (singleExcitationCoefficients alpha beta gamma).tetrahedralPolynomial =
            0 ∧
          (singleExcitationCoefficients alpha beta gamma).residualPolynomial =
            0 := by
  simp [singleExcitationCoefficients, diagonalPolynomial,
    planarPolynomial, tetrahedralPolynomial, residualPolynomial]

theorem single_excitation_family_saturates_printed_pairwise_tangle_bound
    (alpha beta gamma : Complex) :
    singleExcitationABTangle alpha beta +
        singleExcitationACTangle alpha gamma =
      singleExcitationAWithBCTangle alpha beta gamma := by
  unfold singleExcitationABTangle singleExcitationACTangle
    singleExcitationAWithBCTangle
  ring

noncomputable def planarProductCoefficients : ThreeQubitCoefficientVector where
  coefficient000 := 1 / 2
  coefficient001 := 0
  coefficient010 := 0
  coefficient011 := 1 / 2
  coefficient100 := 1 / 2
  coefficient101 := 0
  coefficient110 := 0
  coefficient111 := 1 / 2

noncomputable def tetrahedralGHZCoefficients : ThreeQubitCoefficientVector where
  coefficient000 := 1 / 2
  coefficient001 := 0
  coefficient010 := 0
  coefficient011 := 1 / 2
  coefficient100 := 0
  coefficient101 := 1 / 2
  coefficient110 := 1 / 2
  coefficient111 := 0

noncomputable def phaseReversedTetrahedralCoefficients :
    ThreeQubitCoefficientVector :=
  { tetrahedralGHZCoefficients with coefficient011 := -(1 / 2) }

theorem planar_product_state_cancels_diagonal_and_planar_contributions :
    planarProductCoefficients.normSquared = 1 ∧
      planarProductCoefficients.diagonalPolynomial = 1 / 8 ∧
        planarProductCoefficients.planarPolynomial = 1 / 16 ∧
          planarProductCoefficients.tetrahedralPolynomial = 0 ∧
            planarProductCoefficients.residualPolynomial = 0 := by
  norm_num [planarProductCoefficients, normSquared, diagonalPolynomial,
    planarPolynomial, tetrahedralPolynomial, residualPolynomial,
    Complex.normSq_apply]
  rfl

theorem tetrahedral_ghz_state_requires_the_printed_factor_four :
    tetrahedralGHZCoefficients.normSquared = 1 ∧
      tetrahedralGHZCoefficients.diagonalPolynomial = 0 ∧
        tetrahedralGHZCoefficients.planarPolynomial = 0 ∧
          tetrahedralGHZCoefficients.tetrahedralPolynomial = 1 / 16 ∧
            tetrahedralGHZCoefficients.residualPolynomial = 1 / 4 ∧
              tetrahedralGHZCoefficients.residualPolynomialMagnitude = 1 / 4 := by
  norm_num [tetrahedralGHZCoefficients, normSquared, diagonalPolynomial,
    planarPolynomial, tetrahedralPolynomial, residualPolynomial,
    residualPolynomialMagnitude, Complex.normSq_apply]
  rfl

theorem phase_reversed_tetrahedron_requires_absolute_polynomial_value :
    phaseReversedTetrahedralCoefficients.normSquared = 1 ∧
      phaseReversedTetrahedralCoefficients.residualPolynomial = -(1 / 4) ∧
        phaseReversedTetrahedralCoefficients.residualPolynomialMagnitude =
          1 / 4 := by
  norm_num [phaseReversedTetrahedralCoefficients,
    tetrahedralGHZCoefficients, normSquared, diagonalPolynomial,
    planarPolynomial, tetrahedralPolynomial, residualPolynomial,
    residualPolynomialMagnitude, Complex.normSq_apply]
  rfl

end ThreeQubitCoefficientVector

structure ResidualTangleFormulaReadout (State : Type u) where
  pureState : State
  coefficientValueAt : Fin 2 → Fin 2 → Fin 2 → Complex
  diagonalPolynomialValue : Complex
  planarPolynomialValue : Complex
  tetrahedralPolynomialValue : Complex
  restrictedABEigenvalueProduct : Real
  restrictedACEigenvalueProduct : Real
  residualTangleValue : Real

namespace ResidualTangleFormulaReadout

variable {State : Type u}

def coefficientVector
    (readout : ResidualTangleFormulaReadout State) :
    ThreeQubitCoefficientVector where
  coefficient000 := readout.coefficientValueAt 0 0 0
  coefficient001 := readout.coefficientValueAt 0 0 1
  coefficient010 := readout.coefficientValueAt 0 1 0
  coefficient011 := readout.coefficientValueAt 0 1 1
  coefficient100 := readout.coefficientValueAt 1 0 0
  coefficient101 := readout.coefficientValueAt 1 0 1
  coefficient110 := readout.coefficientValueAt 1 1 0
  coefficient111 := readout.coefficientValueAt 1 1 1

def DiagonalCoefficientFormulaAt
    (readout : ResidualTangleFormulaReadout State) : Prop :=
  readout.diagonalPolynomialValue =
    readout.coefficientVector.diagonalPolynomial

def PlanarCoefficientFormulaAt
    (readout : ResidualTangleFormulaReadout State) : Prop :=
  readout.planarPolynomialValue =
    readout.coefficientVector.planarPolynomial

def TetrahedralCoefficientFormulaAt
    (readout : ResidualTangleFormulaReadout State) : Prop :=
  readout.tetrahedralPolynomialValue =
    readout.coefficientVector.tetrahedralPolynomial

def RestrictedDeterminantProductFormulaAt
    (readout : ResidualTangleFormulaReadout State) : Prop :=
  readout.restrictedABEigenvalueProduct =
      readout.coefficientVector.residualPolynomialMagnitude ∧
    readout.restrictedACEigenvalueProduct =
      readout.coefficientVector.residualPolynomialMagnitude

def PairProductResidualFormulaAt
    (readout : ResidualTangleFormulaReadout State) : Prop :=
  readout.residualTangleValue =
    2 * (readout.restrictedABEigenvalueProduct +
      readout.restrictedACEigenvalueProduct)

def PrintedResidualFormulaAt
    (readout : ResidualTangleFormulaReadout State) : Prop :=
  readout.residualTangleValue =
    4 * readout.coefficientVector.residualPolynomialMagnitude

def SourceFormulaAt
    (readout : ResidualTangleFormulaReadout State) : Prop :=
  readout.DiagonalCoefficientFormulaAt ∧
    readout.PlanarCoefficientFormulaAt ∧
      readout.TetrahedralCoefficientFormulaAt ∧
        readout.RestrictedDeterminantProductFormulaAt ∧
          readout.PairProductResidualFormulaAt

theorem restricted_determinant_products_give_printed_residual_formula
    (readout : ResidualTangleFormulaReadout State)
    (determinants : readout.RestrictedDeterminantProductFormulaAt)
    (residual : readout.PairProductResidualFormulaAt) :
    readout.PrintedResidualFormulaAt := by
  unfold RestrictedDeterminantProductFormulaAt at determinants
  unfold PairProductResidualFormulaAt at residual
  unfold PrintedResidualFormulaAt
  rcases determinants with ⟨ab, ac⟩
  rw [ab, ac] at residual
  linarith

theorem source_formula_gives_nonnegative_printed_residual
    (readout : ResidualTangleFormulaReadout State)
    (source : readout.SourceFormulaAt) :
    0 ≤ readout.residualTangleValue ∧
      readout.PrintedResidualFormulaAt := by
  obtain ⟨_, _, _, determinants, pairResidual⟩ := source
  have printed :=
    readout.restricted_determinant_products_give_printed_residual_formula
      determinants pairResidual
  constructor
  · unfold PrintedResidualFormulaAt at printed
    rw [printed]
    exact mul_nonneg (by norm_num)
      (Real.sqrt_nonneg _)
  · exact printed

end ResidualTangleFormulaReadout

/-- Paper-local physical and calculational vocabulary. -/
structure DistributedEntanglementFramework (T : CKWTypes) where
  selectedTheory : T.Theory
  selectedSystem : T.System
  selectedPureState : T.State
  selectedMixedState : T.State
  ghzState : T.State
  wState : T.State
  qubitA : T.Qubit
  qubitB : T.Qubit
  qubitC : T.Qubit
  pairAB : T.DensityMatrix
  pairAC : T.DensityMatrix
  spinFlippedPairAB : T.DensityMatrix
  spinFlippedPairAC : T.DensityMatrix
  selectedDecomposition : T.Decomposition
  selectedRegime : T.Regime
  tangleDefinitionFormulaABReadout :
    TangleDefinitionFormulaReadout T.DensityMatrix
  tangleDefinitionFormulaACReadout :
    TangleDefinitionFormulaReadout T.DensityMatrix
  spinFlipTraceFormulaReadout :
    SpinFlipTraceFormulaReadout T.State T.DensityMatrix
  residualTangleFormulaReadout : ResidualTangleFormulaReadout T.State

  tangleAB : T.State → Real
  tangleAC : T.State → Real
  tangleBC : T.State → Real
  tangleAWithBC : T.State → Real
  tangleBWithCA : T.State → Real
  mixedCompositeTangle : T.State → Real
  residualTangle : T.State → Real
  residualPolynomialValue : T.State → Real
  entanglementOfFormationAB : T.State → Real
  entanglementOfFormationAC : T.State → Real
  entanglementOfFormationAWithBC : T.State → Real
  traceSpinFlipAB : T.State → Real
  traceSpinFlipAC : T.State → Real
  determinantA : T.State → Real

  threeQubitSystem : T.System → Prop
  pureStateOf : T.State → T.System → Prop
  mixedStateOf : T.State → T.System → Prop
  binarySubsystem : T.Qubit → T.System → Prop
  pairDensityMatrixOf :
    T.DensityMatrix → T.Qubit → T.Qubit → T.State → Prop
  pairStateSeparableAt :
    T.DensityMatrix → T.Qubit → T.Qubit → T.Regime → Prop
  pairStateClassicallyCorrelatedAt :
    T.DensityMatrix → T.Qubit → T.Qubit → T.Regime → Prop
  pairStatePureAt : T.DensityMatrix → T.Regime → Prop
  pairStateTangleAt : T.DensityMatrix → Real
  pairFirstMarginalEntropyAt : T.DensityMatrix → Real
  spinFlipDefinedFor : T.DensityMatrix → Prop
  tangleDefinedFor : T.DensityMatrix → Prop
  tangleMeasuresPairEntanglementIn : T.Regime → Prop
  zeroTangleMeansUnentangled : T.Regime → Prop
  unitTangleMeansCompletelyEntangled : T.Regime → Prop
  entanglementOfFormationMonotoneInTangle : T.Regime → Prop

  optimalPureStateDecomposition :
    T.Decomposition → T.State → Prop
  convexTangleOnPairStates : T.Regime → Prop
  residualTangleIsThreeWayEntanglement : T.State → Prop
  alternativeMeasureCannotStrengthenTangleBound : T.Regime → Prop
  arbitraryNQubitMonogamyConjecture : T.Regime → Prop

namespace DistributedEntanglementFramework

variable {T : CKWTypes}

def OpeningScope (framework : DistributedEntanglementFramework T) : Prop :=
  framework.threeQubitSystem framework.selectedSystem ∧
    framework.qubitA ≠ framework.qubitB ∧
      framework.qubitA ≠ framework.qubitC ∧
        framework.qubitB ≠ framework.qubitC ∧
          framework.binarySubsystem framework.qubitA framework.selectedSystem ∧
            framework.binarySubsystem framework.qubitB framework.selectedSystem ∧
              framework.binarySubsystem framework.qubitC framework.selectedSystem ∧
                framework.tangleMeasuresPairEntanglementIn
                  framework.selectedRegime

/--
Equations (1)-(2) are tied to both selected reduced pair matrices and their
selected spin-flipped partners.  The same generic two-qubit definition is
instantiated separately for AB and AC rather than being hidden behind a
single name.
-/
def TangleDefinitionFormulaAt
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.tangleDefinitionFormulaABReadout.pairDensityMatrix =
      framework.pairAB /\
    framework.tangleDefinitionFormulaABReadout.spinFlippedDensityMatrix =
        framework.spinFlippedPairAB /\
      framework.tangleDefinitionFormulaABReadout.tangleValue =
          framework.tangleAB framework.selectedPureState /\
        framework.tangleDefinitionFormulaABReadout.SourceFormulaAt /\
          framework.tangleDefinitionFormulaACReadout.pairDensityMatrix =
              framework.pairAC /\
            framework.tangleDefinitionFormulaACReadout.spinFlippedDensityMatrix =
                framework.spinFlippedPairAC /\
              framework.tangleDefinitionFormulaACReadout.tangleValue =
                  framework.tangleAC framework.selectedPureState /\
                framework.tangleDefinitionFormulaACReadout.SourceFormulaAt

def TangleDefinitionCalculation
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.pairDensityMatrixOf
      framework.pairAB framework.qubitA framework.qubitB
        framework.selectedPureState ∧
    framework.pairDensityMatrixOf
        framework.pairAC framework.qubitA framework.qubitC
          framework.selectedPureState ∧
      framework.spinFlipDefinedFor framework.pairAB ∧
        framework.spinFlipDefinedFor framework.pairAC ∧
          framework.tangleDefinedFor framework.pairAB ∧
            framework.tangleDefinedFor framework.pairAC ∧
              framework.zeroTangleMeansUnentangled
                  framework.selectedRegime ∧
                framework.unitTangleMeansCompletelyEntangled
                    framework.selectedRegime ∧
                  framework.entanglementOfFormationMonotoneInTangle
                    framework.selectedRegime ∧
                    framework.TangleDefinitionFormulaAt

theorem tangle_definition_calculation_retains_equations_one_and_two
    (framework : DistributedEntanglementFramework T)
    (calculation : framework.TangleDefinitionCalculation) :
    framework.TangleDefinitionFormulaAt := by
  unfold TangleDefinitionCalculation at calculation
  rcases calculation with ⟨_pairAB, _pairAC, _spinAB, _spinAC,
    _tangleAB, _tangleAC, _zero, _unit, _monotone, formula⟩
  exact formula

theorem tangle_definition_calculation_retains_both_matrix_spectra
    (framework : DistributedEntanglementFramework T)
    (calculation : framework.TangleDefinitionCalculation) :
    framework.tangleDefinitionFormulaABReadout.MatrixDomainAt /\
      framework.tangleDefinitionFormulaACReadout.MatrixDomainAt := by
  obtain ⟨_, _, _, sourceAB, _, _, _, sourceAC⟩ :=
    framework.tangle_definition_calculation_retains_equations_one_and_two calculation
  exact ⟨TangleDefinitionFormulaReadout.source_formula_retains_actual_matrix_domain _ sourceAB,
    TangleDefinitionFormulaReadout.source_formula_retains_actual_matrix_domain _ sourceAC⟩

theorem tangle_definition_formulas_give_nonnegative_selected_pair_tangles
    (framework : DistributedEntanglementFramework T)
    (formula : framework.TangleDefinitionFormulaAt) :
    0 <= framework.tangleAB framework.selectedPureState /\
      0 <= framework.tangleAC framework.selectedPureState := by
  unfold TangleDefinitionFormulaAt at formula
  rcases formula with ⟨_pairAB, _spinAB, tangleAB, sourceAB,
    _pairAC, _spinAC, tangleAC, sourceAC⟩
  unfold TangleDefinitionFormulaReadout.SourceFormulaAt at sourceAB
  unfold TangleDefinitionFormulaReadout.SourceFormulaAt at sourceAC
  rcases sourceAB with ⟨_domainAB, _sigmaYAB, _tensorAB,
    _equationOneAB, equationTwoAB⟩
  rcases sourceAC with ⟨_domainAC, _sigmaYAC, _tensorAC,
    _equationOneAC, equationTwoAC⟩
  have nonnegativeAB :=
    framework.tangleDefinitionFormulaABReadout
      |>.equation_two_gives_nonnegative_tangle equationTwoAB
  have nonnegativeAC :=
    framework.tangleDefinitionFormulaACReadout
      |>.equation_two_gives_nonnegative_tangle equationTwoAC
  rw [← tangleAB, ← tangleAC]
  exact ⟨nonnegativeAB, nonnegativeAC⟩

def PureStateSelection
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.pureStateOf
    framework.selectedPureState framework.selectedSystem

def PureThreeQubitSetup
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.OpeningScope ∧
    framework.PureStateSelection ∧
      framework.TangleDefinitionCalculation

theorem opening_scope_pure_state_and_tangle_definition_establish_pure_setup
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure : framework.PureStateSelection)
    (definition : framework.TangleDefinitionCalculation) :
    framework.PureThreeQubitSetup :=
  ⟨opening, pure, definition⟩

/--
The equations-(3)-(10) readout is tied to the exact selected pure state,
reduced pair matrices, tangles, spin-flip traces, and reduced-A determinant.
This prevents a merely named spectral calculation from being swapped into the
paper route.
-/
def SpinFlipTraceFormulaAt
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.spinFlipTraceFormulaReadout.pureState =
      framework.selectedPureState /\
    framework.spinFlipTraceFormulaReadout.pairAB = framework.pairAB /\
      framework.spinFlipTraceFormulaReadout.pairAC = framework.pairAC /\
        framework.spinFlipTraceFormulaReadout.tangleABValue =
            framework.tangleAB framework.selectedPureState /\
          framework.spinFlipTraceFormulaReadout.tangleACValue =
              framework.tangleAC framework.selectedPureState /\
            framework.spinFlipTraceFormulaReadout.traceSpinFlipABValue =
                framework.traceSpinFlipAB framework.selectedPureState /\
              framework.spinFlipTraceFormulaReadout.traceSpinFlipACValue =
                  framework.traceSpinFlipAC framework.selectedPureState /\
                framework.spinFlipTraceFormulaReadout.determinantAValue =
                    framework.determinantA framework.selectedPureState /\
                  framework.spinFlipTraceFormulaReadout.SourceFormulaAt

/--
Equation (3) and its `AC` analogue.  The eigenvalue calculation is imported
through precisely the two upper bounds it supplies.
-/
def PairTraceBoundCalculation
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.tangleAB framework.selectedPureState ≤
      framework.traceSpinFlipAB framework.selectedPureState ∧
    framework.tangleAC framework.selectedPureState ≤
      framework.traceSpinFlipAC framework.selectedPureState

/-- Equations (7)-(10), retained as their exact summed output. -/
def TraceDeterminantIdentityCalculation
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.traceSpinFlipAB framework.selectedPureState +
      framework.traceSpinFlipAC framework.selectedPureState =
    4 * framework.determinantA framework.selectedPureState

theorem spin_flip_trace_formula_establishes_pair_trace_bounds
    (framework : DistributedEntanglementFramework T)
    (formula : framework.SpinFlipTraceFormulaAt) :
    framework.PairTraceBoundCalculation := by
  unfold SpinFlipTraceFormulaAt at formula
  rcases formula with ⟨_pure, _pairAB, _pairAC, tangleAB, tangleAC,
    traceAB, traceAC, _determinantA, source⟩
  unfold SpinFlipTraceFormulaReadout.SourceFormulaAt at source
  rcases source with ⟨domain, _epsilon, equationThreeAB,
    equationThreeAC, _equationFive, _equationSix, _equationSeven,
    _unitTrace, _equationNine⟩
  have bounds :=
    framework.spinFlipTraceFormulaReadout
      |>.equation_three_formulas_give_pair_trace_bounds
        domain equationThreeAB equationThreeAC
  unfold PairTraceBoundCalculation
  rw [← tangleAB, ← tangleAC, ← traceAB, ← traceAC]
  exact bounds

theorem spin_flip_trace_formula_establishes_trace_determinant_identity
    (framework : DistributedEntanglementFramework T)
    (formula : framework.SpinFlipTraceFormulaAt) :
    framework.TraceDeterminantIdentityCalculation := by
  unfold SpinFlipTraceFormulaAt at formula
  rcases formula with ⟨_pure, _pairAB, _pairAC, _tangleAB, _tangleAC,
    traceAB, traceAC, determinantA, source⟩
  unfold SpinFlipTraceFormulaReadout.SourceFormulaAt at source
  rcases source with ⟨_domain, _epsilon, _equationThreeAB,
    _equationThreeAC, _equationFive, _equationSix, equationSeven,
    unitTrace, equationNine⟩
  have equationEight :=
    framework.spinFlipTraceFormulaReadout
      |>.equation_seven_and_unit_trace_give_equation_eight
        equationSeven unitTrace
  have equationTen :=
    framework.spinFlipTraceFormulaReadout
      |>.equations_eight_and_nine_give_equation_ten
        equationEight equationNine
  unfold TraceDeterminantIdentityCalculation
  rw [← traceAB, ← traceAC, ← determinantA]
  exact equationTen

/-- The interpretation `tau_A(BC) = 4 det rho_A`. -/
def CompositeTangleIdentification
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.tangleAWithBC framework.selectedPureState =
    4 * framework.determinantA framework.selectedPureState

def PureMonogamyBound
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.tangleAB framework.selectedPureState +
      framework.tangleAC framework.selectedPureState ≤
    framework.tangleAWithBC framework.selectedPureState

/-- Exact selected-state saturation used to reach the shared exclusion case. -/
def SelectedFirstPairSaturationCalculation
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.tangleAWithBC framework.selectedPureState =
    framework.tangleAB framework.selectedPureState

/--
Raw source premises from the original author TeX, lines 149-317 and the
saturating-family discussion at lines 378-395. The typed equations-(3)-(10)
spin-flip readout, composite-tangle identification, and selected saturation
remain separate; no monogamy, shared route, or exclusion endpoint is stored.
-/
def CoffmanKunduWoottersTripartiteSharingDerivationObtains
    (framework : DistributedEntanglementFramework T) :
    CoffmanKunduWoottersTripartiteSharingDerivation → Prop
  | .spinFlipTraceDeterminantCompositeTangleAndSelectedPairSaturation =>
      framework.PureThreeQubitSetup ∧
        framework.SpinFlipTraceFormulaAt ∧
          framework.CompositeTangleIdentification ∧
            framework.SelectedFirstPairSaturationCalculation

theorem pure_three_qubit_tangle_is_monogamous
    (framework : DistributedEntanglementFramework T)
    (pairBounds : framework.PairTraceBoundCalculation)
    (traceIdentity : framework.TraceDeterminantIdentityCalculation)
    (composite : framework.CompositeTangleIdentification) :
    framework.PureMonogamyBound := by
  unfold PairTraceBoundCalculation at pairBounds
  unfold TraceDeterminantIdentityCalculation at traceIdentity
  unfold CompositeTangleIdentification at composite
  unfold PureMonogamyBound
  linarith

/--
The mixed-state extension uses an optimal pure-state decomposition and
convexity.  The decomposition mathematics is not reproved locally.
-/
def MixedStateAveragingCalculation
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.mixedStateOf
      framework.selectedMixedState framework.selectedSystem ∧
    framework.optimalPureStateDecomposition
        framework.selectedDecomposition framework.selectedMixedState ∧
      framework.convexTangleOnPairStates framework.selectedRegime ∧
        framework.tangleAB framework.selectedMixedState +
            framework.tangleAC framework.selectedMixedState ≤
          framework.mixedCompositeTangle framework.selectedMixedState

def MixedMonogamyBound
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.tangleAB framework.selectedMixedState +
      framework.tangleAC framework.selectedMixedState ≤
    framework.mixedCompositeTangle framework.selectedMixedState

theorem optimal_decomposition_and_convexity_give_mixed_monogamy
    (framework : DistributedEntanglementFramework T)
    (calculation : framework.MixedStateAveragingCalculation) :
    framework.MixedMonogamyBound :=
  calculation.2.2.2

/--
Equation (15) supplies a family saturating the pure-state inequality.  The
calculation is represented at the selected saturating state.
-/
def SaturatingFamilyCalculation
    (framework : DistributedEntanglementFramework T) : Prop :=
  ∀ first second,
    0 ≤ first →
      0 ≤ second →
        first + second ≤ 1 →
          ∃ state,
            framework.pureStateOf state framework.selectedSystem ∧
              framework.tangleAB state = first ∧
                framework.tangleAC state = second ∧
                  framework.tangleAWithBC state = first + second

def PureMonogamyBoundIsSharp
    (framework : DistributedEntanglementFramework T) : Prop :=
  ∀ first second,
    0 ≤ first →
      0 ≤ second →
        first + second ≤ 1 →
          ∃ state,
            framework.pureStateOf state framework.selectedSystem ∧
              framework.tangleAB state = first ∧
                framework.tangleAC state = second ∧
                  framework.tangleAWithBC state = first + second

theorem saturating_family_establishes_sharpness
    (framework : DistributedEntanglementFramework T)
    (calculation : framework.SaturatingFamilyCalculation) :
    framework.PureMonogamyBoundIsSharp :=
  calculation

def AlternativeMeasureAssessment
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.PureMonogamyBoundIsSharp →
    framework.alternativeMeasureCannotStrengthenTangleBound
      framework.selectedRegime

def AlternativeMeasureResult
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.alternativeMeasureCannotStrengthenTangleBound
    framework.selectedRegime

theorem sharpness_and_alternative_measure_assessment_establish_result
    (framework : DistributedEntanglementFramework T)
    (sharpness : framework.PureMonogamyBoundIsSharp)
    (assessment : framework.AlternativeMeasureAssessment) :
    framework.AlternativeMeasureResult :=
  assessment sharpness

def EntanglementOfFormationCounterexample
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.entanglementOfFormationAB framework.wState = 601 / 1000 ∧
    framework.entanglementOfFormationAC framework.wState = 601 / 1000 ∧
      framework.entanglementOfFormationAWithBC framework.wState = 1

theorem entanglement_of_formation_does_not_obey_the_tangle_sum_bound
    (framework : DistributedEntanglementFramework T)
    (calculation : framework.EntanglementOfFormationCounterexample) :
    framework.entanglementOfFormationAWithBC framework.wState <
      framework.entanglementOfFormationAB framework.wState +
        framework.entanglementOfFormationAC framework.wState := by
  rcases calculation with ⟨ab, ac, total⟩
  rw [ab, ac, total]
  norm_num

def ResidualTangleDefinition
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.residualTangle framework.selectedPureState =
    framework.tangleAWithBC framework.selectedPureState -
      framework.tangleAB framework.selectedPureState -
        framework.tangleAC framework.selectedPureState

/--
The selected residual readout uses the very same eight state amplitudes and
two nonzero pair-product eigenvalues as the earlier spin-flip calculation.
Its four diagonal, six planar, and two tetrahedral monomials are retained
literally; only the restricted spectral/determinant identity is imported.
-/
def ResidualCoefficientFormulaAt
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.residualTangleFormulaReadout.pureState =
      framework.selectedPureState ∧
    (∀ first second third,
      framework.residualTangleFormulaReadout.coefficientValueAt
          first second third =
        framework.spinFlipTraceFormulaReadout.coefficientValueAt
          first second third) ∧
      framework.residualTangleFormulaReadout.restrictedABEigenvalueProduct =
          framework.spinFlipTraceFormulaReadout.lambdaABFirst *
            framework.spinFlipTraceFormulaReadout.lambdaABSecond ∧
        framework.residualTangleFormulaReadout.restrictedACEigenvalueProduct =
            framework.spinFlipTraceFormulaReadout.lambdaACFirst *
              framework.spinFlipTraceFormulaReadout.lambdaACSecond ∧
          framework.residualTangleFormulaReadout.residualTangleValue =
              framework.residualPolynomialValue framework.selectedPureState ∧
            framework.residualTangleFormulaReadout.SourceFormulaAt

theorem residual_coefficient_formula_retains_all_printed_source_equations
    (framework : DistributedEntanglementFramework T)
    (formula : framework.ResidualCoefficientFormulaAt) :
    framework.residualTangleFormulaReadout.DiagonalCoefficientFormulaAt ∧
      framework.residualTangleFormulaReadout.PlanarCoefficientFormulaAt ∧
        framework.residualTangleFormulaReadout.TetrahedralCoefficientFormulaAt ∧
          framework.residualTangleFormulaReadout.PrintedResidualFormulaAt ∧
            framework.residualPolynomialValue framework.selectedPureState =
                4 *
                  framework.residualTangleFormulaReadout.coefficientVector.residualPolynomialMagnitude ∧
              0 ≤ framework.residualPolynomialValue
                framework.selectedPureState := by
  obtain ⟨_, _, _, _, selectedValue, source⟩ := formula
  obtain ⟨nonnegative, printed⟩ :=
    framework.residualTangleFormulaReadout
      |>.source_formula_gives_nonnegative_printed_residual source
  refine ⟨source.1, source.2.1, source.2.2.1, printed, ?_, ?_⟩
  · unfold ResidualTangleFormulaReadout.PrintedResidualFormulaAt at printed
    rw [← selectedValue]
    exact printed
  · rw [← selectedValue]
    exact nonnegative

def residualTanglePermutationInvariant
    (framework : DistributedEntanglementFramework T)
    (state : T.State) : Prop :=
  state = framework.selectedPureState ∧
    framework.residualTangle state =
        4 *
          framework.residualTangleFormulaReadout.coefficientVector.residualPolynomialMagnitude ∧
      framework.residualTangle state =
          4 *
            framework.residualTangleFormulaReadout.coefficientVector.swapFirstSecond.residualPolynomialMagnitude ∧
        framework.residualTangle state =
          4 *
            framework.residualTangleFormulaReadout.coefficientVector.swapSecondThird.residualPolynomialMagnitude

/- The spectral calculation is imported; its explicit source formula is not. -/
def ResidualPolynomialCalculation
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.ResidualCoefficientFormulaAt ∧
    framework.residualTangle framework.selectedPureState =
      framework.residualPolynomialValue framework.selectedPureState

theorem residual_calculation_retains_printed_polynomial_and_qubit_symmetry
    (framework : DistributedEntanglementFramework T)
    (calculation : framework.ResidualPolynomialCalculation) :
    framework.residualTangle framework.selectedPureState =
          4 *
            framework.residualTangleFormulaReadout.coefficientVector.residualPolynomialMagnitude ∧
      framework.residualTangleFormulaReadout.coefficientVector.swapFirstSecond.residualPolynomial =
          framework.residualTangleFormulaReadout.coefficientVector.residualPolynomial ∧
        framework.residualTangleFormulaReadout.coefficientVector.swapSecondThird.residualPolynomial =
            framework.residualTangleFormulaReadout.coefficientVector.residualPolynomial ∧
          0 ≤ framework.residualTangle framework.selectedPureState := by
  obtain ⟨formula, residual⟩ := calculation
  obtain ⟨_, _, _, _, printed, nonnegative⟩ :=
    framework.residual_coefficient_formula_retains_all_printed_source_equations
      formula
  obtain ⟨first, second⟩ :=
    framework.residualTangleFormulaReadout.coefficientVector
      |>.printed_residual_polynomial_is_permutation_invariant
  refine ⟨residual.trans printed, first, second, ?_⟩
  rwa [residual]

theorem residual_calculation_establishes_permutation_invariance
    (framework : DistributedEntanglementFramework T)
    (calculation : framework.ResidualPolynomialCalculation) :
    framework.residualTanglePermutationInvariant
      framework.selectedPureState := by
  obtain ⟨printed, _, _, _⟩ :=
    framework.residual_calculation_retains_printed_polynomial_and_qubit_symmetry
      calculation
  obtain ⟨first, second⟩ :=
    framework.residualTangleFormulaReadout.coefficientVector
      |>.printed_residual_magnitude_is_permutation_invariant
  refine ⟨rfl, printed, ?_, ?_⟩
  · rw [first]
    exact printed
  · rw [second]
    exact printed

def ThreeWayTangleInterpretation
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.residualTanglePermutationInvariant
      framework.selectedPureState →
    framework.residualTangleIsThreeWayEntanglement
      framework.selectedPureState

def ResidualTangleDecompositionEquation
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.tangleAWithBC framework.selectedPureState =
      framework.tangleAB framework.selectedPureState +
        framework.tangleAC framework.selectedPureState +
          framework.residualTangle framework.selectedPureState ∧
    framework.residualTanglePermutationInvariant
      framework.selectedPureState

def ThreeWayTangleDecomposition
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.tangleAWithBC framework.selectedPureState =
      framework.tangleAB framework.selectedPureState +
        framework.tangleAC framework.selectedPureState +
          framework.residualTangle framework.selectedPureState ∧
    framework.residualTanglePermutationInvariant
        framework.selectedPureState ∧
      framework.residualTangleIsThreeWayEntanglement
        framework.selectedPureState

theorem residual_calculation_gives_permutation_invariant_decomposition
    (framework : DistributedEntanglementFramework T)
    (definition : framework.ResidualTangleDefinition)
    (calculation : framework.ResidualPolynomialCalculation) :
    framework.ResidualTangleDecompositionEquation := by
  have invariant :=
    framework.residual_calculation_establishes_permutation_invariance
      calculation
  unfold ResidualTangleDefinition at definition
  unfold ResidualPolynomialCalculation at calculation
  unfold ResidualTangleDecompositionEquation
  rcases calculation with ⟨_, polynomial⟩
  constructor
  · linarith
  · exact invariant

theorem invariant_residual_is_interpreted_as_three_way_tangle
    (framework : DistributedEntanglementFramework T)
    (equation : framework.ResidualTangleDecompositionEquation)
    (interpretation : framework.ThreeWayTangleInterpretation) :
    framework.ThreeWayTangleDecomposition := by
  unfold ResidualTangleDecompositionEquation at equation
  unfold ThreeWayTangleInterpretation at interpretation
  unfold ThreeWayTangleDecomposition
  exact ⟨equation.1, equation.2, interpretation equation.2⟩

def GHZExampleCalculation
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.pureStateOf framework.ghzState framework.selectedSystem ∧
    framework.tangleAWithBC framework.ghzState = 1 ∧
      framework.tangleAB framework.ghzState = 0 ∧
        framework.tangleAC framework.ghzState = 0 ∧
          framework.residualTangle framework.ghzState = 1

def WFamilyExampleCalculation
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.pureStateOf framework.wState framework.selectedSystem ∧
    framework.tangleAB framework.wState +
        framework.tangleAC framework.wState =
      framework.tangleAWithBC framework.wState ∧
      framework.residualTangle framework.wState = 0

def GeneralizationScope
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.PureMonogamyBound ∧
    framework.MixedMonogamyBound ∧
      framework.arbitraryNQubitMonogamyConjecture framework.selectedRegime

theorem proved_three_qubit_results_do_not_promote_the_n_qubit_conjecture
    (framework : DistributedEntanglementFramework T)
    (pure : framework.PureMonogamyBound)
    (mixed : framework.MixedMonogamyBound)
    (conjecture :
      framework.arbitraryNQubitMonogamyConjecture framework.selectedRegime) :
    framework.GeneralizationScope :=
  ⟨pure, mixed, conjecture⟩

/-- The selected density-matrix tangle must equal the paper's `AB` readout. -/
def SelectedABTangleReadoutAt
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.pairStateTangleAt framework.pairAB =
    framework.tangleAB framework.selectedPureState

/--
Zero-tangle interpretation is an explicit physical/mathematical bridge, not
a definition of separability or a consequence of naming the witness.
-/
def SelectedABSeparabilityTangleBridgeAt
    (framework : DistributedEntanglementFramework T) : Prop :=
  framework.zeroTangleMeansUnentangled framework.selectedRegime ∧
    (framework.pairStateSeparableAt framework.pairAB
        framework.qubitA framework.qubitB framework.selectedRegime ->
      framework.pairStateTangleAt framework.pairAB = 0)

/--
Raw source premises for the selected AB witness route. The tangle definition,
selected readout, positivity, and separability bridge remain paper-local; no
shared route or entanglement endpoint is stored.
-/
def CoffmanKunduWoottersBipartiteEntanglementDerivationObtains
    (framework : DistributedEntanglementFramework T) :
    CoffmanKunduWoottersBipartiteEntanglementDerivation -> Prop
  | .selectedABSpinFlipTangleWitness =>
      framework.OpeningScope ∧
        framework.PureStateSelection ∧
          framework.TangleDefinitionCalculation ∧
            framework.SelectedABTangleReadoutAt ∧
              0 < framework.tangleAB framework.selectedPureState ∧
                framework.SelectedABSeparabilityTangleBridgeAt

/-- CKW's selected joint state is the reduced `AB` density matrix. -/
def toBipartiteEntanglementContext
    (framework : DistributedEntanglementFramework T) :
    BipartiteEntanglementContext
      T.State T.State T.DensityMatrix T.Qubit T.Regime where
  selectedDescription := framework.selectedPureState
  selectedParentState := framework.selectedPureState
  selectedJointState := framework.pairAB
  selectedFirstSubsystem := framework.qubitA
  selectedSecondSubsystem := framework.qubitB
  selectedRegime := framework.selectedRegime
  validity :=
    { validAt := fun description regime =>
        description = framework.selectedPureState ∧
          regime = framework.selectedRegime }
  parentStatePreparedAt := fun parent description regime =>
    parent = description ∧
      framework.pureStateOf parent framework.selectedSystem ∧
        regime = framework.selectedRegime
  jointStateReducedFromAt := fun joint parent first second regime =>
    framework.pairDensityMatrixOf joint first second parent ∧
      regime = framework.selectedRegime
  separableAt := framework.pairStateSeparableAt
  classicallyCorrelatedAt := framework.pairStateClassicallyCorrelatedAt
  jointStatePureAt := framework.pairStatePureAt
  witnessCalibrationAt := fun _ _ _ regime =>
    framework.zeroTangleMeansUnentangled regime
  witnessValue := framework.pairStateTangleAt
  firstMarginalEntropy := framework.pairFirstMarginalEntropyAt

def sharedBipartiteEntanglementModel
    (framework : DistributedEntanglementFramework T) :
    BipartiteEntanglementModel
      T.State T.State T.DensityMatrix T.Qubit T.Regime :=
  framework.toBipartiteEntanglementContext.selectedModel

theorem bipartite_entanglement_model_retains_ckw_pair_semantics
    (framework : DistributedEntanglementFramework T) :
    framework.toBipartiteEntanglementContext
      |>.SelectedBipartiteEntanglementSemanticsAt
        framework.sharedBipartiteEntanglementModel :=
  rfl

theorem pure_three_qubit_reduction_realizes_shared_bipartite_setup
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure : framework.PureStateSelection)
    (definition : framework.TangleDefinitionCalculation) :
    framework.sharedBipartiteEntanglementModel.SelectedBipartiteSetupAt := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, pure, rfl⟩,
    opening.2.1, ⟨definition.1, rfl⟩⟩

theorem selected_pair_tangle_positive_realizes_shared_entanglement_witness
    (framework : DistributedEntanglementFramework T)
    (identification : framework.SelectedABTangleReadoutAt)
    (positive : 0 < framework.tangleAB framework.selectedPureState) :
    framework.sharedBipartiteEntanglementModel
      |>.PositiveEntanglementWitnessAt := by
  change 0 < framework.pairStateTangleAt framework.pairAB
  rw [identification]
  exact positive

theorem selected_pair_separability_bridge_realizes_shared_witness_bound
    (framework : DistributedEntanglementFramework T)
    (bridge : framework.SelectedABSeparabilityTangleBridgeAt) :
    framework.sharedBipartiteEntanglementModel
      |>.SeparableWitnessUpperBoundAt := by
  constructor
  · exact bridge.1
  · intro separable
    change framework.pairStateSeparableAt framework.pairAB
      framework.qubitA framework.qubitB framework.selectedRegime at separable
    change framework.pairStateTangleAt framework.pairAB <= 0
    rw [bridge.2 separable]

theorem selected_pair_tangle_establishes_shared_bipartite_entanglement
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure : framework.PureStateSelection)
    (definition : framework.TangleDefinitionCalculation)
    (identification : framework.SelectedABTangleReadoutAt)
    (positive : 0 < framework.tangleAB framework.selectedPureState)
    (bridge : framework.SelectedABSeparabilityTangleBridgeAt) :
    framework.toBipartiteEntanglementContext
      |>.EstablishedBipartiteEntanglementAt
        framework.sharedBipartiteEntanglementModel := by
  apply
    BipartiteEntanglementContext.applicable_witness_route_establishes_bipartite_entanglement
      framework.toBipartiteEntanglementContext
  exact ⟨framework.bipartite_entanglement_model_retains_ckw_pair_semantics,
    framework.pure_three_qubit_reduction_realizes_shared_bipartite_setup
      opening pure definition,
    framework.selected_pair_tangle_positive_realizes_shared_entanglement_witness
      identification positive,
    framework.selected_pair_separability_bridge_realizes_shared_witness_bound
      bridge⟩

/--
The selected AB spin-flip/tangle route gives a source-sensitive explanation of
the prepared nonseparable pair without importing CKW's later tripartite
sharing calculation.
-/
theorem
    selected_pair_tangle_realizes_source_structural_bipartite_entanglement_explanation
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure : framework.PureStateSelection)
    (definition : framework.TangleDefinitionCalculation)
    (identification : framework.SelectedABTangleReadoutAt)
    (positive : 0 < framework.tangleAB framework.selectedPureState)
    (bridge : framework.SelectedABSeparabilityTangleBridgeAt) :
    framework.toBipartiteEntanglementContext
      |>.SourceStructuralBipartiteEntanglementExplanationAt
        framework.sharedBipartiteEntanglementModel
          .selectedABSpinFlipTangleWitness
            framework.CoffmanKunduWoottersBipartiteEntanglementDerivationObtains := by
  have sourceRealized :
      framework.CoffmanKunduWoottersBipartiteEntanglementDerivationObtains
        .selectedABSpinFlipTangleWitness :=
    ⟨opening, pure, definition, identification, positive, bridge⟩
  exact
    framework.toBipartiteEntanglementContext
      |>.source_derivation_and_applicable_witness_route_realize_source_structural_bipartite_entanglement_explanation
        .selectedABSpinFlipTangleWitness
        framework.CoffmanKunduWoottersBipartiteEntanglementDerivationObtains
        sourceRealized
        ⟨framework.bipartite_entanglement_model_retains_ckw_pair_semantics,
          framework.pure_three_qubit_reduction_realizes_shared_bipartite_setup
            opening pure definition,
          framework.selected_pair_tangle_positive_realizes_shared_entanglement_witness
            identification positive,
          framework.selected_pair_separability_bridge_realizes_shared_witness_bound
            bridge⟩

theorem selected_pair_tangle_exhibits_nonvacuous_bipartite_entanglement
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure : framework.PureStateSelection)
    (definition : framework.TangleDefinitionCalculation)
    (identification : framework.SelectedABTangleReadoutAt)
    (positive : 0 < framework.tangleAB framework.selectedPureState)
    (bridge : framework.SelectedABSeparabilityTangleBridgeAt) :
    framework.sharedBipartiteEntanglementModel
      |>.NonvacuousBipartiteEntanglementAt :=
  framework.toBipartiteEntanglementContext
    |>.established_entanglement_exhibits_nonvacuous_bipartite_state
      (framework.selected_pair_tangle_establishes_shared_bipartite_entanglement
        opening pure definition identification positive bridge)

/-- CKW's physical tangle result also instantiates the quantum paradigm. -/
def selectedPairQuantumNonseparabilityContext
    (framework : DistributedEntanglementFramework T) :
    QuantumNonseparabilityContext
      T.State T.State T.DensityMatrix T.Qubit T.Regime :=
  framework.sharedBipartiteEntanglementModel.quantumNonseparabilityContext

theorem selected_pair_entanglement_realizes_paradigm_nonseparability
    (framework : DistributedEntanglementFramework T)
    (established :
      framework.toBipartiteEntanglementContext
        |>.EstablishedBipartiteEntanglementAt
          framework.sharedBipartiteEntanglementModel) :
    framework.selectedPairQuantumNonseparabilityContext
      |>.NonseparableCompositeAt
        framework.selectedPureState framework.selectedPureState
          framework.pairAB framework.qubitA framework.qubitB
            framework.selectedRegime := by
  exact framework.sharedBipartiteEntanglementModel
    |>.entangled_state_realizes_paradigm_quantum_nonseparability
      (framework.toBipartiteEntanglementContext
        |>.established_entanglement_exposes_prepared_reduced_nonseparable_state
          established).2.2

theorem positive_pair_tangle_realizes_paradigm_quantum_nonseparability
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure : framework.PureStateSelection)
    (definition : framework.TangleDefinitionCalculation)
    (identification : framework.SelectedABTangleReadoutAt)
    (positive : 0 < framework.tangleAB framework.selectedPureState)
    (bridge : framework.SelectedABSeparabilityTangleBridgeAt) :
    framework.selectedPairQuantumNonseparabilityContext
      |>.NonseparableCompositeAt
        framework.selectedPureState framework.selectedPureState
          framework.pairAB framework.qubitA framework.qubitB
            framework.selectedRegime :=
  framework.selected_pair_entanglement_realizes_paradigm_nonseparability
    (framework.selected_pair_tangle_establishes_shared_bipartite_entanglement
      opening pure definition identification positive bridge)

def toBipartiteEntanglementInterpretation
    (framework : DistributedEntanglementFramework T) :
    BipartiteEntanglementInterpretation
      T.Theory T.System T.State T.State T.DensityMatrix T.Qubit T.Regime where
  theoryUsesEntanglementModel := fun theory model =>
    theory = framework.selectedTheory ∧
      model = framework.sharedBipartiteEntanglementModel
  entanglementModelRepresentsWorld := fun model world =>
    world = framework.selectedSystem ∧
      model = framework.sharedBipartiteEntanglementModel ∧
        framework.pureStateOf model.parentState world
  theoryClaim := fun theory model claim =>
    theory = framework.selectedTheory ∧
      framework.toBipartiteEntanglementContext.BipartiteEntanglementClaimHoldsAt
        model claim
  physicalClaim := fun world model claim =>
    world = framework.selectedSystem ∧
      framework.toBipartiteEntanglementContext.BipartiteEntanglementClaimHoldsAt
        model claim

theorem selected_pair_model_inputs_establish_bipartite_theory_model_grounding
    (framework : DistributedEntanglementFramework T)
    (pure : framework.PureStateSelection) :
    framework.toBipartiteEntanglementContext.TheoryModelGroundingAt
      framework.toBipartiteEntanglementInterpretation
        framework.selectedTheory framework.selectedSystem
          framework.sharedBipartiteEntanglementModel := by
  apply
    BipartiteEntanglementContext.entanglement_model_inputs_establish_theory_model_grounding
      framework.toBipartiteEntanglementContext
      framework.toBipartiteEntanglementInterpretation
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, pure⟩
  · intro claim holds
    exact ⟨rfl, holds⟩
  · intro claim holds
    exact ⟨rfl, holds⟩

theorem positive_pair_tangle_establishes_grounded_bipartite_entanglement
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure : framework.PureStateSelection)
    (definition : framework.TangleDefinitionCalculation)
    (identification : framework.SelectedABTangleReadoutAt)
    (positive : 0 < framework.tangleAB framework.selectedPureState)
    (bridge : framework.SelectedABSeparabilityTangleBridgeAt) :
    framework.toBipartiteEntanglementContext
      |>.TheoryModelGroundedBipartiteEntanglementAt
        framework.toBipartiteEntanglementInterpretation
          framework.selectedTheory framework.selectedSystem
            framework.sharedBipartiteEntanglementModel := by
  exact ⟨framework.selected_pair_tangle_establishes_shared_bipartite_entanglement
      opening pure definition identification positive bridge,
    framework.selected_pair_model_inputs_establish_bipartite_theory_model_grounding
      pure⟩

theorem grounded_ckw_pair_entanglement_transfers_every_shared_claim
    (framework : DistributedEntanglementFramework T)
    (grounded :
      framework.toBipartiteEntanglementContext
        |>.TheoryModelGroundedBipartiteEntanglementAt
          framework.toBipartiteEntanglementInterpretation
            framework.selectedTheory framework.selectedSystem
              framework.sharedBipartiteEntanglementModel) :
    forall claim,
      (framework.toBipartiteEntanglementContext.toTheoryModelContext
          framework.toBipartiteEntanglementInterpretation).theoryEntails
            (bipartiteEntanglementTheoryAt framework.selectedTheory
              framework.sharedBipartiteEntanglementModel) claim () /\
        (framework.toBipartiteEntanglementContext.toTheoryModelContext
          framework.toBipartiteEntanglementInterpretation).trueIn
            (bipartiteEntanglementWorldAt framework.selectedSystem
              framework.sharedBipartiteEntanglementModel) claim () := by
  exact BipartiteEntanglementContext.grounded_entanglement_transfers_every_shared_claim
      framework.toBipartiteEntanglementContext
      framework.toBipartiteEntanglementInterpretation grounded

def toTripartiteSharingContext
    (framework : DistributedEntanglementFramework T) :
    TripartiteSharingContext T.State T.Qubit T.Regime where
  selectedDescription := framework.selectedPureState
  selectedFirstSubsystem := framework.qubitA
  selectedSecondSubsystem := framework.qubitB
  selectedThirdSubsystem := framework.qubitC
  selectedRegime := framework.selectedRegime
  validity :=
    { validAt := fun description regime =>
        description = framework.selectedPureState ∧
          regime = framework.selectedRegime }
  tripartiteSystem :=
    fun description firstSubsystem secondSubsystem thirdSubsystem regime =>
    description = framework.selectedPureState ∧
      firstSubsystem = framework.qubitA ∧
        secondSubsystem = framework.qubitB ∧
          thirdSubsystem = framework.qubitC ∧
            regime = framework.selectedRegime ∧
              framework.OpeningScope ∧
                framework.pureStateOf description framework.selectedSystem
  firstDemand := fun state _ _ _ _ => framework.tangleAB state
  secondDemand := fun state _ _ _ _ => framework.tangleAC state
  jointCapacity := fun state _ _ _ _ => framework.tangleAWithBC state

def sharedTripartiteSharingModel
    (framework : DistributedEntanglementFramework T) :
    TripartiteSharingModel T.State T.Qubit T.Regime :=
  framework.toTripartiteSharingContext.selectedModel

theorem tripartite_sharing_model_retains_paper_semantics
    (framework : DistributedEntanglementFramework T) :
    framework.toTripartiteSharingContext
      |>.SelectedTripartiteSharingSemanticsAt
        framework.sharedTripartiteSharingModel :=
  rfl

def toTripartiteSharingInterpretation
    (framework : DistributedEntanglementFramework T) :
    TripartiteSharingInterpretation
      T.Theory T.System T.State T.Qubit T.Regime where
  theoryUsesTripartiteSharingModel := fun theory model =>
    theory = framework.selectedTheory ∧
      model = framework.sharedTripartiteSharingModel
  tripartiteSharingModelRepresentsWorld := fun model world =>
    world = framework.selectedSystem ∧
      model = framework.sharedTripartiteSharingModel ∧
        framework.pureStateOf model.description world
  theoryClaim := fun theory model claim =>
    theory = framework.selectedTheory ∧
      framework.toTripartiteSharingContext.SharedClaimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = framework.selectedSystem ∧
      framework.toTripartiteSharingContext.SharedClaimHoldsAt model claim

theorem pure_state_realizes_shared_tripartite_setup
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure :
      framework.pureStateOf
        framework.selectedPureState framework.selectedSystem) :
    framework.toTripartiteSharingContext.SelectedTripartiteSharingSetupAt
      framework.sharedTripartiteSharingModel :=
  ⟨framework.tripartite_sharing_model_retains_paper_semantics,
    ⟨⟨rfl, rfl⟩,
      ⟨opening.2.1, opening.2.2.1, opening.2.2.2.1⟩,
      rfl, rfl, rfl, rfl, rfl, opening, pure⟩⟩

theorem shared_tripartite_setup_uses_pairwise_distinct_qubits
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure :
      framework.pureStateOf
        framework.selectedPureState framework.selectedSystem) :
    framework.qubitA ≠ framework.qubitB ∧
      framework.qubitA ≠ framework.qubitC ∧
        framework.qubitB ≠ framework.qubitC :=
  (framework.pure_state_realizes_shared_tripartite_setup opening pure).2.2.1

theorem pure_monogamy_realizes_shared_sharing_bound
    (framework : DistributedEntanglementFramework T)
    (monogamy : framework.PureMonogamyBound) :
    framework.toTripartiteSharingContext.SharingBoundAt
      framework.sharedTripartiteSharingModel :=
  monogamy

theorem saturated_first_pair_realizes_shared_dominant_demand
    (framework : DistributedEntanglementFramework T)
    (saturation :
      framework.tangleAWithBC framework.selectedPureState ≤
        framework.tangleAB framework.selectedPureState) :
    framework.toTripartiteSharingContext.DominantDemandAt
      framework.sharedTripartiteSharingModel :=
  saturation

/--
The original spin-flip, trace/determinant, and composite-tangle calculations
execute directly into the common applicable sharing route. The terminal
paper-local monogamy proposition is not an input.
-/
theorem
    spin_flip_trace_determinant_and_composite_tangle_make_shared_route_applicable
    (framework : DistributedEntanglementFramework T)
    (setup : framework.PureThreeQubitSetup)
    (formula : framework.SpinFlipTraceFormulaAt)
    (composite : framework.CompositeTangleIdentification) :
    framework.toTripartiteSharingContext
      |>.TripartiteSharingConstraintRouteApplicableAt
        framework.sharedTripartiteSharingModel := by
  rcases setup with ⟨opening, pure, _tangleDefinition⟩
  have pairBounds :=
    framework.spin_flip_trace_formula_establishes_pair_trace_bounds formula
  have traceIdentity :=
    framework.spin_flip_trace_formula_establishes_trace_determinant_identity
      formula
  have monogamy : framework.PureMonogamyBound := by
    unfold PairTraceBoundCalculation at pairBounds
    unfold TraceDeterminantIdentityCalculation at traceIdentity
    unfold CompositeTangleIdentification at composite
    unfold PureMonogamyBound
    linarith
  exact
    ⟨framework.tripartite_sharing_model_retains_paper_semantics,
      (framework.pure_state_realizes_shared_tripartite_setup
        opening pure).2,
      framework.pure_monogamy_realizes_shared_sharing_bound monogamy⟩

theorem pure_monogamy_establishes_shared_constraint
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure :
      framework.pureStateOf
        framework.selectedPureState framework.selectedSystem)
    (monogamy : framework.PureMonogamyBound) :
    framework.toTripartiteSharingContext
      |>.EstablishedTripartiteSharingConstraintAt
        framework.sharedTripartiteSharingModel := by
  apply
    TripartiteSharingContext.applicable_route_establishes_tripartite_sharing_constraint
  exact
    ⟨framework.tripartite_sharing_model_retains_paper_semantics,
      (framework.pure_state_realizes_shared_tripartite_setup opening pure).2,
      framework.pure_monogamy_realizes_shared_sharing_bound monogamy⟩

/--
When CKW's selected AB pair saturates the available A-(BC) tangle, the
paper's monogamy inequality reaches the direct shared exclusion endpoint:
the competing AC tangle cannot be positive.  Saturation is retained as an
explicit paper-local hypothesis rather than being inferred from monogamy.
-/
theorem
    saturated_pure_monogamy_exhibits_nonvacuous_shared_tripartite_constraint
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure :
      framework.pureStateOf
        framework.selectedPureState framework.selectedSystem)
    (monogamy : framework.PureMonogamyBound)
    (saturation :
      framework.tangleAWithBC framework.selectedPureState ≤
        framework.tangleAB framework.selectedPureState) :
    framework.toTripartiteSharingContext
      |>.NonvacuousTripartiteSharingConstraintAt
        framework.sharedTripartiteSharingModel :=
  framework.toTripartiteSharingContext
    |>.established_constraint_and_dominant_demand_exhibit_nonvacuous_tripartite_sharing_constraint
      (framework.pure_monogamy_establishes_shared_constraint
        opening pure monogamy)
      (framework.saturated_first_pair_realizes_shared_dominant_demand
        saturation)

/--
The paper-local handoff retains the selected AB readout, tangle definition,
actual pure-state monogamy calculation, and exact first-pair saturation.
-/
def CoffmanKunduWoottersEntanglementSharingHandoffDerivationObtains
    (framework : DistributedEntanglementFramework T) :
    CoffmanKunduWoottersEntanglementSharingHandoffDerivation -> Prop
  | .selectedABTangleMonogamySaturationHandoff =>
      framework.SelectedABTangleReadoutAt ∧
        framework.TangleDefinitionCalculation ∧
          framework.PureMonogamyBound ∧
            framework.SelectedFirstPairSaturationCalculation

/--
The selected entangled state is CKW's reduced `AB` pair, occupying the
dominant `AB` sharing channel. Its paper-local tangle definition, exact pair
readout, monogamy calculation, and saturation remain independent inputs.
-/
def selectedEntangledDominantPairSharingHandoff
    (framework : DistributedEntanglementFramework T) :
    EntangledPairTripartiteSharingHandoff
      T.State T.State T.DensityMatrix T.Qubit T.Regime where
  entanglementContext := framework.toBipartiteEntanglementContext
  entanglementModel := framework.sharedBipartiteEntanglementModel
  sharingContext := framework.toTripartiteSharingContext
  sharingModel := framework.sharedTripartiteSharingModel
  pairDemandRole := .dominant
  paperLocalPairSharingCalculationAt := fun pair _sharing role =>
    role = .dominant /\
      pair.jointState = framework.pairAB /\
        framework.SelectedABTangleReadoutAt /\
          framework.TangleDefinitionCalculation /\
            framework.PureMonogamyBound /\
              framework.tangleAWithBC framework.selectedPureState ≤
                framework.tangleAB framework.selectedPureState

/--
Positive selected `AB` entanglement is compatible with CKW's saturated
three-qubit sharing exclusion. The nonvacuous pair, exact tangle handoff, and
actual exclusion are all retained in the shared composed endpoint.
-/
theorem selected_ab_tangle_realizes_composed_entanglement_sharing
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure : framework.PureStateSelection)
    (definition : framework.TangleDefinitionCalculation)
    (identification : framework.SelectedABTangleReadoutAt)
    (positive : 0 < framework.tangleAB framework.selectedPureState)
    (bridge : framework.SelectedABSeparabilityTangleBridgeAt)
    (monogamy : framework.PureMonogamyBound)
    (saturation :
      framework.tangleAWithBC framework.selectedPureState ≤
        framework.tangleAB framework.selectedPureState) :
    framework.selectedEntangledDominantPairSharingHandoff
      |>.NonvacuousEntanglementGroundedTripartiteSharingAt := by
  apply
    EntangledPairTripartiteSharingHandoff.entangled_dominant_pair_and_sharing_constraint_realize_composition
      framework.selectedEntangledDominantPairSharingHandoff rfl
  · exact
      framework.selected_pair_tangle_exhibits_nonvacuous_bipartite_entanglement
        opening pure definition identification positive bridge
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · exact identification
    · exact ⟨rfl, rfl, identification, definition, monogamy, saturation⟩
  · exact
      framework
        |>.saturated_pure_monogamy_exhibits_nonvacuous_shared_tripartite_constraint
          opening pure monogamy saturation

/--
The saturated CKW monogamy route realizes the shared structural explanation
of why the competing AC demand cannot be positive. No entropy or black-hole
meaning is imported.
-/
theorem
    saturated_pure_monogamy_realizes_structural_tripartite_sharing_explanation
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure :
      framework.pureStateOf
        framework.selectedPureState framework.selectedSystem)
    (monogamy : framework.PureMonogamyBound)
    (saturation :
      framework.tangleAWithBC framework.selectedPureState ≤
        framework.tangleAB framework.selectedPureState) :
    framework.toTripartiteSharingContext
      |>.DirectStructuralTripartiteSharingExclusionExplanationAt
        framework.sharedTripartiteSharingModel :=
  framework.toTripartiteSharingContext
    |>.applicable_route_and_dominant_demand_realize_structural_tripartite_exclusion
      ⟨framework.tripartite_sharing_model_retains_paper_semantics,
        (framework.pure_state_realizes_shared_tripartite_setup
          opening pure).2,
        framework.pure_monogamy_realizes_shared_sharing_bound monogamy⟩
      (framework.saturated_first_pair_realizes_shared_dominant_demand
        saturation)

/--
The exact CKW spin-flip/eigenvalue derivation realizes a source-sensitive
explanation of the selected-pair exclusion. The theorem starts from the raw
paper calculations and exact selected-state saturation, not a packaged
monogamy or shared endpoint.
-/
theorem
    spin_flip_trace_determinant_and_composite_tangle_realize_source_structural_tripartite_exclusion
    (framework : DistributedEntanglementFramework T)
    (setup : framework.PureThreeQubitSetup)
    (formula : framework.SpinFlipTraceFormulaAt)
    (composite : framework.CompositeTangleIdentification)
    (saturation : framework.SelectedFirstPairSaturationCalculation) :
    framework.toTripartiteSharingContext
      |>.SourceStructuralTripartiteSharingExclusionExplanationAt
        framework.sharedTripartiteSharingModel
        .spinFlipTraceDeterminantCompositeTangleAndSelectedPairSaturation
        framework.CoffmanKunduWoottersTripartiteSharingDerivationObtains := by
  have sourceRealized :
      framework.CoffmanKunduWoottersTripartiteSharingDerivationObtains
        .spinFlipTraceDeterminantCompositeTangleAndSelectedPairSaturation :=
    ⟨setup, formula, composite, saturation⟩
  exact
    framework.toTripartiteSharingContext
      |>.source_derivation_route_and_dominant_demand_realize_source_structural_tripartite_exclusion
        .spinFlipTraceDeterminantCompositeTangleAndSelectedPairSaturation
        framework.CoffmanKunduWoottersTripartiteSharingDerivationObtains
        sourceRealized
        (framework
          |>.spin_flip_trace_determinant_and_composite_tangle_make_shared_route_applicable
            setup formula composite)
        (framework.saturated_first_pair_realizes_shared_dominant_demand
          (le_of_eq saturation))

/--
The selected AB pair and saturated tripartite bound compose without losing the
independent spin-flip witness, monogamy derivation, or exact tangle-to-demand
handoff provenance.
-/
theorem
    selected_ab_tangle_realizes_source_sensitive_composed_entanglement_sharing
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure : framework.PureStateSelection)
    (definition : framework.TangleDefinitionCalculation)
    (identification : framework.SelectedABTangleReadoutAt)
    (positive : 0 < framework.tangleAB framework.selectedPureState)
    (bridge : framework.SelectedABSeparabilityTangleBridgeAt)
    (formula : framework.SpinFlipTraceFormulaAt)
    (composite : framework.CompositeTangleIdentification)
    (saturation : framework.SelectedFirstPairSaturationCalculation) :
    framework.selectedEntangledDominantPairSharingHandoff
      |>.SourceSensitiveEntanglementGroundedTripartiteSharingAt
        .selectedABSpinFlipTangleWitness
          framework.CoffmanKunduWoottersBipartiteEntanglementDerivationObtains
          .spinFlipTraceDeterminantCompositeTangleAndSelectedPairSaturation
            framework.CoffmanKunduWoottersTripartiteSharingDerivationObtains
            .selectedABTangleMonogamySaturationHandoff
              framework.CoffmanKunduWoottersEntanglementSharingHandoffDerivationObtains := by
  have setup :=
    framework.opening_scope_pure_state_and_tangle_definition_establish_pure_setup
      opening pure definition
  have pairBounds :=
    framework.spin_flip_trace_formula_establishes_pair_trace_bounds formula
  have traceIdentity :=
    framework.spin_flip_trace_formula_establishes_trace_determinant_identity
      formula
  have monogamy :=
    framework.pure_three_qubit_tangle_is_monogamous
      pairBounds traceIdentity composite
  let handoff := framework.selectedEntangledDominantPairSharingHandoff
  apply
    handoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_sharing_composition
  · exact
      framework.selected_ab_tangle_realizes_composed_entanglement_sharing
        opening pure definition identification positive bridge monogamy
          (le_of_eq saturation)
  · exact
      framework
        |>.selected_pair_tangle_realizes_source_structural_bipartite_entanglement_explanation
          opening pure definition identification positive bridge
  · exact
      framework
        |>.spin_flip_trace_determinant_and_composite_tangle_realize_source_structural_tripartite_exclusion
          setup formula composite saturation
  · exact ⟨identification, definition, monogamy, saturation⟩

/--
The exact three-qubit pure-state setup and its world representation establish
theory/model/world grounding independently of the monogamy bound, saturation,
or exclusion.
-/
theorem pure_tripartite_model_inputs_establish_theory_model_grounding
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure :
      framework.pureStateOf
        framework.selectedPureState framework.selectedSystem) :
    framework.toTripartiteSharingContext.TheoryModelGroundingAt
      framework.toTripartiteSharingInterpretation
        framework.selectedTheory framework.selectedSystem
          framework.sharedTripartiteSharingModel := by
  apply
    framework.toTripartiteSharingContext
      |>.theory_model_inputs_establish_grounding
        framework.toTripartiteSharingInterpretation
  · exact framework.pure_state_realizes_shared_tripartite_setup opening pure
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, pure⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem pure_monogamy_establishes_grounded_shared_constraint
    (framework : DistributedEntanglementFramework T)
    (opening : framework.OpeningScope)
    (pure :
      framework.pureStateOf
        framework.selectedPureState framework.selectedSystem)
    (monogamy : framework.PureMonogamyBound) :
    framework.toTripartiteSharingContext
      |>.TheoryModelGroundedTripartiteSharingConstraintAt
        framework.toTripartiteSharingInterpretation
          framework.selectedTheory framework.selectedSystem
            framework.sharedTripartiteSharingModel := by
  have established :=
    framework.pure_monogamy_establishes_shared_constraint
      opening pure monogamy
  exact
    ⟨established,
      framework.pure_tripartite_model_inputs_establish_theory_model_grounding
        opening pure⟩

theorem grounded_pure_monogamy_transfers_every_shared_claim
    (framework : DistributedEntanglementFramework T)
    (saturation :
      framework.tangleAWithBC framework.selectedPureState ≤
        framework.tangleAB framework.selectedPureState)
    (grounded :
      framework.toTripartiteSharingContext
        |>.TheoryModelGroundedTripartiteSharingConstraintAt
          framework.toTripartiteSharingInterpretation
            framework.selectedTheory framework.selectedSystem
              framework.sharedTripartiteSharingModel) :
    ∀ claim : TripartiteSharingClaim,
      (framework.toTripartiteSharingContext.toTheoryModelContext
        framework.toTripartiteSharingInterpretation
        |>.theoryEntails
          (TripartiteSharingContext.sharingTheoryAt
            framework.selectedTheory
              framework.sharedTripartiteSharingModel)
          claim ()) ∧
        (framework.toTripartiteSharingContext.toTheoryModelContext
          framework.toTripartiteSharingInterpretation
          |>.trueIn
            (TripartiteSharingContext.sharingWorldAt
              framework.selectedSystem
                framework.sharedTripartiteSharingModel)
            claim ()) :=
  framework.toTripartiteSharingContext
    |>.grounded_constraint_transfers_all_claims_to_theory_and_world
      framework.toTripartiteSharingInterpretation grounded
      (framework.saturated_first_pair_realizes_shared_dominant_demand
        saturation)

namespace Countermodels

inductive PhysicalResidualCoefficientState where
  | planarBiseparable
  | tetrahedralGHZ
  | phaseReversedTetrahedron
deriving DecidableEq, Repr

noncomputable def physicalTetrahedralResidualReadout :
    ResidualTangleFormulaReadout PhysicalResidualCoefficientState where
  pureState := .tetrahedralGHZ
  coefficientValueAt :=
    ThreeQubitCoefficientVector.tetrahedralGHZCoefficients.coefficientValueAt
  diagonalPolynomialValue := 0
  planarPolynomialValue := 0
  tetrahedralPolynomialValue := 1 / 16
  restrictedABEigenvalueProduct := 1 / 4
  restrictedACEigenvalueProduct := 1 / 4
  residualTangleValue := 1

noncomputable def physicalPlanarProductResidualReadout :
    ResidualTangleFormulaReadout PhysicalResidualCoefficientState where
  pureState := .planarBiseparable
  coefficientValueAt :=
    ThreeQubitCoefficientVector.planarProductCoefficients.coefficientValueAt
  diagonalPolynomialValue := 1 / 8
  planarPolynomialValue := 1 / 16
  tetrahedralPolynomialValue := 0
  restrictedABEigenvalueProduct := 0
  restrictedACEigenvalueProduct := 0
  residualTangleValue := 0

noncomputable def physicalPhaseReversedResidualReadout :
    ResidualTangleFormulaReadout PhysicalResidualCoefficientState where
  pureState := .phaseReversedTetrahedron
  coefficientValueAt :=
    ThreeQubitCoefficientVector.phaseReversedTetrahedralCoefficients.coefficientValueAt
  diagonalPolynomialValue := 0
  planarPolynomialValue := 0
  tetrahedralPolynomialValue := -(1 / 16)
  restrictedABEigenvalueProduct := 1 / 4
  restrictedACEigenvalueProduct := 1 / 4
  residualTangleValue := 1

noncomputable def namedResidualWithoutPrintedTetrahedron :=
  { physicalTetrahedralResidualReadout with
    tetrahedralPolynomialValue := 0 }

noncomputable def zeroFullDeterminantMistakenForRestrictedProduct :=
  { physicalTetrahedralResidualReadout with
    restrictedABEigenvalueProduct := 0
    restrictedACEigenvalueProduct := 0
    residualTangleValue := 0 }

noncomputable def planarCancellationErasedResidual :=
  { physicalPlanarProductResidualReadout with
    restrictedABEigenvalueProduct := 1 / 4
    restrictedACEigenvalueProduct := 1 / 4
    residualTangleValue := 1 }

noncomputable def negativeSignedResidualWithoutAbsoluteValue :=
  { physicalPhaseReversedResidualReadout with
    restrictedABEigenvalueProduct := -(1 / 4)
    restrictedACEigenvalueProduct := -(1 / 4)
    residualTangleValue := -1 }

theorem tetrahedral_original_residual_formula_is_nonvacuous :
    physicalTetrahedralResidualReadout.SourceFormulaAt := by
  norm_num [ResidualTangleFormulaReadout.SourceFormulaAt,
    ResidualTangleFormulaReadout.DiagonalCoefficientFormulaAt,
    ResidualTangleFormulaReadout.PlanarCoefficientFormulaAt,
    ResidualTangleFormulaReadout.TetrahedralCoefficientFormulaAt,
    ResidualTangleFormulaReadout.RestrictedDeterminantProductFormulaAt,
    ResidualTangleFormulaReadout.PairProductResidualFormulaAt,
    ResidualTangleFormulaReadout.coefficientVector,
    physicalTetrahedralResidualReadout,
    ThreeQubitCoefficientVector.coefficientValueAt,
    ThreeQubitCoefficientVector.tetrahedralGHZCoefficients,
    ThreeQubitCoefficientVector.diagonalPolynomial,
    ThreeQubitCoefficientVector.planarPolynomial,
    ThreeQubitCoefficientVector.tetrahedralPolynomial,
    ThreeQubitCoefficientVector.residualPolynomial,
    ThreeQubitCoefficientVector.residualPolynomialMagnitude,
    Complex.normSq_apply]
  rfl

theorem planar_product_original_residual_formula_is_nonvacuous :
    physicalPlanarProductResidualReadout.SourceFormulaAt := by
  norm_num [ResidualTangleFormulaReadout.SourceFormulaAt,
    ResidualTangleFormulaReadout.DiagonalCoefficientFormulaAt,
    ResidualTangleFormulaReadout.PlanarCoefficientFormulaAt,
    ResidualTangleFormulaReadout.TetrahedralCoefficientFormulaAt,
    ResidualTangleFormulaReadout.RestrictedDeterminantProductFormulaAt,
    ResidualTangleFormulaReadout.PairProductResidualFormulaAt,
    ResidualTangleFormulaReadout.coefficientVector,
    physicalPlanarProductResidualReadout,
    ThreeQubitCoefficientVector.coefficientValueAt,
    ThreeQubitCoefficientVector.planarProductCoefficients,
    ThreeQubitCoefficientVector.diagonalPolynomial,
    ThreeQubitCoefficientVector.planarPolynomial,
    ThreeQubitCoefficientVector.tetrahedralPolynomial,
    ThreeQubitCoefficientVector.residualPolynomial,
    ThreeQubitCoefficientVector.residualPolynomialMagnitude,
    Complex.normSq_apply]

theorem phase_reversed_original_residual_formula_is_nonvacuous :
    physicalPhaseReversedResidualReadout.SourceFormulaAt := by
  norm_num [ResidualTangleFormulaReadout.SourceFormulaAt,
    ResidualTangleFormulaReadout.DiagonalCoefficientFormulaAt,
    ResidualTangleFormulaReadout.PlanarCoefficientFormulaAt,
    ResidualTangleFormulaReadout.TetrahedralCoefficientFormulaAt,
    ResidualTangleFormulaReadout.RestrictedDeterminantProductFormulaAt,
    ResidualTangleFormulaReadout.PairProductResidualFormulaAt,
    ResidualTangleFormulaReadout.coefficientVector,
    physicalPhaseReversedResidualReadout,
    ThreeQubitCoefficientVector.coefficientValueAt,
    ThreeQubitCoefficientVector.phaseReversedTetrahedralCoefficients,
    ThreeQubitCoefficientVector.tetrahedralGHZCoefficients,
    ThreeQubitCoefficientVector.diagonalPolynomial,
    ThreeQubitCoefficientVector.planarPolynomial,
    ThreeQubitCoefficientVector.tetrahedralPolynomial,
    ThreeQubitCoefficientVector.residualPolynomial,
    ThreeQubitCoefficientVector.residualPolynomialMagnitude,
    Complex.normSq_apply]
  rfl

theorem named_unit_residual_does_not_supply_printed_tetrahedral_coefficient :
    namedResidualWithoutPrintedTetrahedron.residualTangleValue = 1 ∧
      ¬namedResidualWithoutPrintedTetrahedron.SourceFormulaAt := by
  refine ⟨rfl, ?_⟩
  intro source
  have tetrahedron := source.2.2.1
  norm_num [ResidualTangleFormulaReadout.TetrahedralCoefficientFormulaAt,
    ResidualTangleFormulaReadout.coefficientVector,
    namedResidualWithoutPrintedTetrahedron,
    physicalTetrahedralResidualReadout,
    ThreeQubitCoefficientVector.coefficientValueAt,
    ThreeQubitCoefficientVector.tetrahedralGHZCoefficients,
    ThreeQubitCoefficientVector.tetrahedralPolynomial] at tetrahedron

theorem full_zero_determinant_does_not_supply_restricted_eigenvalue_product :
    zeroFullDeterminantMistakenForRestrictedProduct.diagonalPolynomialValue =
        0 ∧
      zeroFullDeterminantMistakenForRestrictedProduct.tetrahedralPolynomialValue =
          1 / 16 ∧
        ¬zeroFullDeterminantMistakenForRestrictedProduct.SourceFormulaAt := by
  refine ⟨rfl, rfl, ?_⟩
  intro source
  have determinant := source.2.2.2.1.1
  norm_num [zeroFullDeterminantMistakenForRestrictedProduct,
    physicalTetrahedralResidualReadout,
    ResidualTangleFormulaReadout.coefficientVector,
    ThreeQubitCoefficientVector.coefficientValueAt,
    ThreeQubitCoefficientVector.tetrahedralGHZCoefficients,
    ThreeQubitCoefficientVector.diagonalPolynomial,
    ThreeQubitCoefficientVector.planarPolynomial,
    ThreeQubitCoefficientVector.tetrahedralPolynomial,
    ThreeQubitCoefficientVector.residualPolynomial,
    ThreeQubitCoefficientVector.residualPolynomialMagnitude,
    Complex.normSq_apply] at determinant

theorem planar_coefficient_support_does_not_remove_destructive_cancellation :
    planarCancellationErasedResidual.diagonalPolynomialValue = 1 / 8 ∧
      planarCancellationErasedResidual.planarPolynomialValue = 1 / 16 ∧
        planarCancellationErasedResidual.residualTangleValue = 1 ∧
          ¬planarCancellationErasedResidual.SourceFormulaAt := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro source
  have determinant := source.2.2.2.1.1
  norm_num [planarCancellationErasedResidual,
    physicalPlanarProductResidualReadout,
    ResidualTangleFormulaReadout.coefficientVector,
    ThreeQubitCoefficientVector.coefficientValueAt,
    ThreeQubitCoefficientVector.planarProductCoefficients,
    ThreeQubitCoefficientVector.diagonalPolynomial,
    ThreeQubitCoefficientVector.planarPolynomial,
    ThreeQubitCoefficientVector.tetrahedralPolynomial,
    ThreeQubitCoefficientVector.residualPolynomial,
    ThreeQubitCoefficientVector.residualPolynomialMagnitude,
    Complex.normSq_apply] at determinant

theorem negative_signed_polynomial_does_not_supply_a_negative_tangle :
    negativeSignedResidualWithoutAbsoluteValue.tetrahedralPolynomialValue =
        -(1 / 16) ∧
      negativeSignedResidualWithoutAbsoluteValue.residualTangleValue = -1 ∧
        ¬negativeSignedResidualWithoutAbsoluteValue.SourceFormulaAt := by
  refine ⟨rfl, rfl, ?_⟩
  intro source
  have determinant := source.2.2.2.1.1
  norm_num [negativeSignedResidualWithoutAbsoluteValue,
    physicalPhaseReversedResidualReadout,
    ResidualTangleFormulaReadout.coefficientVector,
    ThreeQubitCoefficientVector.coefficientValueAt,
    ThreeQubitCoefficientVector.phaseReversedTetrahedralCoefficients,
    ThreeQubitCoefficientVector.tetrahedralGHZCoefficients,
    ThreeQubitCoefficientVector.diagonalPolynomial,
    ThreeQubitCoefficientVector.planarPolynomial,
    ThreeQubitCoefficientVector.tetrahedralPolynomial,
    ThreeQubitCoefficientVector.residualPolynomial,
    ThreeQubitCoefficientVector.residualPolynomialMagnitude,
    Complex.normSq_apply] at determinant

def wrongNamedTangleDefinitionReadout :
    TangleDefinitionFormulaReadout Unit where
  pairDensityMatrix := ()
  spinFlippedDensityMatrix := ()
  pairBasisIndexAt := fun _ _ => 0
  matrixEntryValueAt := fun _ _ _ => 0
  sigmaYEntryValueAt := fun _ _ => 0
  sigmaYTensorEntryValueAt := fun _ _ => 0
  spinFlipProductEigenvalueValueAt := fun _ _ _ => 0
  lambdaValueAt := fun _ => 0
  tangleValue := 1

theorem named_spin_flip_and_tangle_predicates_do_not_supply_equations_one_and_two :
    ¬wrongNamedTangleDefinitionReadout.SourceFormulaAt := by
  intro source
  unfold TangleDefinitionFormulaReadout.SourceFormulaAt at source
  rcases source with ⟨_domain, _sigmaY, _tensor, _equationOne,
    equationTwo⟩
  unfold TangleDefinitionFormulaReadout.EquationTwoTangleAt at equationTwo
  norm_num [wrongNamedTangleDefinitionReadout] at equationTwo

def wrongNamedSpinFlipTraceReadout :
    SpinFlipTraceFormulaReadout Unit Unit where
  pureState := ()
  pairAB := ()
  pairAC := ()
  basisStateValueAt := fun _ _ _ => ()
  scaledBasisStateValueAt := fun _ _ => ()
  threeIndexStateSumValueAt := fun _ => ()
  coefficientValueAt := fun _ _ _ => 0
  epsilonValueAt := fun _ _ => 0
  lambdaABFirst := 0
  lambdaABSecond := 0
  lambdaACFirst := 0
  lambdaACSecond := 0
  tangleABValue := 1
  tangleACValue := 0
  traceSpinFlipABValue := 0
  traceSpinFlipACValue := 0
  determinantAValue := 0
  determinantBValue := 0
  determinantCValue := 0
  traceRhoBSquaredValue := 0
  traceRhoCSquaredValue := 0

theorem named_spin_flip_trace_values_do_not_supply_equations_three_through_ten :
    ¬wrongNamedSpinFlipTraceReadout.SourceFormulaAt := by
  intro source
  unfold SpinFlipTraceFormulaReadout.SourceFormulaAt at source
  rcases source with ⟨_domain, _epsilon, equationThreeAB,
    _equationThreeAC, _equationFive, _equationSix, _equationSeven,
    _unitTrace, _equationNine⟩
  unfold SpinFlipTraceFormulaReadout.EquationThreeABAt at equationThreeAB
  norm_num [wrongNamedSpinFlipTraceReadout] at equationThreeAB

structure ReducedPureTripartiteReadout where
  firstQubitValue : Nat
  secondQubitValue : Nat
  thirdQubitValue : Nat
  stateNormSquaredValue : Real
  tangleABValue : Real
  tangleACValue : Real
  compositeTangleValue : Real

def ReducedPureTripartiteReadout.PureTripartiteSetup
    (readout : ReducedPureTripartiteReadout) : Prop :=
  readout.firstQubitValue ≠ readout.secondQubitValue /\
    readout.firstQubitValue ≠ readout.thirdQubitValue /\
      readout.secondQubitValue ≠ readout.thirdQubitValue /\
        readout.stateNormSquaredValue = 1 /\
          0 ≤ readout.tangleABValue /\
            0 ≤ readout.tangleACValue /\
              0 ≤ readout.compositeTangleValue

def ReducedPureTripartiteReadout.MonogamyBound
    (readout : ReducedPureTripartiteReadout) : Prop :=
  readout.tangleABValue + readout.tangleACValue ≤
    readout.compositeTangleValue

def pureTripartiteWithoutMonogamy : ReducedPureTripartiteReadout where
  firstQubitValue := 0
  secondQubitValue := 1
  thirdQubitValue := 2
  stateNormSquaredValue := 1
  tangleABValue := 1
  tangleACValue := 1
  compositeTangleValue := 1

theorem pure_tripartite_setup_does_not_supply_the_monogamy_calculation :
    pureTripartiteWithoutMonogamy.PureTripartiteSetup ∧
      ¬pureTripartiteWithoutMonogamy.MonogamyBound := by
  norm_num [ReducedPureTripartiteReadout.PureTripartiteSetup,
    ReducedPureTripartiteReadout.MonogamyBound,
    pureTripartiteWithoutMonogamy]

structure ReducedResidualTangleReadout where
  tangleABValue : Real
  tangleACValue : Real
  compositeTangleValue : Real
  threeWayTangleValue : Real

def ReducedResidualTangleReadout.PairwiseEntanglementPresent
    (readout : ReducedResidualTangleReadout) : Prop :=
  0 < readout.tangleABValue /\
    0 < readout.tangleACValue /\
      0 ≤ readout.compositeTangleValue /\
        0 ≤ readout.threeWayTangleValue

def ReducedResidualTangleReadout.ThreeWayTangleDecomposition
    (readout : ReducedResidualTangleReadout) : Prop :=
  readout.compositeTangleValue =
    readout.tangleABValue + readout.tangleACValue +
      readout.threeWayTangleValue

def pairwiseEntanglementWithoutResidualDecomposition :
    ReducedResidualTangleReadout where
  tangleABValue := 1
  tangleACValue := 1
  compositeTangleValue := 1
  threeWayTangleValue := 0

theorem pairwise_entanglement_does_not_by_itself_supply_three_way_tangle :
    pairwiseEntanglementWithoutResidualDecomposition.PairwiseEntanglementPresent ∧
      ¬pairwiseEntanglementWithoutResidualDecomposition.ThreeWayTangleDecomposition := by
  norm_num [ReducedResidualTangleReadout.PairwiseEntanglementPresent,
    ReducedResidualTangleReadout.ThreeWayTangleDecomposition,
    pairwiseEntanglementWithoutResidualDecomposition]

structure ReducedNQubitSharingReadout where
  pairwiseTangleSumAt : Nat → Real
  focusCompositeTangleAt : Nat → Real

def ReducedNQubitSharingReadout.ProvedThreeQubitBound
    (readout : ReducedNQubitSharingReadout) : Prop :=
  0 ≤ readout.pairwiseTangleSumAt 3 /\
    readout.pairwiseTangleSumAt 3 ≤ readout.focusCompositeTangleAt 3

def ReducedNQubitSharingReadout.ArbitraryNQubitExtension
    (readout : ReducedNQubitSharingReadout) : Prop :=
  ∀ qubitCount, 3 ≤ qubitCount →
    readout.pairwiseTangleSumAt qubitCount ≤
      readout.focusCompositeTangleAt qubitCount

def threeQubitBoundWithoutNQubitExtension : ReducedNQubitSharingReadout where
  pairwiseTangleSumAt := fun qubitCount =>
    if qubitCount = 3 then 1 else 2
  focusCompositeTangleAt := fun _ => 1

theorem proved_three_qubit_bound_does_not_prove_arbitrary_n_qubit_extension :
    threeQubitBoundWithoutNQubitExtension.ProvedThreeQubitBound ∧
      ¬threeQubitBoundWithoutNQubitExtension.ArbitraryNQubitExtension := by
  constructor
  · norm_num [ReducedNQubitSharingReadout.ProvedThreeQubitBound,
      threeQubitBoundWithoutNQubitExtension]
  · intro universal
    have fourQubitBound := universal 4 (by omega)
    norm_num [ReducedNQubitSharingReadout.ArbitraryNQubitExtension,
      threeQubitBoundWithoutNQubitExtension] at fourQubitBound

end Countermodels

end DistributedEntanglementFramework

/-! ## Finite Matrix Realization of the Original Qubit States -/

namespace FiniteThreeQubit

open Matrix FiniteQuantumState
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev Basis := PairBasis × QubitBasis

def coefficientKet (coefficients : ThreeQubitCoefficientVector) : Basis -> Complex :=
  fun index => coefficients.coefficientValueAt index.1.1 index.1.2 index.2

def coefficientDensity (coefficients : ThreeQubitCoefficientVector) : Operator Basis :=
  outer (coefficientKet coefficients)

def reducedAB (coefficients : ThreeQubitCoefficientVector) : Operator PairBasis :=
  partialTraceRight (coefficientDensity coefficients)

theorem normalized_coefficients_give_actual_density
    (coefficients : ThreeQubitCoefficientVector)
    (normalized : coefficients.normSquared = 1) :
    IsDensity (coefficientDensity coefficients) := by
  have normSum : (∑ index : Basis, Complex.normSq (coefficientKet coefficients index)) = 1 := by
    simpa [coefficientKet, ThreeQubitCoefficientVector.coefficientValueAt,
      ThreeQubitCoefficientVector.normSquared, Fintype.sum_prod_type,
      Fin.sum_univ_two, add_assoc] using normalized
  simpa [coefficientDensity] using
    scaled_outer_isDensity (coefficientKet coefficients) 1 (by norm_num)
      (by simpa using normSum)

theorem normalized_coefficients_give_actual_reduced_pair
    (coefficients : ThreeQubitCoefficientVector)
    (normalized : coefficients.normSquared = 1) : IsDensity (reducedAB coefficients) :=
  partialTraceRight_preserves_density
    (normalized_coefficients_give_actual_density coefficients normalized)

/-- Equation (1), using the actual Pauli matrix and entrywise conjugation. -/
def spinFlip (rho : Operator PairBasis) : Operator PairBasis :=
  (pauliY ⊗ₖ pauliY) * rho.map star * (pauliY ⊗ₖ pauliY)

def tangleFromRoots (root : Fin 4 -> Real) : Real :=
  (max (root 0 - root 1 - root 2 - root 3) 0) ^ 2

/-- The four roots describe the actual spin-flip product, including multiplicity. -/
def SpectralRootsAt (rho : Operator PairBasis) (root : Fin 4 -> Real) : Prop :=
  IsDensity rho /\ (∀ i, 0 <= root i) /\
    root 3 <= root 2 /\ root 2 <= root 1 /\ root 1 <= root 0 /\
      (rho * spinFlip rho).charpoly =
        ∏ i, (Polynomial.X - Polynomial.C ((root i ^ 2 : Real) : Complex))

def pairBasisEquiv : PairBasis ≃ Fin 4 := finProdFinEquiv

/-- The original paper's entrywise readout is obtained from actual matrices. -/
def tangleDefinitionReadout (rho : Operator PairBasis) (root : Fin 4 -> Real) :
    TangleDefinitionFormulaReadout (Operator PairBasis) where
  pairDensityMatrix := rho
  spinFlippedDensityMatrix := spinFlip rho
  pairBasisIndexAt := fun i j => pairBasisEquiv (i, j)
  matrixEntryValueAt := fun matrix i j =>
    matrix (pairBasisEquiv.symm i) (pairBasisEquiv.symm j)
  sigmaYEntryValueAt := pauliY
  sigmaYTensorEntryValueAt := fun i j =>
    (pauliY ⊗ₖ pauliY) (pairBasisEquiv.symm i) (pairBasisEquiv.symm j)
  spinFlipProductEigenvalueValueAt := fun _ _ i => root i ^ 2
  lambdaValueAt := root
  tangleValue := tangleFromRoots root

theorem actual_matrices_realize_printed_spin_flip
    (rho : Operator PairBasis) (root : Fin 4 -> Real) :
    (tangleDefinitionReadout rho root).SigmaYMatrixAt /\
      (tangleDefinitionReadout rho root).SigmaYTensorSquareAt /\
        (tangleDefinitionReadout rho root).EquationOneSpinFlipAt /\
          (tangleDefinitionReadout rho root).EquationTwoTangleAt := by
  refine ⟨by norm_num [TangleDefinitionFormulaReadout.SigmaYMatrixAt,
    tangleDefinitionReadout, pauliY], ?_, ?_, rfl⟩
  · intro i j m n
    simp [tangleDefinitionReadout]
  · intro row column
    dsimp only [tangleDefinitionReadout]
    rw [spinFlip, Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum]
    refine Fintype.sum_equiv pairBasisEquiv _ _ ?_
    intro left
    simp only [Equiv.symm_apply_apply]
    refine Fintype.sum_equiv pairBasisEquiv _ _ ?_
    intro right
    simp only [Equiv.symm_apply_apply]
    ring

theorem actual_spectrum_realizes_original_tangle_definition
    (rho : Operator PairBasis) (root : Fin 4 -> Real)
    (spectrum : SpectralRootsAt rho root) :
    SpectralRootsAt rho root /\ (tangleDefinitionReadout rho root).SourceFormulaAt := by
  have equations := actual_matrices_realize_printed_spin_flip rho root
  refine ⟨spectrum, ?_, equations.1, equations.2.1, equations.2.2.1, equations.2.2.2⟩
  refine ⟨?_, spectrum.2.2.1, spectrum.2.2.2.1, spectrum.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro i
    exact ⟨sq_nonneg _, spectrum.2.1 i, rfl⟩
  · intro i j m n equal
    exact Prod.mk.inj (pairBasisEquiv.injective equal)
  · intro row
    exact ⟨(pairBasisEquiv.symm row).1, (pairBasisEquiv.symm row).2,
      pairBasisEquiv.apply_symm_apply row⟩
  · refine ⟨reindex_preserves_density pairBasisEquiv spectrum.1, ?_⟩
    change (rho.submatrix pairBasisEquiv.symm pairBasisEquiv.symm *
      (spinFlip rho).submatrix pairBasisEquiv.symm pairBasisEquiv.symm).charpoly = _
    rw [Matrix.submatrix_mul_equiv]
    change (Matrix.reindex pairBasisEquiv pairBasisEquiv (rho * spinFlip rho)).charpoly = _
    rw [Matrix.charpoly_reindex]
    exact spectrum.2.2.2.2.2

theorem original_matrix_readout_retains_actual_spectrum
    (rho : Operator PairBasis) (root : Fin 4 -> Real)
    (source : (tangleDefinitionReadout rho root).SourceFormulaAt) :
    SpectralRootsAt rho root := by
  have domain := source.1
  have matrices := domain.2.2.2.2.2.2
  refine ⟨(reindex_density_iff pairBasisEquiv rho).mp matrices.1,
    fun i => (domain.1 i).2.1, domain.2.1, domain.2.2.1,
    domain.2.2.2.1, ?_⟩
  have polynomial := matrices.2
  change (rho.submatrix pairBasisEquiv.symm pairBasisEquiv.symm *
    (spinFlip rho).submatrix pairBasisEquiv.symm pairBasisEquiv.symm).charpoly = _ at polynomial
  rw [Matrix.submatrix_mul_equiv] at polynomial
  change (Matrix.reindex pairBasisEquiv pairBasisEquiv
    (rho * spinFlip rho)).charpoly = _ at polynomial
  rw [Matrix.charpoly_reindex] at polynomial
  exact polynomial

/-- The pure two-qubit identity stated immediately after equation (2). -/
def purePairTangle (rho : Operator PairBasis) : Real :=
  4 * (Matrix.det (partialTraceRight rho)).re

def singletRoots (i : Fin 4) : Real := if i.val = 0 then 1 else 0
def classicalPairRoots (i : Fin 4) : Real := if i.val < 2 then 1 / 2 else 0

theorem singlet_spinFlip : spinFlip singlet = singlet := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [spinFlip, pauliY, singlet, outer, singletVector, tensorKet,
      ketZero, ketOne, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul, map_ofNat]

theorem singlet_spectrum : SpectralRootsAt singlet singletRoots := by
  refine ⟨singlet_isDensity, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [singletRoots]
  · change (0 : Real) <= 0
    norm_num
  · change (0 : Real) <= 0
    norm_num
  · change (0 : Real) <= 1
    norm_num
  · rw [singlet_spinFlip, singlet_isPure.2]
    have shape : singlet = Matrix.vecMulVec
        ((1 / 2 : Real) • singletVector) (star singletVector) := by
      rw [singlet, outer, Matrix.smul_vecMulVec]
    have normalization :
        ((1 / 2 : Real) • singletVector) ⬝ᵥ star singletVector = 1 := by
      simpa only [shape, Matrix.trace_vecMulVec] using singlet_isDensity.2
    rw [shape, Matrix.charpoly_vecMulVec, normalization]
    norm_num [singletRoots, Fin.prod_univ_succ]
    ring

theorem singlet_has_unit_source_tangle :
    SpectralRootsAt singlet singletRoots /\
      (tangleDefinitionReadout singlet singletRoots).SourceFormulaAt /\
        tangleFromRoots singletRoots = 1 /\ purePairTangle singlet = 1 /\
          ¬Separable singlet := by
  refine ⟨singlet_spectrum,
    (actual_spectrum_realizes_original_tangle_definition _ _ singlet_spectrum).2,
    by change (max (1 - 0 - 0 - 0 : Real) 0) ^ 2 = 1; norm_num,
    ?_, singlet_not_separable⟩
  rw [purePairTangle, singlet_marginals.1]
  norm_num [maximallyMixedQubit, Matrix.det_fin_two, Complex.real_smul]

theorem classicalPair_spinFlip : spinFlip classicalPair = classicalPair := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [spinFlip, pauliY, classicalPair_eq_diagonal, classicalPairWeights,
      Matrix.mul_apply, Matrix.diagonal, Fintype.sum_prod_type,
      Fin.sum_univ_two, map_ofNat]

theorem classicalPair_spectrum : SpectralRootsAt classicalPair classicalPairRoots := by
  refine ⟨classicalPair_isDensity, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold classicalPairRoots
    split <;> norm_num
  · change (0 : Real) <= 0
    norm_num
  · change (0 : Real) <= 1 / 2
    norm_num
  · change (1 / 2 : Real) <= 1 / 2
    norm_num
  · rw [classicalPair_spinFlip, classicalPair_eq_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.charpoly_diagonal]
    norm_num [classicalPairWeights, classicalPairRoots,
      Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_succ]
    ring_nf
    simp only [← Polynomial.C_pow]
    norm_num

theorem classical_pair_has_zero_source_tangle :
    SpectralRootsAt classicalPair classicalPairRoots /\
      (tangleDefinitionReadout classicalPair classicalPairRoots).SourceFormulaAt /\
        tangleFromRoots classicalPairRoots = 0 /\ Separable classicalPair := by
  refine ⟨classicalPair_spectrum,
    (actual_spectrum_realizes_original_tangle_definition _ _ classicalPair_spectrum).2,
    ?_, classicalPair_separable⟩
  change (max ((1 / 2 : Real) - 1 / 2 - 0 - 0) 0) ^ 2 = 0
  norm_num

theorem named_positive_roots_do_not_supply_the_actual_matrix_spectrum :
    IsDensity classicalPair /\ Separable classicalPair /\
      tangleFromRoots singletRoots = 1 /\
        ¬(tangleDefinitionReadout classicalPair singletRoots).SourceFormulaAt := by
  refine ⟨classicalPair_isDensity, classicalPair_separable,
    singlet_has_unit_source_tangle.2.2.1, ?_⟩
  intro namedSource
  have wrong := (original_matrix_readout_retains_actual_spectrum
    classicalPair singletRoots namedSource).2.2.2.2.2
  rw [classicalPair_spectrum.2.2.2.2.2] at wrong
  have evaluated := congrArg (fun polynomial : Polynomial Complex => polynomial.eval 1) wrong
  norm_num [singletRoots, classicalPairRoots, Fin.prod_univ_succ,
    Polynomial.eval_prod] at evaluated

def traceOneNonpositivePair : Operator PairBasis :=
  Matrix.diagonal fun index =>
    if index = (0, 0) then 2 else if index = (0, 1) then -1 else 0

theorem unit_trace_does_not_supply_a_positive_density_matrix :
    Matrix.trace traceOneNonpositivePair = 1 /\
      ¬(tangleDefinitionReadout traceOneNonpositivePair singletRoots).SourceFormulaAt := by
  refine ⟨by norm_num [traceOneNonpositivePair, Matrix.trace_diagonal,
    Fintype.sum_prod_type, Fin.sum_univ_two], ?_⟩
  intro source
  have density := (original_matrix_readout_retains_actual_spectrum _ _ source).1
  have diagonal := density.1.diag_nonneg (i := (0, 1))
  norm_num [traceOneNonpositivePair] at diagonal

def ghzVector : Basis -> Complex :=
  tensorKet (tensorKet ketZero ketZero) ketZero +
    tensorKet (tensorKet ketOne ketOne) ketOne

def ghzDensity : Operator Basis := (1 / 2 : Real) • outer ghzVector

theorem ghz_isDensity : IsDensity ghzDensity := by
  apply scaled_outer_isDensity
  · norm_num
  · norm_num [ghzVector, tensorKet, ketZero, ketOne,
      Fintype.sum_prod_type, Fin.sum_univ_two]

theorem ghz_reduction_is_classical_product_mixture :
    partialTraceRight ghzDensity = classicalPair := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [partialTraceRight, ghzDensity, ghzVector, tensorKet,
      classicalPair, classicalPairMixture, ProductMixture.matrix,
      zeroState, oneState, outer, ketZero, ketOne, Matrix.vecMulVec_apply,
      Fin.sum_univ_two, Complex.real_smul]

theorem ghz_reduced_pair_is_separable_with_mixed_marginal :
    IsDensity ghzDensity /\ Separable (partialTraceRight ghzDensity) /\
      vonNeumannEntropy (partialTraceRight (partialTraceRight ghzDensity)) =
        Real.log 2 /\ ¬IsPure (partialTraceRight ghzDensity) := by
  rw [ghz_reduction_is_classical_product_mixture, classicalPair_marginals.1]
  exact ⟨ghz_isDensity, classicalPair_separable,
    maximallyMixedQubit_entropy, classicalPair_not_pure⟩

theorem ghz_reduction_realizes_zero_two_qubit_tangle :
    IsDensity ghzDensity /\
      SpectralRootsAt (partialTraceRight ghzDensity) classicalPairRoots /\
        (tangleDefinitionReadout (partialTraceRight ghzDensity)
          classicalPairRoots).SourceFormulaAt /\
          tangleFromRoots classicalPairRoots = 0 /\
            Separable (partialTraceRight ghzDensity) := by
  rw [ghz_reduction_is_classical_product_mixture]
  exact ⟨ghz_isDensity, classical_pair_has_zero_source_tangle⟩

def singletWithThirdQubit : Operator Basis := singlet ⊗ₖ zeroState

theorem singlet_with_third_qubit_realizes_shared_entanglement :
    IsPure singletWithThirdQubit /\
      partialTraceRight singletWithThirdQubit = singlet /\
        (pptContext singletWithThirdQubit bellPairVector).EstablishedBipartiteEntanglementAt
          (pptContext singletWithThirdQubit bellPairVector).selectedModel := by
  have pure := product_isPure singlet_isPure zeroState_isPure
  have reduction : partialTraceRight singletWithThirdQubit = singlet := by
    rw [singletWithThirdQubit, partialTraceRight_product, zeroState_isDensity.2, one_smul]
  refine ⟨pure, reduction,
    positive_matrix_witness_establishes_shared_entanglement _ _ pure.1 ?_⟩
  rw [reduction, singlet_has_positive_pptWitness]
  norm_num

end

end FiniteThreeQubit

end PhysicsLogic.Papers.CoffmanKunduWootters2000
