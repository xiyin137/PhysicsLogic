import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PhysicsLogic.Framework.SupersymmetricVacuumEnergy

/-!
# Formal Logic of Witten's 1981 Dynamical Supersymmetry-Breaking Analysis

This module parses the principal logical routes of Witten's original
*Dynamical Breaking of Supersymmetry*. It distinguishes the exact
global-supersymmetry vacuum criterion, finite-order perturbative protection,
two lower-dimensional nonperturbative examples, four-dimensional zero-mode
obstructions, gravitational-instanton conditions, a strong-coupling
technicolor proposal, and the paper's explicit statement that no realistic
four-dimensional mechanism was established.

A common-domain operator refinement derives the Hamiltonian-square criterion
from actual symmetric charges and a normalized-state representation. Physical
operator-domain adequacy and ground-state attainment remain explicit inputs.
Current-algebra arguments, superspace nonrenormalization, normalizability
analysis, instanton determinants, zero-mode counting, and strong-coupling
dynamics remain named proposition-valued calculation hypotheses with exact
outputs consumed by checked Lean theorems.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenDynamicalBreaking1981

universe
  uState uRegime uSupercharge uFermion uAuxiliary
  uInstanton uEffectiveOperator

inductive AuxiliaryKind where
  | matterF
  | gaugeD
deriving DecidableEq, Repr

inductive ApproximationStage where
  | tree
  | finitePerturbative
  | exact
deriving DecidableEq, Repr

/-- Equations (5)-(7) distinguish the Goldstino pole from derivative coupling. -/
structure GoldstinoCurrentFormulaReadout where
  vacuumEnergyDensityValue : Real
  nonderivativeCouplingValue : Real
  derivativeCouplingCoefficient : Real
  derivativeMatrixElementAt : Real -> Real
  currentTwoPointFalloffPower : Nat
  currentAlgebraSurfaceResidue : Real

namespace GoldstinoCurrentFormulaReadout

def EquationSevenVacuumCouplingAt
    (readout : GoldstinoCurrentFormulaReadout) : Prop :=
  readout.vacuumEnergyDensityValue =
    readout.nonderivativeCouplingValue ^ 2

def DerivativeCurrentMatrixElementAt
    (readout : GoldstinoCurrentFormulaReadout) : Prop :=
  ∀ momentum : Real,
    readout.derivativeMatrixElementAt momentum =
      readout.derivativeCouplingCoefficient * momentum

def GoldstinoSurfaceTermAt
    (readout : GoldstinoCurrentFormulaReadout) : Prop :=
  readout.currentTwoPointFalloffPower = 3 ∧
    readout.currentAlgebraSurfaceResidue =
        readout.nonderivativeCouplingValue ^ 2 ∧
      readout.vacuumEnergyDensityValue =
        readout.currentAlgebraSurfaceResidue

def SourceFormulaAt
    (readout : GoldstinoCurrentFormulaReadout) : Prop :=
  0 < readout.vacuumEnergyDensityValue ∧
    readout.EquationSevenVacuumCouplingAt ∧
      readout.DerivativeCurrentMatrixElementAt ∧
        readout.GoldstinoSurfaceTermAt

theorem positive_vacuum_energy_requires_nonderivative_goldstino_coupling
    (readout : GoldstinoCurrentFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.nonderivativeCouplingValue ≠ 0 := by
  intro vanishing
  have energy := formula.2.1
  change readout.vacuumEnergyDensityValue =
    readout.nonderivativeCouplingValue ^ 2 at energy
  rw [vanishing] at energy
  norm_num at energy
  linarith [formula.1]

theorem derivative_current_coupling_vanishes_at_zero_momentum
    (readout : GoldstinoCurrentFormulaReadout)
    (derivative : readout.DerivativeCurrentMatrixElementAt) :
    readout.derivativeMatrixElementAt 0 = 0 := by
  simpa using derivative 0

noncomputable def originalGoldstinoCurrentReadout :
    GoldstinoCurrentFormulaReadout where
  vacuumEnergyDensityValue := 4
  nonderivativeCouplingValue := 2
  derivativeCouplingCoefficient := 3
  derivativeMatrixElementAt := fun momentum => 3 * momentum
  currentTwoPointFalloffPower := 3
  currentAlgebraSurfaceResidue := 4

theorem original_goldstino_current_formula_is_nonvacuously_realized :
    originalGoldstinoCurrentReadout.SourceFormulaAt := by
  norm_num [SourceFormulaAt, EquationSevenVacuumCouplingAt,
    DerivativeCurrentMatrixElementAt, GoldstinoSurfaceTermAt,
    originalGoldstinoCurrentReadout]

end GoldstinoCurrentFormulaReadout

/-- The two Pauli-spin components in the paper's supersymmetric mechanics. -/
inductive QuantumMechanicsSpinComponent where
  | up
  | down
deriving DecidableEq, Repr

inductive QuantumMechanicsPauliAxis where
  | sigmaOne
  | sigmaTwo
  | sigmaThree
deriving DecidableEq, Repr

inductive QuantumMechanicsAsymptoticTail where
  | positiveInfinity
  | negativeInfinity
deriving DecidableEq, Repr

def quantumMechanicsSpinEigenvalue :
    QuantumMechanicsSpinComponent -> Real
  | .up => 1
  | .down => -1

/-- Equations (28)-(31) for an arbitrary two-zero superpotential. -/
structure SupersymmetricQuantumMechanicsFormulaReadout where
  planckConstantValue : Real
  positiveZeroLocation : Real
  superpotentialValueAt : Real -> Real
  superpotentialDerivativeValueAt : Real -> Real
  primitiveValueAt : Real -> Real
  firstSuperchargeMomentumAxis : QuantumMechanicsPauliAxis
  firstSuperchargePotentialAxis : QuantumMechanicsPauliAxis
  secondSuperchargeMomentumAxis : QuantumMechanicsPauliAxis
  secondSuperchargePotentialAxis : QuantumMechanicsPauliAxis
  firstSuperchargeMomentumCoefficient : Real
  firstSuperchargePotentialCoefficient : Real
  secondSuperchargeMomentumCoefficient : Real
  secondSuperchargePotentialCoefficient : Real
  hamiltonianSpinAxis : QuantumMechanicsPauliAxis
  hamiltonianValueAt : Real -> Real -> QuantumMechanicsSpinComponent -> Real
  zeroModeLogarithmicDerivativeAt : QuantumMechanicsSpinComponent -> Real -> Real
  zeroModeExponentValueAt : QuantumMechanicsSpinComponent -> Real -> Real
  superpotentialTailSignAt : QuantumMechanicsAsymptoticTail -> Int
  asymptoticPrimitiveMagnitude : Real
  tailLeadingExponentCoefficientAt :
    QuantumMechanicsSpinComponent -> QuantumMechanicsAsymptoticTail -> Real
  classicalZeroCount : Nat

namespace SupersymmetricQuantumMechanicsFormulaReadout

/-- `Q1=(sigma1 p+sigma2 W)/2`, `Q2=(sigma2 p-sigma1 W)/2`. -/
def EquationTwentyEightSuperchargesAt
    (readout : SupersymmetricQuantumMechanicsFormulaReadout) : Prop :=
  readout.firstSuperchargeMomentumAxis = .sigmaOne ∧
    readout.firstSuperchargePotentialAxis = .sigmaTwo ∧
      readout.secondSuperchargeMomentumAxis = .sigmaTwo ∧
        readout.secondSuperchargePotentialAxis = .sigmaOne ∧
          readout.firstSuperchargeMomentumCoefficient = (1 / 2 : Real) ∧
            readout.firstSuperchargePotentialCoefficient = (1 / 2 : Real) ∧
              readout.secondSuperchargeMomentumCoefficient = (1 / 2 : Real) ∧
                readout.secondSuperchargePotentialCoefficient = -(1 / 2 : Real)

/-- `H=(p^2+W(x)^2+hbar sigma3 W'(x))/2`. -/
def EquationTwentyNineHamiltonianAt
    (readout : SupersymmetricQuantumMechanicsFormulaReadout) : Prop :=
  readout.hamiltonianSpinAxis = .sigmaThree ∧
    ∀ position momentum component,
      readout.hamiltonianValueAt position momentum component =
        (momentum ^ 2 + readout.superpotentialValueAt position ^ 2 +
          readout.planckConstantValue *
            quantumMechanicsSpinEigenvalue component *
              readout.superpotentialDerivativeValueAt position) / 2

def TwoZeroSuperpotentialAt
    (readout : SupersymmetricQuantumMechanicsFormulaReadout) : Prop :=
  0 < readout.positiveZeroLocation ∧
    readout.classicalZeroCount = 2 ∧
      readout.superpotentialValueAt readout.positiveZeroLocation = 0 ∧
        readout.superpotentialValueAt (-readout.positiveZeroLocation) = 0 ∧
          (∀ bound : Nat, ∃ sample : Nat,
            (bound : Real) <
                |readout.superpotentialValueAt (sample : Real)| ∧
              (bound : Real) <
                |readout.superpotentialValueAt (-(sample : Real))|) ∧
            readout.superpotentialTailSignAt .positiveInfinity =
                readout.superpotentialTailSignAt .negativeInfinity ∧
              (readout.superpotentialTailSignAt .positiveInfinity = 1 ∨
                readout.superpotentialTailSignAt .positiveInfinity = -1) ∧
                (∃ threshold : Nat, ∀ sample : Nat,
                  threshold ≤ sample →
                    0 < (readout.superpotentialTailSignAt .positiveInfinity : Real) *
                        readout.superpotentialValueAt (sample : Real) ∧
                      0 < (readout.superpotentialTailSignAt .negativeInfinity : Real) *
                        readout.superpotentialValueAt (-(sample : Real))) ∧
                  ∀ position : Real,
                    HasDerivAt readout.superpotentialValueAt
                      (readout.superpotentialDerivativeValueAt position) position

/-- Equation (30) is the spin-resolved zero-mode logarithmic derivative. -/
def EquationThirtyZeroModeDifferentialAt
    (readout : SupersymmetricQuantumMechanicsFormulaReadout) : Prop :=
  ∀ component position,
    readout.zeroModeLogarithmicDerivativeAt component position =
      quantumMechanicsSpinEigenvalue component *
        readout.superpotentialValueAt position /
          readout.planckConstantValue

/-- A sufficient tail bound on the actual primitive, not a label for its leading coefficient. -/
def PrimitiveTailGrowthAt (readout : SupersymmetricQuantumMechanicsFormulaReadout) : Prop :=
  ∃ threshold : Real, 0 ≤ threshold ∧ ∀ position, threshold < position ->
    readout.asymptoticPrimitiveMagnitude * position ≤
      (readout.superpotentialTailSignAt .positiveInfinity : Real) *
        readout.primitiveValueAt position ∧
    readout.asymptoticPrimitiveMagnitude * position ≤
      -(readout.superpotentialTailSignAt .negativeInfinity : Real) *
        readout.primitiveValueAt (-position)

/-- Equation (31) uses an arbitrary integral of `W`, not a fixed polynomial. -/
def EquationThirtyOneZeroModeTailsAt
    (readout : SupersymmetricQuantumMechanicsFormulaReadout) : Prop :=
  0 < readout.asymptoticPrimitiveMagnitude ∧
    readout.primitiveValueAt 0 = 0 ∧
      (∀ position : Real,
        HasDerivAt readout.primitiveValueAt
          (readout.superpotentialValueAt position) position) ∧
        (∀ component position,
          readout.zeroModeExponentValueAt component position =
            quantumMechanicsSpinEigenvalue component *
              readout.primitiveValueAt position /
                readout.planckConstantValue) ∧
          readout.tailLeadingExponentCoefficientAt .up .positiveInfinity =
              (readout.superpotentialTailSignAt .positiveInfinity : Real) *
                readout.asymptoticPrimitiveMagnitude /
                  readout.planckConstantValue ∧
            readout.tailLeadingExponentCoefficientAt .up .negativeInfinity =
                -(readout.superpotentialTailSignAt .negativeInfinity : Real) *
                  readout.asymptoticPrimitiveMagnitude /
                    readout.planckConstantValue ∧
              readout.tailLeadingExponentCoefficientAt .down .positiveInfinity =
                  -(readout.superpotentialTailSignAt .positiveInfinity : Real) *
                    readout.asymptoticPrimitiveMagnitude /
                      readout.planckConstantValue ∧
                readout.tailLeadingExponentCoefficientAt .down .negativeInfinity =
                  (readout.superpotentialTailSignAt .negativeInfinity : Real) *
                    readout.asymptoticPrimitiveMagnitude /
                      readout.planckConstantValue ∧
                  readout.PrimitiveTailGrowthAt

def scalarZeroModeData (readout : SupersymmetricQuantumMechanicsFormulaReadout) :
    PhysicsLogic.Framework.ScalarSupersymmetricZeroMode.Data where
  planck := readout.planckConstantValue
  potential := readout.superpotentialValueAt
  primitive := readout.primitiveValueAt

def SpinComponentNormalizableAt
    (readout : SupersymmetricQuantumMechanicsFormulaReadout)
    (component : QuantumMechanicsSpinComponent) : Prop :=
  ∃ wave : Real -> Complex,
    readout.scalarZeroModeData.NormalizableZeroModeAt
      (quantumMechanicsSpinEigenvalue component) wave

def SourceFormulaAt
    (readout : SupersymmetricQuantumMechanicsFormulaReadout) : Prop :=
  0 < readout.planckConstantValue ∧
    readout.EquationTwentyEightSuperchargesAt ∧
      readout.EquationTwentyNineHamiltonianAt ∧
        readout.TwoZeroSuperpotentialAt ∧
          readout.EquationThirtyZeroModeDifferentialAt ∧
            readout.EquationThirtyOneZeroModeTailsAt

theorem the_source_primitive_realizes_the_shared_first_order_zero_mode_equation
    (readout : SupersymmetricQuantumMechanicsFormulaReadout)
    (source : readout.SourceFormulaAt) : readout.scalarZeroModeData.PrimitiveAt := by
  rcases source.2.2.2.2.2 with ⟨_, _, derivative, _⟩
  exact ⟨source.1, derivative⟩

theorem the_source_exponents_are_the_actual_integrating_factors
    (readout : SupersymmetricQuantumMechanicsFormulaReadout)
    (source : readout.SourceFormulaAt) (component : QuantumMechanicsSpinComponent)
    (position : Real) :
    readout.scalarZeroModeData.exponent (quantumMechanicsSpinEigenvalue component) position =
      readout.zeroModeExponentValueAt component position := by
  rcases source.2.2.2.2.2 with ⟨_, primitiveZero, _, exponent, _⟩
  rw [exponent component position]
  simp [scalarZeroModeData, PhysicsLogic.Framework.ScalarSupersymmetricZeroMode.Data.exponent,
    primitiveZero]

theorem actual_primitive_tails_obstruct_both_normalizable_spin_components
    (readout : SupersymmetricQuantumMechanicsFormulaReadout)
    (source : readout.SourceFormulaAt)
    (component : QuantumMechanicsSpinComponent) :
    readout.scalarZeroModeData.NonvacuousZeroModeObstructionAt
      (quantumMechanicsSpinEigenvalue component) := by
  have primitive := readout.the_source_primitive_realizes_the_shared_first_order_zero_mode_equation source
  rcases source.2.2.2.1 with
    ⟨_, _, _, _, _, sameSigns, signAlternative, _, _⟩
  rcases source.2.2.2.2.2 with
    ⟨positiveMagnitude, primitiveZero, _, _, _, _, _, _, threshold, thresholdNonnegative, tails⟩
  have positiveTail (position : Real) (beyond : threshold < position) :
      0 < readout.asymptoticPrimitiveMagnitude * position :=
    mul_pos positiveMagnitude (lt_of_le_of_lt thresholdNonnegative beyond)
  cases component with
  | up =>
      rcases signAlternative with positiveSign | negativeSign
      · apply readout.scalarZeroModeData.a_nondecaying_positive_tail_excludes_normalizable_zero_modes
          primitive _ threshold
        intro position beyond
        have bound := (tails position beyond).1
        rw [positiveSign] at bound
        norm_num only [Int.cast_one, one_mul] at bound
        simp only [scalarZeroModeData, PhysicsLogic.Framework.ScalarSupersymmetricZeroMode.Data.exponent,
          quantumMechanicsSpinEigenvalue, primitiveZero, sub_zero, one_mul]
        exact div_nonneg (le_of_lt (lt_of_lt_of_le (positiveTail position beyond) bound)) source.1.le
      · apply readout.scalarZeroModeData.a_nondecaying_negative_tail_excludes_normalizable_zero_modes
          primitive _ (-threshold)
        intro position beyond
        have reflected : threshold < -position := by linarith
        have bound := (tails (-position) reflected).2
        rw [←sameSigns, negativeSign] at bound
        norm_num at bound
        change -(readout.asymptoticPrimitiveMagnitude * position) ≤
          (1 : Real) * readout.primitiveValueAt position at bound
        rw [one_mul] at bound
        simp only [scalarZeroModeData, PhysicsLogic.Framework.ScalarSupersymmetricZeroMode.Data.exponent,
          quantumMechanicsSpinEigenvalue, primitiveZero, sub_zero, one_mul]
        exact div_nonneg (by nlinarith [positiveTail (-position) reflected]) source.1.le
  | down =>
      rcases signAlternative with positiveSign | negativeSign
      · apply readout.scalarZeroModeData.a_nondecaying_negative_tail_excludes_normalizable_zero_modes
          primitive _ (-threshold)
        intro position beyond
        have reflected : threshold < -position := by linarith
        have bound := (tails (-position) reflected).2
        rw [←sameSigns, positiveSign] at bound
        norm_num only [Int.cast_one, neg_one_mul, neg_neg] at bound
        simp only [scalarZeroModeData, PhysicsLogic.Framework.ScalarSupersymmetricZeroMode.Data.exponent,
          quantumMechanicsSpinEigenvalue, primitiveZero, sub_zero, neg_one_mul]
        exact div_nonneg (le_of_lt (lt_of_lt_of_le (positiveTail (-position) reflected) bound)) source.1.le
      · apply readout.scalarZeroModeData.a_nondecaying_positive_tail_excludes_normalizable_zero_modes
          primitive _ threshold
        intro position beyond
        have bound := (tails position beyond).1
        rw [negativeSign] at bound
        norm_num only [Int.cast_neg, Int.cast_one, neg_one_mul] at bound
        simp only [scalarZeroModeData, PhysicsLogic.Framework.ScalarSupersymmetricZeroMode.Data.exponent,
          quantumMechanicsSpinEigenvalue, primitiveZero, sub_zero, neg_one_mul]
        exact div_nonneg (le_of_lt (lt_of_lt_of_le (positiveTail position beyond) bound)) source.1.le

theorem two_zero_model_has_no_normalizable_zero_energy_spin_component
    (readout : SupersymmetricQuantumMechanicsFormulaReadout)
    (source : readout.SourceFormulaAt)
    (component : QuantumMechanicsSpinComponent) :
    ¬readout.SpinComponentNormalizableAt component := by
  rintro ⟨wave, equation, integrable, nonzero⟩
  have obstruction := readout.actual_primitive_tails_obstruct_both_normalizable_spin_components
    source component
  have zero := obstruction.2.2.2.2 wave equation integrable
  apply nonzero
  exact congrFun zero 0

/-- A quadratic witness instantiates Witten's general argument; it is not his
printed choice of superpotential. -/
noncomputable def quadraticTwoZeroWitnessReadout :
    SupersymmetricQuantumMechanicsFormulaReadout where
  planckConstantValue := 1
  positiveZeroLocation := 1
  superpotentialValueAt := fun position => position ^ 2 - 1
  superpotentialDerivativeValueAt := fun position => 2 * position
  primitiveValueAt := fun position => position ^ 3 / 3 - position
  firstSuperchargeMomentumAxis := .sigmaOne
  firstSuperchargePotentialAxis := .sigmaTwo
  secondSuperchargeMomentumAxis := .sigmaTwo
  secondSuperchargePotentialAxis := .sigmaOne
  firstSuperchargeMomentumCoefficient := 1 / 2
  firstSuperchargePotentialCoefficient := 1 / 2
  secondSuperchargeMomentumCoefficient := 1 / 2
  secondSuperchargePotentialCoefficient := -(1 / 2)
  hamiltonianSpinAxis := .sigmaThree
  hamiltonianValueAt := fun position momentum component =>
    (momentum ^ 2 + (position ^ 2 - 1) ^ 2 +
      quantumMechanicsSpinEigenvalue component * (2 * position)) / 2
  zeroModeLogarithmicDerivativeAt := fun component position =>
    quantumMechanicsSpinEigenvalue component * (position ^ 2 - 1)
  zeroModeExponentValueAt := fun component position =>
    quantumMechanicsSpinEigenvalue component * (position ^ 3 / 3 - position)
  superpotentialTailSignAt := fun _ => 1
  asymptoticPrimitiveMagnitude := 1 / 3
  tailLeadingExponentCoefficientAt := fun component tail =>
    match component, tail with
    | .up, .positiveInfinity => 1 / 3
    | .up, .negativeInfinity => -(1 / 3)
    | .down, .positiveInfinity => -(1 / 3)
    | .down, .negativeInfinity => 1 / 3
  classicalZeroCount := 2

theorem quadratic_two_zero_witness_realizes_original_general_equations :
    quadraticTwoZeroWitnessReadout.SourceFormulaAt := by
  refine ⟨by norm_num [quadraticTwoZeroWitnessReadout], ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [EquationTwentyEightSuperchargesAt,
      quadraticTwoZeroWitnessReadout]
  · refine ⟨rfl, ?_⟩
    intro position momentum component
    simp [quadraticTwoZeroWitnessReadout]
  · refine ⟨by norm_num [quadraticTwoZeroWitnessReadout],
      by norm_num [quadraticTwoZeroWitnessReadout],
      by
        change (1 : Real) ^ 2 - 1 = 0
        norm_num,
      by
        change (-(1 : Real)) ^ 2 - 1 = 0
        norm_num, ?_,
      by norm_num [quadraticTwoZeroWitnessReadout],
      by norm_num [quadraticTwoZeroWitnessReadout], ?_, ?_⟩
    · intro bound
      have nonnegative : 0 ≤ (bound : Real) := Nat.cast_nonneg bound
      have growing : (bound : Real) < ((bound : Real) + 2) ^ 2 - 1 := by
        nlinarith [sq_nonneg (bound : Real)]
      have positive : 0 ≤ ((bound : Real) + 2) ^ 2 - 1 := by
        linarith
      refine ⟨bound + 2, ?_, ?_⟩
      · change (bound : Real) < |((bound + 2 : Nat) : Real) ^ 2 - 1|
        rw [Nat.cast_add, Nat.cast_ofNat, abs_of_nonneg positive]
        exact growing
      · change (bound : Real) < |(-((bound + 2 : Nat) : Real)) ^ 2 - 1|
        rw [neg_sq, Nat.cast_add, Nat.cast_ofNat, abs_of_nonneg positive]
        exact growing
    · refine ⟨2, ?_⟩
      intro sample lower
      have lowerReal : (2 : Real) ≤ (sample : Real) := by
        exact_mod_cast lower
      have positive : 0 < (sample : Real) ^ 2 - 1 := by
        nlinarith [sq_nonneg ((sample : Real) - 2)]
      constructor
      · simpa [quadraticTwoZeroWitnessReadout] using positive
      · simpa [quadraticTwoZeroWitnessReadout, neg_sq] using positive
    · intro position
      change HasDerivAt (fun value : Real => value ^ 2 - 1)
        (2 * position) position
      convert (hasDerivAt_pow 2 position).sub_const (1 : Real) using 1
      ring
  · intro component position
    simp [quadraticTwoZeroWitnessReadout]
  · refine ⟨by norm_num [quadraticTwoZeroWitnessReadout],
      by
        change (0 : Real) ^ 3 / 3 - 0 = 0
        norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro position
      change HasDerivAt (fun value : Real => value ^ 3 / 3 - value)
        (position ^ 2 - 1) position
      convert ((hasDerivAt_pow 3 position).div_const (3 : Real)).sub
        (hasDerivAt_id position) using 1
      ring
    · intro component position
      simp [quadraticTwoZeroWitnessReadout]
    · norm_num [quadraticTwoZeroWitnessReadout]
    · norm_num [quadraticTwoZeroWitnessReadout]
    · norm_num [quadraticTwoZeroWitnessReadout]
    · norm_num [quadraticTwoZeroWitnessReadout]
    · refine ⟨2, by norm_num, ?_⟩
      intro position beyond
      have growing : 4 * position < position ^ 3 := by
        nlinarith [mul_pos (by nlinarith : 0 < position ^ 2 - 4) (by linarith : 0 < position)]
      constructor <;> dsimp [quadraticTwoZeroWitnessReadout] <;> nlinarith

end SupersymmetricQuantumMechanicsFormulaReadout

inductive MonopoleGaugeGroup where
  | suTwo
  | uOne
deriving DecidableEq, Repr

inductive MonopoleVacuumBranch where
  | symmetric
  | higgsed
deriving DecidableEq, Repr

/-- The source's 2+1-dimensional monopole and antimonopole sector. -/
structure MonopoleInstantonFormulaReadout where
  euclideanDimension : Nat
  ultravioletGaugeGroup : MonopoleGaugeGroup
  residualGaugeGroup : MonopoleGaugeGroup
  vacuumBranch : MonopoleVacuumBranch
  gaugeCouplingValue : Real
  yukawaCouplingValue : Real
  higgsVacuumMagnitude : Real
  higgsFieldMagnitudeValue : Real
  scalarPotentialValueAtMagnitude : Real -> Real
  higgsTripletComponentCount : Nat
  masslessGaugeBosonCount : Nat
  masslessFermionCount : Nat
  instantonTopologicalCharge : Int
  antiInstantonTopologicalCharge : Int
  instantonMagneticFluxValue : Real
  antiInstantonMagneticFluxValue : Real
  instantonTopologicalIntegral : Real
  antiInstantonTopologicalIntegral : Real
  covariantMagneticDivergenceValue : Real
  instantonBulkOrderParameterValue : Real
  antiInstantonBulkOrderParameterValue : Real
  instantonFermionZeroModeCount : Nat
  antiInstantonFermionZeroModeCount : Nat
  instantonGauginoZeroModeCount : Nat
  instantonHiggsinoZeroModeCount : Nat
  antiInstantonGauginoZeroModeCount : Nat
  antiInstantonHiggsinoZeroModeCount : Nat
  vacuumInsertionCapacity : Nat
  orderParameterInsertionCapacity : Nat
  orderParameterGauginoInsertionCapacity : Nat
  orderParameterHiggsinoInsertionCapacity : Nat
  undeformedInstantonWeight : Real
  undeformedAntiInstantonWeight : Real
  undeformedSignedOrderParameter : Real
  deformedInstantonWeight : Real
  deformedAntiInstantonWeight : Real
  deformedSignedOrderParameter : Real
  totalDerivativeThetaContribution : Real
  genuineDiscreteBreakingContribution : Real

namespace MonopoleInstantonFormulaReadout

/-- The scalar part of equation (32) has both `phi=0` and `|phi|=a` vacua. -/
def EquationThirtyTwoScalarPotentialAt
    (readout : MonopoleInstantonFormulaReadout) : Prop :=
  0 < readout.yukawaCouplingValue ∧
    ∀ magnitude : Real,
      readout.scalarPotentialValueAtMagnitude magnitude =
        readout.yukawaCouplingValue ^ 2 * magnitude ^ 2 *
          (magnitude ^ 2 - readout.higgsVacuumMagnitude ^ 2) ^ 2 / 2

theorem scalar_potential_has_both_symmetric_and_higgsed_zero_energy_vacua
    (readout : MonopoleInstantonFormulaReadout)
    (potential : readout.EquationThirtyTwoScalarPotentialAt) :
    readout.scalarPotentialValueAtMagnitude 0 = 0 ∧
      readout.scalarPotentialValueAtMagnitude
        readout.higgsVacuumMagnitude = 0 := by
  constructor
  · rw [potential.2 0]
    ring
  · rw [potential.2 readout.higgsVacuumMagnitude]
    ring

def FormulaDomainAt
    (readout : MonopoleInstantonFormulaReadout) : Prop :=
  0 < readout.gaugeCouplingValue ∧
    0 < readout.higgsVacuumMagnitude ∧
      readout.euclideanDimension = 3 ∧
        readout.ultravioletGaugeGroup = .suTwo ∧
          readout.residualGaugeGroup = .uOne ∧
            readout.vacuumBranch = .higgsed ∧
              readout.higgsTripletComponentCount = 3 ∧
                readout.higgsFieldMagnitudeValue = readout.higgsVacuumMagnitude ∧
                  readout.masslessGaugeBosonCount = 1 ∧
                    readout.masslessFermionCount = 1 ∧
                      readout.EquationThirtyTwoScalarPotentialAt

/-- The insertion integral is `(2*pi*a/e)` times monopole number. -/
def OppositeTopologicalChargesAt
    (readout : MonopoleInstantonFormulaReadout) : Prop :=
  readout.instantonTopologicalCharge = 1 ∧
    readout.antiInstantonTopologicalCharge = -1 ∧
      readout.instantonTopologicalIntegral =
          (2 * Real.pi * readout.higgsVacuumMagnitude /
            readout.gaugeCouplingValue) *
              (readout.instantonTopologicalCharge : Real) ∧
        readout.antiInstantonTopologicalIntegral =
          (2 * Real.pi * readout.higgsVacuumMagnitude /
            readout.gaugeCouplingValue) *
              (readout.antiInstantonTopologicalCharge : Real) ∧
          readout.instantonMagneticFluxValue =
            (2 * Real.pi / readout.gaugeCouplingValue) *
              (readout.instantonTopologicalCharge : Real) ∧
            readout.antiInstantonMagneticFluxValue =
              (2 * Real.pi / readout.gaugeCouplingValue) *
                (readout.antiInstantonTopologicalCharge : Real) ∧
              readout.covariantMagneticDivergenceValue = 0 ∧
                readout.instantonBulkOrderParameterValue =
                    readout.higgsVacuumMagnitude *
                      readout.instantonMagneticFluxValue ∧
                  readout.antiInstantonBulkOrderParameterValue =
                    readout.higgsVacuumMagnitude *
                      readout.antiInstantonMagneticFluxValue

def TwoZeroModeSaturationAt
    (readout : MonopoleInstantonFormulaReadout) : Prop :=
  readout.instantonFermionZeroModeCount = 2 ∧
    readout.antiInstantonFermionZeroModeCount = 2 ∧
      readout.instantonGauginoZeroModeCount = 1 ∧
        readout.instantonHiggsinoZeroModeCount = 1 ∧
          readout.antiInstantonGauginoZeroModeCount = 1 ∧
            readout.antiInstantonHiggsinoZeroModeCount = 1 ∧
              readout.vacuumInsertionCapacity = 0 ∧
                readout.orderParameterInsertionCapacity = 2 ∧
                  readout.orderParameterGauginoInsertionCapacity = 1 ∧
                    readout.orderParameterHiggsinoInsertionCapacity = 1

def UndeformedInstantonCancellationAt
    (readout : MonopoleInstantonFormulaReadout) : Prop :=
  0 < readout.undeformedInstantonWeight ∧
    readout.undeformedAntiInstantonWeight =
        readout.undeformedInstantonWeight ∧
      readout.undeformedSignedOrderParameter =
        readout.undeformedInstantonWeight *
            (readout.instantonTopologicalCharge : Real) +
          readout.undeformedAntiInstantonWeight *
            (readout.antiInstantonTopologicalCharge : Real)

def GenuineDiscreteBreakingDeformationAt
    (readout : MonopoleInstantonFormulaReadout) : Prop :=
  0 < readout.deformedInstantonWeight ∧
    0 < readout.deformedAntiInstantonWeight ∧
      readout.deformedInstantonWeight ≠
          readout.deformedAntiInstantonWeight ∧
        readout.deformedSignedOrderParameter =
          readout.deformedInstantonWeight *
              (readout.instantonTopologicalCharge : Real) +
            readout.deformedAntiInstantonWeight *
              (readout.antiInstantonTopologicalCharge : Real) ∧
          readout.totalDerivativeThetaContribution = 0 ∧
            readout.genuineDiscreteBreakingContribution ≠ 0

def SourceZeroModeFormulaAt
    (readout : MonopoleInstantonFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.OppositeTopologicalChargesAt ∧
      readout.TwoZeroModeSaturationAt ∧
        readout.UndeformedInstantonCancellationAt

def SourceDeformationFormulaAt
    (readout : MonopoleInstantonFormulaReadout) : Prop :=
  readout.SourceZeroModeFormulaAt ∧
    readout.GenuineDiscreteBreakingDeformationAt

theorem two_zero_modes_forbid_vacuum_but_saturate_bilinear
    (readout : MonopoleInstantonFormulaReadout)
    (zeroModes : readout.TwoZeroModeSaturationAt) :
    readout.vacuumInsertionCapacity <
        readout.instantonFermionZeroModeCount ∧
      readout.orderParameterInsertionCapacity =
        readout.instantonFermionZeroModeCount := by
  rcases zeroModes with
    ⟨instanton, _antiInstanton, _gaugino, _higgsino,
      _antiGaugino, _antiHiggsino, vacuum, insertion, _, _⟩
  omega

theorem opposite_monopoles_cancel_before_discrete_deformation
    (readout : MonopoleInstantonFormulaReadout)
    (charges : readout.OppositeTopologicalChargesAt)
    (cancellation : readout.UndeformedInstantonCancellationAt) :
    readout.undeformedSignedOrderParameter = 0 := by
  rw [cancellation.2.2, charges.1, charges.2.1, cancellation.2.1]
  ring

theorem unequal_deformed_weights_generate_nonzero_order_parameter
    (readout : MonopoleInstantonFormulaReadout)
    (charges : readout.OppositeTopologicalChargesAt)
    (deformation : readout.GenuineDiscreteBreakingDeformationAt) :
    readout.deformedSignedOrderParameter ≠ 0 := by
  intro vanishing
  rw [deformation.2.2.2.1, charges.1, charges.2.1] at vanishing
  have equalWeights :
      readout.deformedInstantonWeight =
        readout.deformedAntiInstantonWeight := by
    norm_num at vanishing
    linarith
  exact deformation.2.2.1 equalWeights

noncomputable def originalMonopoleInstantonReadout :
    MonopoleInstantonFormulaReadout where
  euclideanDimension := 3
  ultravioletGaugeGroup := .suTwo
  residualGaugeGroup := .uOne
  vacuumBranch := .higgsed
  gaugeCouplingValue := 2
  yukawaCouplingValue := 1
  higgsVacuumMagnitude := 1
  higgsFieldMagnitudeValue := 1
  scalarPotentialValueAtMagnitude := fun magnitude =>
    magnitude ^ 2 * (magnitude ^ 2 - 1) ^ 2 / 2
  higgsTripletComponentCount := 3
  masslessGaugeBosonCount := 1
  masslessFermionCount := 1
  instantonTopologicalCharge := 1
  antiInstantonTopologicalCharge := -1
  instantonMagneticFluxValue := Real.pi
  antiInstantonMagneticFluxValue := -Real.pi
  instantonTopologicalIntegral := Real.pi
  antiInstantonTopologicalIntegral := -Real.pi
  covariantMagneticDivergenceValue := 0
  instantonBulkOrderParameterValue := Real.pi
  antiInstantonBulkOrderParameterValue := -Real.pi
  instantonFermionZeroModeCount := 2
  antiInstantonFermionZeroModeCount := 2
  instantonGauginoZeroModeCount := 1
  instantonHiggsinoZeroModeCount := 1
  antiInstantonGauginoZeroModeCount := 1
  antiInstantonHiggsinoZeroModeCount := 1
  vacuumInsertionCapacity := 0
  orderParameterInsertionCapacity := 2
  orderParameterGauginoInsertionCapacity := 1
  orderParameterHiggsinoInsertionCapacity := 1
  undeformedInstantonWeight := 1
  undeformedAntiInstantonWeight := 1
  undeformedSignedOrderParameter := 0
  deformedInstantonWeight := 2
  deformedAntiInstantonWeight := 1
  deformedSignedOrderParameter := 1
  totalDerivativeThetaContribution := 0
  genuineDiscreteBreakingContribution := 1

theorem original_monopole_and_deformation_formulas_are_nonvacuously_realized :
    originalMonopoleInstantonReadout.SourceDeformationFormulaAt := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [FormulaDomainAt, EquationThirtyTwoScalarPotentialAt,
      originalMonopoleInstantonReadout]
  · unfold OppositeTopologicalChargesAt
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩ <;>
      dsimp [originalMonopoleInstantonReadout] <;> ring
  · norm_num [TwoZeroModeSaturationAt, originalMonopoleInstantonReadout]
  · norm_num [UndeformedInstantonCancellationAt,
      originalMonopoleInstantonReadout]
  · unfold GenuineDiscreteBreakingDeformationAt
    refine ⟨by norm_num [originalMonopoleInstantonReadout],
      by norm_num [originalMonopoleInstantonReadout],
      by norm_num [originalMonopoleInstantonReadout], ?_,
      by norm_num [originalMonopoleInstantonReadout],
      by norm_num [originalMonopoleInstantonReadout]⟩
    dsimp [originalMonopoleInstantonReadout]
    norm_num

end MonopoleInstantonFormulaReadout

/--
Paper-local semantic data. The fields record physical objects, regimes, and
proposition-valued relations; none contains proofs of the paper's desired
conclusions.
-/
structure DynamicalBreakingFramework
    (State : Type uState)
    (Regime : Type uRegime)
    (Supercharge : Type uSupercharge)
    (Fermion : Type uFermion)
    (Auxiliary : Type uAuxiliary)
    (Instanton : Type uInstanton)
    (EffectiveOperator : Type uEffectiveOperator) where
  globalVacuumRegime : Regime
  treeLevelRegime : Regime
  finiteOrderRegime : Regime
  exactQuantumMechanicsRegime : Regime
  threeDimensionalRegime : Regime
  fourDimensionalGUTRegime : Regime
  pureSupergravityRegime : Regime
  gravityMatterRegime : Regime
  technicolorRegime : Regime

  selectedGroundState : Regime → State
  admissibleState : State → Regime → Prop
  stateEnergy : State → Regime → Real
  groundStateEnergy : Regime → Real
  superchargeAnnihilates : Supercharge → State → Regime → Prop

  vacuumEnergyDensity : Regime → Real
  masslessFermion : Fermion → Regime → Prop
  neutralFermion : Fermion → Regime → Prop
  supercurrentCreatesDerivatively : Fermion → Regime → Prop
  supercurrentCreatesNonDerivatively : Fermion → Regime → Prop
  goldstinoCouplingSquared : Fermion → Regime → Real
  goldstinoCurrentFormulaReadout : GoldstinoCurrentFormulaReadout
  goldstinoCurrentFormulaRepresentsAt :
    GoldstinoCurrentFormulaReadout -> Fermion -> Regime -> Prop
  quantumMechanicsFormulaReadout :
    SupersymmetricQuantumMechanicsFormulaReadout
  quantumMechanicsFormulaRepresentsAt :
    SupersymmetricQuantumMechanicsFormulaReadout -> Regime -> Prop
  monopoleInstantonFormulaReadout : MonopoleInstantonFormulaReadout
  monopoleInstantonFormulaRepresentsAt :
    MonopoleInstantonFormulaReadout -> Instanton -> Instanton ->
      Regime -> Prop

  auxiliaryKind : Auxiliary → AuxiliaryKind
  auxiliaryHasVacuumExpectation : Auxiliary → Regime → Prop
  gaugeGroupSemisimpleAt : Regime → Prop
  fundamentalUOneFactorAt : Regime → Prop
  fullSuperspaceOperatorsOnlyAt : Regime → Prop
  chiralSuperspaceOperatorGeneratedAt : Regime → Prop
  loopGeneratedDTermAt : Regime → Prop

  quantumMechanicsSuperpotentialZeroCount : Nat
  quantumMechanicsInvariantStateCount : ApproximationStage → Nat
  perturbativeVacuumEnergyZeroAtOrder : Nat → Prop
  tunnelingConnectsDistinctClassicalZerosAt : Regime → Prop

  instanton : Instanton
  antiInstanton : Instanton
  fermionZeroModeCount : Instanton → Nat
  topologicalCharge : Instanton → Int
  contributesToVacuumAmplitude : Instanton → Prop
  contributesNontriviallyToOrderParameter : Instanton → Prop
  instantonContributionsCancelAt : Regime → Prop
  discreteSpacetimeSymmetryPreservedAt : Regime → Prop
  discreteSymmetryBreakingDeformationAt : Regime → Prop
  supersymmetryOrderParameterNonzeroAt : Regime → Prop

  masslessNeutralFermionExistsAt : Regime → Prop
  lowDimensionInvariantOperatorExistsAt : Regime → Prop
  lowDimensionOperatorAbsentAtFiniteOrders : Regime → Prop
  lowDimensionOperatorGeneratedNonperturbativelyAt : Regime → Prop
  hierarchyScaleNumericallyReasonableAt : Regime → Prop
  targetBreakingMatrixElementNonzeroAt : Regime → Prop
  targetInsertionZeroModeCapacity : Regime → Nat
  threeFermionChannel : EffectiveOperator
  brokenGaugeInstanton : Instanton
  unbrokenGaugeInstanton : Instanton
  reasonablySimpleFourDimensionalModelScopeAt : Regime → Prop
  supercurrentCouplesToThreeFermionChannelAt :
    EffectiveOperator → Regime → Prop
  threeFermionChannelWouldAbsorbThreeZeroModesAt :
    EffectiveOperator → Regime → Prop
  simpleModelAnalysisAppearsToExcludeThreeFermionCouplingAt :
    EffectiveOperator → Regime → Prop
  instantonLiesInBrokenGaugePartAt : Instanton → Regime → Prop
  instantonLiesInUnbrokenGaugeSymmetryAt : Instanton → Regime → Prop
  twoSuperchargesAnnihilateInstantonAt : Instanton → Regime → Prop
  unbrokenGaugeInstantonDynamicsDeferredAt : Regime → Prop

  asymptoticallyEuclideanInstantonExistsAt : Regime → Prop
  selfDualGravitationalInstantonExistsAt : Regime → Prop
  gravitationalInstantonZeroModeCountAt : Regime → Nat
  masslessSpinHalfForSuperHiggsExistsAt : Regime → Prop
  raritaSchwingerFieldMassiveAt : Regime → Prop
  localSupersymmetryBrokenAt : Regime → Prop

  strongGaugeDynamicsAt : Regime → Prop
  boundGoldstinoExistsAt : Regime → Prop
  electroweakSymmetryBrokenAt : Regime → Prop
  chiralSymmetryBrokenAt : Regime → Prop
  fermionBilinearOrderParameterNonzeroAt : Regime → Prop
  scalarBilinearOrderParameterNonzeroAt : Regime → Prop

  paperAssessmentRegime : Regime
  realisticFourDimensionalMechanismEstablishedAt : Regime → Prop
  discussionIsQualitativeAt : Regime → Prop
  globalBreakingWithZeroVacuumEnergyPossibleAt : Regime → Prop
  supergravityBreakingWithZeroVacuumEnergyPossibleAt : Regime → Prop

namespace DynamicalBreakingFramework

variable
  {State : Type uState}
  {Regime : Type uRegime}
  {Supercharge : Type uSupercharge}
  {Fermion : Type uFermion}
  {Auxiliary : Type uAuxiliary}
  {Instanton : Type uInstanton}
  {EffectiveOperator : Type uEffectiveOperator}

local notation "PaperFramework" =>
  DynamicalBreakingFramework
    State Regime Supercharge Fermion Auxiliary Instanton EffectiveOperator

def SelectedGoldstinoCurrentFormulaAt
    (framework : PaperFramework)
    (fermion : Fermion) (regime : Regime) : Prop :=
  framework.goldstinoCurrentFormulaRepresentsAt
      framework.goldstinoCurrentFormulaReadout fermion regime ∧
    framework.goldstinoCurrentFormulaReadout.vacuumEnergyDensityValue =
        framework.vacuumEnergyDensity regime ∧
      framework.goldstinoCurrentFormulaReadout.nonderivativeCouplingValue ^ 2 =
          framework.goldstinoCouplingSquared fermion regime ∧
        framework.goldstinoCurrentFormulaReadout.SourceFormulaAt

def SelectedQuantumMechanicsFormulaAt
    (framework : PaperFramework) : Prop :=
  framework.quantumMechanicsFormulaRepresentsAt
      framework.quantumMechanicsFormulaReadout
        framework.exactQuantumMechanicsRegime ∧
    framework.quantumMechanicsFormulaReadout.classicalZeroCount =
        framework.quantumMechanicsSuperpotentialZeroCount ∧
      framework.quantumMechanicsFormulaReadout.SourceFormulaAt

def SelectedMonopoleZeroModeFormulaAt
    (framework : PaperFramework) : Prop :=
  framework.monopoleInstantonFormulaRepresentsAt
      framework.monopoleInstantonFormulaReadout
        framework.instanton framework.antiInstanton
          framework.threeDimensionalRegime ∧
    framework.monopoleInstantonFormulaReadout.instantonFermionZeroModeCount =
        framework.fermionZeroModeCount framework.instanton ∧
      framework.monopoleInstantonFormulaReadout.antiInstantonFermionZeroModeCount =
          framework.fermionZeroModeCount framework.antiInstanton ∧
        framework.monopoleInstantonFormulaReadout.instantonTopologicalCharge =
            framework.topologicalCharge framework.instanton ∧
          framework.monopoleInstantonFormulaReadout.antiInstantonTopologicalCharge =
              framework.topologicalCharge framework.antiInstanton ∧
            framework.monopoleInstantonFormulaReadout.SourceZeroModeFormulaAt

def SelectedMonopoleDeformationFormulaAt
    (framework : PaperFramework) : Prop :=
  framework.SelectedMonopoleZeroModeFormulaAt ∧
    framework.monopoleInstantonFormulaReadout.GenuineDiscreteBreakingDeformationAt

def SupersymmetricStateAt
    (framework : PaperFramework)
    (state : State) (regime : Regime) : Prop :=
  ∀ charge, framework.superchargeAnnihilates charge state regime

def HasSupersymmetricStateAt
    (framework : PaperFramework) (regime : Regime) : Prop :=
  ∃ state,
    framework.admissibleState state regime ∧
      framework.SupersymmetricStateAt state regime

def HasZeroEnergyStateAt
    (framework : PaperFramework) (regime : Regime) : Prop :=
  ∃ state,
    framework.admissibleState state regime ∧
      framework.stateEnergy state regime = 0

def IsGroundStateAt
    (framework : PaperFramework)
    (state : State) (regime : Regime) : Prop :=
  framework.admissibleState state regime ∧
    ∀ candidate,
      framework.admissibleState candidate regime →
        framework.stateEnergy state regime ≤
          framework.stateEnergy candidate regime

/--
Witten's global criterion: supersymmetry is broken precisely when no
supersymmetrically invariant state exists.
-/
def SupersymmetryBrokenAt
    (framework : PaperFramework) (regime : Regime) : Prop :=
  ¬framework.HasSupersymmetricStateAt regime

/--
Exact output of the Hamiltonian-as-a-sum-of-squares calculation.
-/
def HamiltonianSquareCalculation
    (framework : PaperFramework) (regime : Regime) : Prop :=
  ∀ state,
    framework.admissibleState state regime →
      0 ≤ framework.stateEnergy state regime ∧
        (framework.stateEnergy state regime = 0 ↔
          framework.SupersymmetricStateAt state regime)

/--
The selected ground state exists in the represented state domain and realizes
the paper's ground-state energy.
-/
def GroundStateCalculation
    (framework : PaperFramework) (regime : Regime) : Prop :=
  framework.IsGroundStateAt
      (framework.selectedGroundState regime) regime ∧
    framework.stateEnergy
        (framework.selectedGroundState regime) regime =
      framework.groundStateEnergy regime

/--
The paper-local bidirectional vacuum criterion. This stronger converse route
is used by Witten's 1981 breaking argument but is not part of the shared
two-paper vacuum-energy framework.
-/
def GlobalVacuumEnergyCriterionAt
    (framework : PaperFramework) (regime : Regime) : Prop :=
  (framework.HasZeroEnergyStateAt regime ↔
      framework.groundStateEnergy regime = 0) ∧
    (framework.SupersymmetryBrokenAt regime ↔
      framework.groundStateEnergy regime ≠ 0)

def GroundEnergyEqualsVacuumEnergyDensity
    (framework : PaperFramework) (regime : Regime) : Prop :=
  framework.groundStateEnergy regime =
    framework.vacuumEnergyDensity regime

/--
The paper's physical Goldstino criterion. A massless neutral fermion is not
enough: the supercurrent must create it through the nonderivative coupling
that contributes to the current-algebra surface term.
-/
def GoldstinoAt
    (framework : PaperFramework) (fermion : Fermion) (regime : Regime) : Prop :=
  framework.masslessFermion fermion regime ∧
    framework.neutralFermion fermion regime ∧
      framework.supercurrentCreatesNonDerivatively fermion regime

/--
Witten's p. 518 qualification: a derivative supercurrent coupling can create
a massless fermion without supplying the Goldstino surface-term coupling.
-/
def DerivativeSupercurrentCouplingQualificationAt
    (framework : PaperFramework) (regime : Regime) : Prop :=
  ∀ fermion,
    framework.masslessFermion fermion regime →
      framework.neutralFermion fermion regime →
        framework.supercurrentCreatesDerivatively fermion regime →
          ¬framework.supercurrentCreatesNonDerivatively fermion regime →
            ¬framework.GoldstinoAt fermion regime

theorem derivative_supercurrent_coupling_does_not_establish_goldstino
    (framework : PaperFramework) (regime : Regime) :
    framework.DerivativeSupercurrentCouplingQualificationAt regime := by
  intro fermion _massless _neutral _derivative noNonderivative goldstino
  exact noNonderivative goldstino.2.2

def GoldstinoCurrentAlgebraCalculation
    (framework : PaperFramework) (regime : Regime) : Prop :=
  0 < framework.vacuumEnergyDensity regime →
    ∃ fermion,
      framework.GoldstinoAt fermion regime ∧
        framework.vacuumEnergyDensity regime =
          framework.goldstinoCouplingSquared fermion regime ∧
            framework.SelectedGoldstinoCurrentFormulaAt fermion regime

theorem supersymmetric_state_is_zero_energy_ground_state
    (framework : PaperFramework)
    (regime : Regime) (state : State)
    (hamiltonian : framework.HamiltonianSquareCalculation regime)
    (admissible : framework.admissibleState state regime)
    (supersymmetric : framework.SupersymmetricStateAt state regime) :
    framework.stateEnergy state regime = 0 ∧
      framework.IsGroundStateAt state regime := by
  have stateData := hamiltonian state admissible
  have zeroEnergy := stateData.2.mpr supersymmetric
  refine ⟨zeroEnergy, admissible, ?_⟩
  intro candidate candidateAdmissible
  have candidateNonnegative :=
    (hamiltonian candidate candidateAdmissible).1
  rw [zeroEnergy]
  exact candidateNonnegative

theorem zero_energy_state_is_supersymmetric
    (framework : PaperFramework)
    (regime : Regime) (state : State)
    (hamiltonian : framework.HamiltonianSquareCalculation regime)
    (admissible : framework.admissibleState state regime)
    (zeroEnergy : framework.stateEnergy state regime = 0) :
    framework.SupersymmetricStateAt state regime :=
  (hamiltonian state admissible).2.mp zeroEnergy

theorem supersymmetric_state_sets_ground_energy_to_zero
    (framework : PaperFramework)
    (regime : Regime)
    (hamiltonian : framework.HamiltonianSquareCalculation regime)
    (ground : framework.GroundStateCalculation regime)
    (supersymmetricState : framework.HasSupersymmetricStateAt regime) :
    framework.groundStateEnergy regime = 0 := by
  rcases supersymmetricState with
    ⟨state, stateAdmissible, stateSupersymmetric⟩
  have stateGround :=
    framework.supersymmetric_state_is_zero_energy_ground_state
      regime state hamiltonian stateAdmissible stateSupersymmetric
  have selectedGround := ground.1
  have selectedLeState :=
    selectedGround.2 state stateAdmissible
  have stateLeSelected :=
    stateGround.2.2 (framework.selectedGroundState regime)
      selectedGround.1
  have equalEnergies :
      framework.stateEnergy
          (framework.selectedGroundState regime) regime =
        framework.stateEnergy state regime :=
    le_antisymm selectedLeState stateLeSelected
  rw [ground.2.symm, equalEnergies, stateGround.1]

theorem broken_supersymmetry_has_positive_ground_energy
    (framework : PaperFramework)
    (regime : Regime)
    (hamiltonian : framework.HamiltonianSquareCalculation regime)
    (ground : framework.GroundStateCalculation regime)
    (broken : framework.SupersymmetryBrokenAt regime) :
    0 < framework.groundStateEnergy regime := by
  have selectedAdmissible := ground.1.1
  have nonnegative :=
    (hamiltonian
      (framework.selectedGroundState regime) selectedAdmissible).1
  have nonzero :
      framework.stateEnergy
          (framework.selectedGroundState regime) regime ≠ 0 := by
    intro zeroEnergy
    apply broken
    exact
      ⟨framework.selectedGroundState regime, selectedAdmissible,
        framework.zero_energy_state_is_supersymmetric
          regime (framework.selectedGroundState regime)
            hamiltonian selectedAdmissible zeroEnergy⟩
  rw [← ground.2]
  exact lt_of_le_of_ne nonnegative (Ne.symm nonzero)

theorem global_breaking_iff_positive_ground_energy
    (framework : PaperFramework)
    (regime : Regime)
    (hamiltonian : framework.HamiltonianSquareCalculation regime)
    (ground : framework.GroundStateCalculation regime) :
    framework.SupersymmetryBrokenAt regime ↔
      0 < framework.groundStateEnergy regime := by
  constructor
  · exact framework.broken_supersymmetry_has_positive_ground_energy
      regime hamiltonian ground
  · intro positive supersymmetricState
    have groundZero :=
      framework.supersymmetric_state_sets_ground_energy_to_zero
        regime hamiltonian ground supersymmetricState
    linarith

/--
Typed identity of Witten's Hamiltonian-square, ground-state, and zero-state
vacuum-energy derivation. The token stores no proof.
-/
inductive WittenVacuumEnergyDerivation where
  | hamiltonianSquareGroundStateAndZeroState
deriving DecidableEq, Repr

/--
The 1981 source relation retains the actual Hamiltonian-square calculation,
ground-state calculation, and selected zero-energy state used by the shared
unbroken-vacuum route.
-/
def wittenVacuumEnergyDerivationObtains
    (framework : PaperFramework) (regime : Regime) :
    WittenVacuumEnergyDerivation -> Prop
  | .hamiltonianSquareGroundStateAndZeroState =>
      framework.HamiltonianSquareCalculation regime ∧
        framework.GroundStateCalculation regime ∧
          framework.HasZeroEnergyStateAt regime

def toSupersymmetricVacuumEnergyContext
    (framework : PaperFramework) (regime : Regime) :
    PhysicsLogic.Framework.SupersymmetricVacuumEnergyContext Regime Real where
  selectedRegime := regime
  hasZeroEnergyState := framework.HasZeroEnergyStateAt
  groundStateEnergy := framework.groundStateEnergy
  zeroEnergy := 0
  supersymmetryBrokenAt := framework.SupersymmetryBrokenAt

/-- Witten's exact proof-free global vacuum-energy model. -/
def globalVacuumEnergyModel
    (framework : PaperFramework) :
    PhysicsLogic.Framework.SupersymmetricVacuumEnergyCalculationModel
      Regime Real :=
  (framework.toSupersymmetricVacuumEnergyContext
    framework.globalVacuumRegime).selectedModel

theorem global_vacuum_energy_model_retains_paper_semantics
    (framework : PaperFramework) :
    framework.toSupersymmetricVacuumEnergyContext framework.globalVacuumRegime
      |>.SelectedSupersymmetricVacuumEnergyDataAt
        framework.globalVacuumEnergyModel :=
  rfl

/-- Select one regime's exact shared model before the vacuum route runs. -/
theorem selected_vacuum_regime_realizes_shared_vacuum_energy_setup
    (framework : PaperFramework) (regime : Regime) :
    framework.toSupersymmetricVacuumEnergyContext regime
      |>.SelectedVacuumEnergySetupAt regime :=
  rfl

inductive VacuumEnergyTheory where
  | selectedGlobalSupersymmetricTheory

inductive VacuumEnergyWorld where
  | selectedGroundStateSector

/--
The shared calculation is interpreted only as Witten's selected exact global
vacuum-energy model. Theory use and world representation contain no
Hamiltonian, ground-state, zero-state, or breaking-route premise. The local
supergravity criterion is not part of this interpretation.
-/
def toSupersymmetricVacuumEnergyInterpretation
    (framework : PaperFramework) :
    PhysicsLogic.Framework.SupersymmetricVacuumEnergyInterpretation
      VacuumEnergyTheory VacuumEnergyWorld Regime Real where
  theoryUsesSupersymmetricVacuumEnergyModel :=
    fun theory calculation =>
      theory = .selectedGlobalSupersymmetricTheory ∧
        calculation = framework.globalVacuumEnergyModel
  supersymmetricVacuumEnergyModelRepresentsWorld :=
    fun calculation world =>
      calculation = framework.globalVacuumEnergyModel ∧
        world = .selectedGroundStateSector
  theoryClaim := fun _ calculation claim =>
    framework.toSupersymmetricVacuumEnergyContext framework.globalVacuumRegime
      |>.SupersymmetricVacuumEnergyClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toSupersymmetricVacuumEnergyContext framework.globalVacuumRegime
      |>.SupersymmetricVacuumEnergyClaimHoldsAt calculation claim

theorem hamiltonian_and_ground_calculations_realize_zero_state_bridge
    (framework : PaperFramework)
    (regime : Regime)
    (hamiltonian : framework.HamiltonianSquareCalculation regime)
    (ground : framework.GroundStateCalculation regime) :
    framework.toSupersymmetricVacuumEnergyContext regime
      |>.ZeroStateFixesGroundEnergyAt regime := by
  intro zeroState
  rcases zeroState with ⟨state, admissible, zeroEnergy⟩
  exact
    framework.supersymmetric_state_sets_ground_energy_to_zero
      regime hamiltonian ground
        ⟨state, admissible,
          framework.zero_energy_state_is_supersymmetric
            regime state hamiltonian admissible zeroEnergy⟩

theorem hamiltonian_and_ground_calculations_realize_breaking_criterion
    (framework : PaperFramework)
    (regime : Regime)
    (hamiltonian : framework.HamiltonianSquareCalculation regime)
    (ground : framework.GroundStateCalculation regime) :
    framework.toSupersymmetricVacuumEnergyContext regime
      |>.BreakingEnergyCriterionAt regime := by
  constructor
  · intro broken
    exact ne_of_gt
      (framework.broken_supersymmetry_has_positive_ground_energy
        regime hamiltonian ground broken)
  · intro nonzero supersymmetricState
    exact nonzero
      (framework.supersymmetric_state_sets_ground_energy_to_zero
        regime hamiltonian ground supersymmetricState)

theorem hamiltonian_and_ground_calculations_establish_global_vacuum_energy_criterion
    (framework : PaperFramework)
    (regime : Regime)
    (hamiltonian : framework.HamiltonianSquareCalculation regime)
    (ground : framework.GroundStateCalculation regime) :
    framework.GlobalVacuumEnergyCriterionAt regime := by
  constructor
  · constructor
    · exact
        framework.hamiltonian_and_ground_calculations_realize_zero_state_bridge
          regime hamiltonian ground
    · intro groundZero
      exact
        ⟨framework.selectedGroundState regime, ground.1.1,
          ground.2.trans groundZero⟩
  · exact
      framework.hamiltonian_and_ground_calculations_realize_breaking_criterion
        regime hamiltonian ground

theorem zero_state_and_calculations_make_shared_unbroken_route_applicable
    (framework : PaperFramework)
    (regime : Regime)
    (hamiltonian : framework.HamiltonianSquareCalculation regime)
    (ground : framework.GroundStateCalculation regime)
    (zeroState : framework.HasZeroEnergyStateAt regime) :
    framework.toSupersymmetricVacuumEnergyContext regime
      |>.UnbrokenVacuumRouteApplicableAt regime :=
  framework.toSupersymmetricVacuumEnergyContext regime
    |>.zero_state_and_bridges_make_unbroken_route_applicable
      (framework.selected_vacuum_regime_realizes_shared_vacuum_energy_setup
        regime)
      zeroState
      (framework.hamiltonian_and_ground_calculations_realize_zero_state_bridge
        regime hamiltonian ground)
      (framework.hamiltonian_and_ground_calculations_realize_breaking_criterion
        regime hamiltonian ground)

/-- The raw 1981 route realizes the ordinary shared structural explanation. -/
theorem
    zero_state_and_calculations_realize_structural_unbroken_vacuum_explanation
    (framework : PaperFramework)
    (regime : Regime)
    (hamiltonian : framework.HamiltonianSquareCalculation regime)
    (ground : framework.GroundStateCalculation regime)
    (zeroState : framework.HasZeroEnergyStateAt regime) :
    framework.toSupersymmetricVacuumEnergyContext regime
      |>.DirectStructuralUnbrokenVacuumExplanationAt regime :=
  framework.toSupersymmetricVacuumEnergyContext regime
    |>.applicable_unbroken_route_realizes_structural_unbroken_vacuum_explanation
      (framework.zero_state_and_calculations_make_shared_unbroken_route_applicable
        regime hamiltonian ground zeroState)

/--
The raw 1981 route realizes a source-sensitive explanation without identifying
its Hamiltonian-square derivation with Witten's later index route.
-/
theorem
    hamiltonian_ground_and_zero_state_realize_source_structural_unbroken_vacuum_explanation
    (framework : PaperFramework)
    (regime : Regime)
    (hamiltonian : framework.HamiltonianSquareCalculation regime)
    (ground : framework.GroundStateCalculation regime)
    (zeroState : framework.HasZeroEnergyStateAt regime) :
    framework.toSupersymmetricVacuumEnergyContext regime
      |>.DirectSourceStructuralUnbrokenVacuumExplanationAt
        regime .hamiltonianSquareGroundStateAndZeroState
          (framework.wittenVacuumEnergyDerivationObtains regime) :=
  framework.toSupersymmetricVacuumEnergyContext regime
    |>.source_derivation_and_applicable_unbroken_route_realize_source_structural_unbroken_vacuum_explanation
      .hamiltonianSquareGroundStateAndZeroState
        (framework.wittenVacuumEnergyDerivationObtains regime)
          ⟨hamiltonian, ground, zeroState⟩
          (framework.zero_state_and_calculations_make_shared_unbroken_route_applicable
            regime hamiltonian ground zeroState)

theorem zero_state_and_calculations_establish_shared_unbroken_vacuum
    (framework : PaperFramework)
    (regime : Regime)
    (hamiltonian : framework.HamiltonianSquareCalculation regime)
    (ground : framework.GroundStateCalculation regime)
    (zeroState : framework.HasZeroEnergyStateAt regime) :
    framework.toSupersymmetricVacuumEnergyContext regime
      |>.EstablishedUnbrokenZeroEnergyVacuumAt regime :=
  framework.toSupersymmetricVacuumEnergyContext regime
    |>.applicable_unbroken_route_establishes_zero_energy_vacuum
      (framework.zero_state_and_calculations_make_shared_unbroken_route_applicable
        regime hamiltonian ground zeroState)

theorem zero_state_and_calculations_exhibit_nonvacuous_shared_unbroken_vacuum
    (framework : PaperFramework)
    (regime : Regime)
    (hamiltonian : framework.HamiltonianSquareCalculation regime)
    (ground : framework.GroundStateCalculation regime)
    (zeroState : framework.HasZeroEnergyStateAt regime) :
    (PhysicsLogic.Framework.supersymmetricVacuumEnergyCalculationModelAt
      (framework.toSupersymmetricVacuumEnergyContext regime) regime)
      |>.NonvacuousUnbrokenZeroEnergyVacuumAt :=
  framework.toSupersymmetricVacuumEnergyContext regime
    |>.established_unbroken_vacuum_exhibits_nonvacuous_zero_energy_vacuum
      (framework.zero_state_and_calculations_establish_shared_unbroken_vacuum
        regime hamiltonian ground zeroState)

theorem zero_state_and_calculations_realize_every_shared_unbroken_vacuum_claim
    (framework : PaperFramework)
    (regime : Regime)
    (hamiltonian : framework.HamiltonianSquareCalculation regime)
    (ground : framework.GroundStateCalculation regime)
    (zeroState : framework.HasZeroEnergyStateAt regime) :
    ∀ claim,
      framework.toSupersymmetricVacuumEnergyContext regime
        |>.SupersymmetricVacuumEnergyClaimHoldsAt
          (PhysicsLogic.Framework.supersymmetricVacuumEnergyCalculationModelAt
            (framework.toSupersymmetricVacuumEnergyContext regime) regime)
          claim :=
  framework.toSupersymmetricVacuumEnergyContext regime
    |>.established_unbroken_vacuum_realizes_every_unbroken_claim
      rfl
      (framework.zero_state_and_calculations_establish_shared_unbroken_vacuum
        regime hamiltonian ground zeroState)

theorem global_vacuum_energy_model_inputs_establish_theory_model_grounding
    (framework : PaperFramework) :
    framework.toSupersymmetricVacuumEnergyContext framework.globalVacuumRegime
      |>.TheoryModelGroundingAt
        framework.toSupersymmetricVacuumEnergyInterpretation
        .selectedGlobalSupersymmetricTheory
        .selectedGroundStateSector
        framework.globalVacuumRegime := by
  apply
    framework.toSupersymmetricVacuumEnergyContext framework.globalVacuumRegime
      |>.theory_model_inputs_establish_grounding
        framework.toSupersymmetricVacuumEnergyInterpretation
  · exact framework.global_vacuum_energy_model_retains_paper_semantics
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem global_unbroken_vacuum_establishes_theory_model_grounded_vacuum
    (framework : PaperFramework)
    (hamiltonian :
      framework.HamiltonianSquareCalculation
        framework.globalVacuumRegime)
    (ground :
      framework.GroundStateCalculation framework.globalVacuumRegime)
    (zeroState :
      framework.HasZeroEnergyStateAt framework.globalVacuumRegime) :
    framework.toSupersymmetricVacuumEnergyContext framework.globalVacuumRegime
      |>.TheoryModelGroundedUnbrokenZeroEnergyVacuumAt
        framework.toSupersymmetricVacuumEnergyInterpretation
        .selectedGlobalSupersymmetricTheory
        .selectedGroundStateSector
        framework.globalVacuumRegime :=
  framework.toSupersymmetricVacuumEnergyContext framework.globalVacuumRegime
    |>.established_unbroken_vacuum_and_grounding_establish_theory_model_grounded_vacuum
      (framework.zero_state_and_calculations_establish_shared_unbroken_vacuum
        framework.globalVacuumRegime hamiltonian ground zeroState)
      framework.global_vacuum_energy_model_inputs_establish_theory_model_grounding

theorem global_unbroken_vacuum_transfers_every_shared_unbroken_claim
    (framework : PaperFramework)
    (hamiltonian :
      framework.HamiltonianSquareCalculation
        framework.globalVacuumRegime)
    (ground :
      framework.GroundStateCalculation framework.globalVacuumRegime)
    (zeroState :
      framework.HasZeroEnergyStateAt framework.globalVacuumRegime) :
    ∀ claim,
      (framework.toSupersymmetricVacuumEnergyContext
        framework.globalVacuumRegime
        |>.toTheoryModelContext
          framework.toSupersymmetricVacuumEnergyInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.supersymmetricVacuumEnergyTheoryAt
            VacuumEnergyTheory.selectedGlobalSupersymmetricTheory
            framework.globalVacuumEnergyModel)
          claim ()) ∧
        (framework.toSupersymmetricVacuumEnergyContext
          framework.globalVacuumRegime
          |>.toTheoryModelContext
            framework.toSupersymmetricVacuumEnergyInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.supersymmetricVacuumEnergyWorldAt
              VacuumEnergyWorld.selectedGroundStateSector
              framework.globalVacuumEnergyModel)
            claim ()) :=
  framework.toSupersymmetricVacuumEnergyContext framework.globalVacuumRegime
    |>.grounded_unbroken_vacuum_transfers_all_unbroken_claims
      (framework.global_unbroken_vacuum_establishes_theory_model_grounded_vacuum
        hamiltonian ground zeroState)

/-!
## Common-Domain Operator Realization

The source's equation-(1) normalization and normalized-state interpretation
remain explicit. Ground-state attainment is supplied separately; the
operator square identity does not establish it.
-/

section ActualChargeEnergyOperators

open PhysicsLogic.Framework.SupersymmetricOperator

variable [NormedAddCommGroup State] [InnerProductSpace Complex State]
  [Fintype Supercharge]

/--
The selected common domain represents normalized physical states and the
paper's actual charge actions. Energy is identified only on admissible
states. The source normalization is H = sum Q_alpha^2, not H = Q_alpha^2
for every one of the four charges.
-/
def SelectedChargeEnergyRepresentationAt
    (framework : PaperFramework) (data : ChargeEnergyData Supercharge State)
    (regime : Regime) : Prop :=
  data.normalization = 1 ∧
    (∀ state, framework.admissibleState state regime ↔ NormalizedAt state) ∧
      (∀ state, framework.admissibleState state regime ->
        framework.stateEnergy state regime = data.energy state) ∧
      (∀ state, framework.admissibleState state regime -> ∀ charge,
        framework.superchargeAnnihilates charge state regime ↔
          data.charge charge state = 0)

/--
Witten 1981, pp. 515-516, equation (1), in its four-component global regime.
The count and represented square sum do not assert the rest of the
super-Poincare algebra or supply self-adjoint operator domains.
-/
def SelectedGlobalEquationOneRepresentationAt
    (framework : PaperFramework) (data : ChargeEnergyData Supercharge State) : Prop :=
  Fintype.card Supercharge = 4 ∧
    framework.SelectedChargeEnergyRepresentationAt data framework.globalVacuumRegime

theorem actual_charge_representation_identifies_invariant_states
    (framework : PaperFramework) (data : ChargeEnergyData Supercharge State)
    (regime : Regime)
    (representation : framework.SelectedChargeEnergyRepresentationAt data regime)
    (state : State) (admissible : framework.admissibleState state regime) :
    framework.SupersymmetricStateAt state regime ↔ data.CommonKernelAt state := by
  constructor
  · intro invariant charge
    exact (representation.2.2.2 state admissible charge).mp (invariant charge)
  · intro kernel charge
    exact (representation.2.2.2 state admissible charge).mpr (kernel charge)

theorem actual_charge_representation_derives_hamiltonian_square_calculation
    (framework : PaperFramework) (data : ChargeEnergyData Supercharge State)
    (regime : Regime)
    (representation : framework.SelectedChargeEnergyRepresentationAt data regime)
    (symmetric : data.SymmetricChargesAt) :
    framework.HamiltonianSquareCalculation regime := by
  have positive : 0 < data.normalization := by rw [representation.1]; norm_num
  intro state admissible
  rw [representation.2.2.1 state admissible]
  exact ⟨data.symmetric_charge_squares_have_nonnegative_energy
      positive.le symmetric state,
    (data.zero_energy_iff_every_actual_charge_annihilates
      positive symmetric state).trans
        (framework.actual_charge_representation_identifies_invariant_states
          data regime representation state admissible).symm⟩

theorem actual_charge_representation_identifies_normalizable_supersymmetric_states
    (framework : PaperFramework) (data : ChargeEnergyData Supercharge State)
    (regime : Regime)
    (representation : framework.SelectedChargeEnergyRepresentationAt data regime) :
    framework.HasSupersymmetricStateAt regime ↔ data.HasSupersymmetricState := by
  constructor
  · rintro ⟨state, admissible, invariant⟩
    exact ⟨state, (representation.2.1 state).mp admissible,
      (framework.actual_charge_representation_identifies_invariant_states
        data regime representation state admissible).mp invariant⟩
  · rintro ⟨state, normalized, kernel⟩
    have admissible := (representation.2.1 state).mpr normalized
    exact ⟨state, admissible,
      (framework.actual_charge_representation_identifies_invariant_states
        data regime representation state admissible).mpr kernel⟩

theorem selected_ground_calculation_exhibits_actual_attained_energy
    (framework : PaperFramework) (data : ChargeEnergyData Supercharge State)
    (regime : Regime)
    (representation : framework.SelectedChargeEnergyRepresentationAt data regime)
    (ground : framework.GroundStateCalculation regime) :
    data.AttainedGroundEnergyAt (framework.groundStateEnergy regime) := by
  refine ⟨framework.selectedGroundState regime,
    ⟨(representation.2.1 _).mp ground.1.1, ?_⟩, ?_⟩
  · intro candidate normalized
    have admissible := (representation.2.1 candidate).mpr normalized
    rw [← representation.2.2.1 _ ground.1.1,
      ← representation.2.2.1 candidate admissible]
    exact ground.1.2 candidate admissible
  · exact (representation.2.2.1 _ ground.1.1).symm.trans ground.2

theorem actual_nonvacuous_charge_vacuum_supplies_paper_ground_state
    (framework : PaperFramework) (data : ChargeEnergyData Supercharge State)
    (regime : Regime)
    (representation : framework.SelectedChargeEnergyRepresentationAt data regime)
    (state : State) (vacuum : data.NonvacuousUnbrokenChargeVacuumAt state) :
    framework.SupersymmetricStateAt state regime ∧
      framework.stateEnergy state regime = 0 ∧
        framework.IsGroundStateAt state regime := by
  obtain ⟨_positive, _symmetric, normalized, kernel, _zeroHamiltonian,
    zeroEnergy, ground⟩ := vacuum
  have admissible := (representation.2.1 state).mpr normalized
  refine ⟨(framework.actual_charge_representation_identifies_invariant_states
    data regime representation state admissible).mpr kernel,
    (representation.2.2.1 state admissible).trans zeroEnergy,
    admissible, ?_⟩
  intro candidate candidateAdmissible
  rw [representation.2.2.1 state admissible,
    representation.2.2.1 candidate candidateAdmissible]
  exact ground.2 candidate ((representation.2.1 candidate).mp candidateAdmissible)

theorem actual_kernel_and_selected_ground_realize_shared_unbroken_vacuum
    (framework : PaperFramework) (data : ChargeEnergyData Supercharge State)
    (regime : Regime)
    (representation : framework.SelectedChargeEnergyRepresentationAt data regime)
    (symmetric : data.SymmetricChargesAt)
    (ground : framework.GroundStateCalculation regime)
    (state : State) (normalized : NormalizedAt state)
    (kernel : data.CommonKernelAt state) :
    data.NonvacuousUnbrokenChargeVacuumAt state ∧
      ((PhysicsLogic.Framework.supersymmetricVacuumEnergyCalculationModelAt
        (framework.toSupersymmetricVacuumEnergyContext regime) regime)
        |>.NonvacuousUnbrokenZeroEnergyVacuumAt) := by
  have positive : 0 < data.normalization := by rw [representation.1]; norm_num
  have actual := data.actual_normalized_kernel_realizes_nonvacuous_unbroken_vacuum
    positive symmetric state normalized kernel
  have paper := framework.actual_nonvacuous_charge_vacuum_supplies_paper_ground_state
    data regime representation state actual
  exact ⟨actual,
    framework.zero_state_and_calculations_exhibit_nonvacuous_shared_unbroken_vacuum
      regime (framework.actual_charge_representation_derives_hamiltonian_square_calculation
        data regime representation symmetric) ground
      ⟨state, paper.2.2.1, paper.2.1⟩⟩

theorem global_equation_one_operators_and_attainment_derive_vacuum_criterion
    (framework : PaperFramework) (data : ChargeEnergyData Supercharge State)
    (representation : framework.SelectedGlobalEquationOneRepresentationAt data)
    (symmetric : data.SymmetricChargesAt)
    (ground : framework.GroundStateCalculation framework.globalVacuumRegime) :
    data.AttainedGroundEnergyAt (framework.groundStateEnergy framework.globalVacuumRegime) ∧
      framework.GlobalVacuumEnergyCriterionAt framework.globalVacuumRegime ∧
        (framework.SupersymmetryBrokenAt framework.globalVacuumRegime ↔
          0 < framework.groundStateEnergy framework.globalVacuumRegime) := by
  have selected := representation.2
  have hamiltonian :=
    framework.actual_charge_representation_derives_hamiltonian_square_calculation
      data framework.globalVacuumRegime selected symmetric
  have attained := framework.selected_ground_calculation_exhibits_actual_attained_energy
    data framework.globalVacuumRegime selected ground
  refine ⟨attained,
    framework.hamiltonian_and_ground_calculations_establish_global_vacuum_energy_criterion
      framework.globalVacuumRegime hamiltonian ground, ?_⟩
  have positive : 0 < data.normalization := by rw [selected.1]; norm_num
  have invariants :=
    framework.actual_charge_representation_identifies_normalizable_supersymmetric_states
      data framework.globalVacuumRegime selected
  constructor
  · intro broken
    apply data.absence_of_a_supersymmetric_state_gives_positive_attained_ground_energy
      positive symmetric _ attained
    intro actual
    exact broken (invariants.mpr actual)
  · intro positiveGround invariant
    have zero :=
      (data.zero_attained_ground_energy_iff_normalizable_supersymmetric_state
        positive symmetric _ attained).mpr (invariants.mp invariant)
    linarith

end ActualChargeEnergyOperators


theorem positive_ground_energy_and_current_algebra_establish_goldstino
    (framework : PaperFramework)
    (regime : Regime)
    (positiveEnergy :
      framework.SupersymmetryBrokenAt regime →
        0 < framework.groundStateEnergy regime)
    (density : framework.GroundEnergyEqualsVacuumEnergyDensity regime)
    (currentAlgebra : framework.GoldstinoCurrentAlgebraCalculation regime)
    (broken : framework.SupersymmetryBrokenAt regime) :
    ∃ fermion,
      framework.GoldstinoAt fermion regime ∧
        framework.vacuumEnergyDensity regime =
          framework.goldstinoCouplingSquared fermion regime ∧
            framework.SelectedGoldstinoCurrentFormulaAt fermion regime := by
  apply currentAlgebra
  rw [← density]
  exact positiveEnergy broken

theorem broken_global_supersymmetry_has_goldstino
    (framework : PaperFramework)
    (regime : Regime)
    (hamiltonian : framework.HamiltonianSquareCalculation regime)
    (ground : framework.GroundStateCalculation regime)
    (density : framework.GroundEnergyEqualsVacuumEnergyDensity regime)
    (currentAlgebra : framework.GoldstinoCurrentAlgebraCalculation regime)
    (broken : framework.SupersymmetryBrokenAt regime) :
    ∃ fermion,
      framework.GoldstinoAt fermion regime ∧
        framework.vacuumEnergyDensity regime =
          framework.goldstinoCouplingSquared fermion regime ∧
            framework.SelectedGoldstinoCurrentFormulaAt fermion regime := by
  apply
    framework.positive_ground_energy_and_current_algebra_establish_goldstino
      regime
        (framework.broken_supersymmetry_has_positive_ground_energy
          regime hamiltonian ground)
        density currentAlgebra broken

/-! ## Finite-order perturbative protection -/

def PerturbativeSemisimpleSetup
    (framework : PaperFramework) : Prop :=
  framework.gaugeGroupSemisimpleAt framework.finiteOrderRegime ∧
    ¬framework.fundamentalUOneFactorAt framework.finiteOrderRegime ∧
      framework.fullSuperspaceOperatorsOnlyAt
        framework.finiteOrderRegime ∧
        ¬framework.chiralSuperspaceOperatorGeneratedAt
          framework.finiteOrderRegime

def FiniteOrderAuxiliaryCalculation
    (framework : PaperFramework) : Prop :=
  framework.PerturbativeSemisimpleSetup →
    ∀ auxiliary,
      ¬framework.auxiliaryHasVacuumExpectation
        auxiliary framework.finiteOrderRegime

def PerturbativeBreakingRequiresAuxiliaryExpectation
    (framework : PaperFramework) : Prop :=
  framework.SupersymmetryBrokenAt framework.finiteOrderRegime →
    ∃ auxiliary,
      framework.auxiliaryHasVacuumExpectation
        auxiliary framework.finiteOrderRegime

theorem semisimple_nonrenormalization_protects_finite_order_supersymmetry
    (framework : PaperFramework)
    (setup : framework.PerturbativeSemisimpleSetup)
    (calculation : framework.FiniteOrderAuxiliaryCalculation)
    (breakingRequiresAuxiliary :
      framework.PerturbativeBreakingRequiresAuxiliaryExpectation) :
    ¬framework.SupersymmetryBrokenAt framework.finiteOrderRegime := by
  intro broken
  rcases breakingRequiresAuxiliary broken with ⟨auxiliary, expectation⟩
  exact calculation setup auxiliary expectation

def FundamentalUOneDTermException
    (framework : PaperFramework) : Prop :=
  framework.fundamentalUOneFactorAt framework.finiteOrderRegime ∧
    framework.loopGeneratedDTermAt framework.finiteOrderRegime ∧
      ∃ auxiliary,
        framework.auxiliaryKind auxiliary = .gaugeD ∧
          framework.auxiliaryHasVacuumExpectation
            auxiliary framework.finiteOrderRegime

theorem fundamental_uone_exception_supplies_auxiliary_order_parameter
    (framework : PaperFramework)
    (exception : framework.FundamentalUOneDTermException) :
    ∃ auxiliary,
      framework.auxiliaryKind auxiliary = .gaugeD ∧
        framework.auxiliaryHasVacuumExpectation
          auxiliary framework.finiteOrderRegime :=
  exception.2.2

/-! ## Supersymmetric quantum mechanics -/

def TwoZeroQuantumMechanicsSetup
    (framework : PaperFramework) : Prop :=
  framework.quantumMechanicsSuperpotentialZeroCount = 2 ∧
    framework.quantumMechanicsInvariantStateCount .tree = 2 ∧
      (∀ order, framework.perturbativeVacuumEnergyZeroAtOrder order) ∧
        framework.tunnelingConnectsDistinctClassicalZerosAt
          framework.exactQuantumMechanicsRegime

def QuantumMechanicsNormalizabilityCalculation
    (framework : PaperFramework) : Prop :=
  framework.SelectedQuantumMechanicsFormulaAt ∧
    (framework.quantumMechanicsSuperpotentialZeroCount % 2 = 1 →
        framework.quantumMechanicsInvariantStateCount .exact = 1) ∧
      (framework.quantumMechanicsSuperpotentialZeroCount % 2 = 0 →
        framework.quantumMechanicsInvariantStateCount .exact = 0)

theorem quantum_mechanics_normalizability_retains_equations_twenty_eight_through_thirty_one
    (framework : PaperFramework)
    (normalizability : framework.QuantumMechanicsNormalizabilityCalculation) :
    framework.SelectedQuantumMechanicsFormulaAt :=
  normalizability.1

def QuantumMechanicsExactBreakingCriterion
    (framework : PaperFramework) : Prop :=
  framework.SupersymmetryBrokenAt
      framework.exactQuantumMechanicsRegime ↔
    framework.quantumMechanicsInvariantStateCount .exact = 0

def QuantumMechanicsDynamicallyBroken
    (framework : PaperFramework) : Prop :=
  framework.quantumMechanicsInvariantStateCount .tree ≠ 0 ∧
    (∀ order, framework.perturbativeVacuumEnergyZeroAtOrder order) ∧
      framework.SupersymmetryBrokenAt
        framework.exactQuantumMechanicsRegime

theorem two_zero_normalizability_gives_no_exact_invariant_state
    (framework : PaperFramework)
    (setup : framework.TwoZeroQuantumMechanicsSetup)
    (normalizability :
      framework.QuantumMechanicsNormalizabilityCalculation) :
    framework.quantumMechanicsInvariantStateCount .exact = 0 := by
  apply normalizability.2.2
  simp [setup.1]

theorem two_zero_exact_count_establishes_dynamical_breaking
    (framework : PaperFramework)
    (setup : framework.TwoZeroQuantumMechanicsSetup)
    (exactCountZero :
      framework.quantumMechanicsInvariantStateCount .exact = 0)
    (criterion : framework.QuantumMechanicsExactBreakingCriterion) :
    framework.QuantumMechanicsDynamicallyBroken :=
  ⟨by simp [setup.2.1],
    setup.2.2.1,
    criterion.mpr exactCountZero⟩

theorem two_zero_quantum_mechanics_is_broken_nonperturbatively
    (framework : PaperFramework)
    (setup : framework.TwoZeroQuantumMechanicsSetup)
    (normalizability :
      framework.QuantumMechanicsNormalizabilityCalculation)
    (criterion : framework.QuantumMechanicsExactBreakingCriterion) :
    framework.QuantumMechanicsDynamicallyBroken := by
  have exactCountZero :
      framework.quantumMechanicsInvariantStateCount .exact = 0 := by
    exact
      framework.two_zero_normalizability_gives_no_exact_invariant_state
        setup normalizability
  exact
    framework.two_zero_exact_count_establishes_dynamical_breaking
      setup exactCountZero criterion

/-! ## The 2+1-dimensional instanton model -/

def ThreeDimensionalInstantonSetup
    (framework : PaperFramework) : Prop :=
  framework.fermionZeroModeCount framework.instanton = 2 ∧
    framework.fermionZeroModeCount framework.antiInstanton = 2 ∧
      framework.topologicalCharge framework.instanton ≠ 0 ∧
        framework.topologicalCharge framework.antiInstanton =
          -framework.topologicalCharge framework.instanton ∧
            framework.SelectedMonopoleZeroModeFormulaAt

theorem three_dimensional_setup_retains_signed_monopole_zero_mode_formula
    (framework : PaperFramework)
    (setup : framework.ThreeDimensionalInstantonSetup) :
    framework.SelectedMonopoleZeroModeFormulaAt :=
  setup.2.2.2.2

theorem three_dimensional_setup_retains_both_classical_scalar_vacua
    (framework : PaperFramework)
    (setup : framework.ThreeDimensionalInstantonSetup) :
    framework.monopoleInstantonFormulaReadout.scalarPotentialValueAtMagnitude 0 =
        0 ∧
      framework.monopoleInstantonFormulaReadout.scalarPotentialValueAtMagnitude
        framework.monopoleInstantonFormulaReadout.higgsVacuumMagnitude = 0 := by
  rcases framework.three_dimensional_setup_retains_signed_monopole_zero_mode_formula
    setup with ⟨_, _, _, _, _, source⟩
  rcases source.1 with
    ⟨_, _, _, _, _, _, _, _, _, _, potential⟩
  exact framework.monopoleInstantonFormulaReadout
    |>.scalar_potential_has_both_symmetric_and_higgsed_zero_energy_vacua
      potential

def ThreeDimensionalZeroModeCalculation
    (framework : PaperFramework) : Prop :=
  framework.ThreeDimensionalInstantonSetup →
    ¬framework.contributesToVacuumAmplitude framework.instanton ∧
      ¬framework.contributesToVacuumAmplitude framework.antiInstanton ∧
        framework.contributesNontriviallyToOrderParameter
          framework.instanton ∧
          framework.contributesNontriviallyToOrderParameter
            framework.antiInstanton

def UndeformedDiscreteCancellation
    (framework : PaperFramework) : Prop :=
  framework.discreteSpacetimeSymmetryPreservedAt
      framework.threeDimensionalRegime →
    framework.instantonContributionsCancelAt
      framework.threeDimensionalRegime

def DeformedInstantonSumCalculation
    (framework : PaperFramework) : Prop :=
  framework.SelectedMonopoleDeformationFormulaAt ∧
    (framework.ThreeDimensionalInstantonSetup →
      framework.discreteSymmetryBreakingDeformationAt
        framework.threeDimensionalRegime →
      framework.contributesNontriviallyToOrderParameter
        framework.instanton →
      framework.contributesNontriviallyToOrderParameter
        framework.antiInstanton →
      ¬framework.instantonContributionsCancelAt
        framework.threeDimensionalRegime →
      framework.supersymmetryOrderParameterNonzeroAt
        framework.threeDimensionalRegime)

theorem deformed_instanton_sum_retains_genuine_discrete_breaking_formula
    (framework : PaperFramework)
    (sumCalculation : framework.DeformedInstantonSumCalculation) :
    framework.SelectedMonopoleDeformationFormulaAt :=
  sumCalculation.1

def OrderParameterBreakingCriterion
    (framework : PaperFramework) (regime : Regime) : Prop :=
  framework.supersymmetryOrderParameterNonzeroAt regime →
    framework.SupersymmetryBrokenAt regime

theorem deformed_three_dimensional_instantons_break_supersymmetry
    (framework : PaperFramework)
    (setup : framework.ThreeDimensionalInstantonSetup)
    (zeroModes : framework.ThreeDimensionalZeroModeCalculation)
    (deformation :
      framework.discreteSymmetryBreakingDeformationAt
        framework.threeDimensionalRegime)
    (noCancellation :
      ¬framework.instantonContributionsCancelAt
        framework.threeDimensionalRegime)
    (sumCalculation : framework.DeformedInstantonSumCalculation)
    (criterion :
      framework.OrderParameterBreakingCriterion
        framework.threeDimensionalRegime) :
    framework.SupersymmetryBrokenAt
      framework.threeDimensionalRegime := by
  have contributions := zeroModes setup
  apply criterion
  exact
    sumCalculation.2 setup deformation contributions.2.2.1
      contributions.2.2.2 noCancellation

/-! ## Four-dimensional conditions and obstruction -/

def FourDimensionalPreliminaryConditions
    (framework : PaperFramework) : Prop :=
  framework.masslessNeutralFermionExistsAt
      framework.fourDimensionalGUTRegime ∧
    framework.lowDimensionInvariantOperatorExistsAt
      framework.fourDimensionalGUTRegime ∧
      framework.lowDimensionOperatorAbsentAtFiniteOrders
        framework.fourDimensionalGUTRegime

def FourDimensionalInstantonScaleAssessment
    (framework : PaperFramework) : Prop :=
  framework.lowDimensionOperatorGeneratedNonperturbativelyAt
      framework.fourDimensionalGUTRegime →
    framework.hierarchyScaleNumericallyReasonableAt
      framework.fourDimensionalGUTRegime

def FourDimensionalZeroModeCalculation
    (framework : PaperFramework) : Prop :=
  framework.fermionZeroModeCount framework.instanton = 4 ∧
    framework.targetInsertionZeroModeCapacity
        framework.fourDimensionalGUTRegime = 2 ∧
      ¬framework.targetBreakingMatrixElementNonzeroAt
        framework.fourDimensionalGUTRegime

def StraightforwardFourDimensionalInstantonRouteWorks
    (framework : PaperFramework) : Prop :=
  framework.targetBreakingMatrixElementNonzeroAt
    framework.fourDimensionalGUTRegime

/--
Witten raises the possibility that the supercurrent could couple to a
three-fermion channel and thereby absorb the three zero modes left after the
external fermion insertion. He then reports that detailed analysis appears
to exclude that coupling in reasonably simple models.
-/
def FourDimensionalThreeFermionLoopholeAssessment
    (framework : PaperFramework) : Prop :=
  (framework.supercurrentCouplesToThreeFermionChannelAt
      framework.threeFermionChannel framework.fourDimensionalGUTRegime →
    framework.threeFermionChannelWouldAbsorbThreeZeroModesAt
      framework.threeFermionChannel framework.fourDimensionalGUTRegime) ∧
    framework.reasonablySimpleFourDimensionalModelScopeAt
      framework.fourDimensionalGUTRegime ∧
      framework.simpleModelAnalysisAppearsToExcludeThreeFermionCouplingAt
        framework.threeFermionChannel framework.fourDimensionalGUTRegime ∧
        ¬framework.supercurrentCouplesToThreeFermionChannelAt
          framework.threeFermionChannel framework.fourDimensionalGUTRegime

/--
The broken-gauge instanton giving the four-zero-mode obstruction is distinct
from the unbroken-gauge instanton possibility. Only the latter is annihilated
by two supercharges and can have the desired two zero modes, while its
dynamical effects are postponed.
-/
def FourDimensionalGaugeSectorZeroModeAssessment
    (framework : PaperFramework) : Prop :=
  framework.brokenGaugeInstanton = framework.instanton ∧
    framework.instantonLiesInBrokenGaugePartAt
      framework.brokenGaugeInstanton framework.fourDimensionalGUTRegime ∧
      framework.fermionZeroModeCount framework.brokenGaugeInstanton = 4 ∧
        ¬framework.twoSuperchargesAnnihilateInstantonAt
          framework.brokenGaugeInstanton framework.fourDimensionalGUTRegime ∧
          framework.instantonLiesInUnbrokenGaugeSymmetryAt
            framework.unbrokenGaugeInstanton
              framework.fourDimensionalGUTRegime ∧
            framework.twoSuperchargesAnnihilateInstantonAt
              framework.unbrokenGaugeInstanton
                framework.fourDimensionalGUTRegime ∧
              framework.fermionZeroModeCount
                  framework.unbrokenGaugeInstanton = 2 ∧
                framework.unbrokenGaugeInstantonDynamicsDeferredAt
                  framework.fourDimensionalGUTRegime

theorem four_dimensional_zero_modes_block_straightforward_instanton_route
    (framework : PaperFramework)
    (calculation : framework.FourDimensionalZeroModeCalculation) :
    framework.fermionZeroModeCount framework.instanton = 4 ∧
      framework.targetInsertionZeroModeCapacity
          framework.fourDimensionalGUTRegime = 2 ∧
        ¬framework.StraightforwardFourDimensionalInstantonRouteWorks :=
  calculation

theorem three_fermion_loophole_is_qualified_and_closed_in_simple_models
    (framework : PaperFramework)
    (assessment : framework.FourDimensionalThreeFermionLoopholeAssessment) :
    (framework.supercurrentCouplesToThreeFermionChannelAt
        framework.threeFermionChannel framework.fourDimensionalGUTRegime →
      framework.threeFermionChannelWouldAbsorbThreeZeroModesAt
        framework.threeFermionChannel framework.fourDimensionalGUTRegime) ∧
      framework.reasonablySimpleFourDimensionalModelScopeAt
        framework.fourDimensionalGUTRegime ∧
        framework.simpleModelAnalysisAppearsToExcludeThreeFermionCouplingAt
          framework.threeFermionChannel framework.fourDimensionalGUTRegime ∧
          ¬framework.supercurrentCouplesToThreeFermionChannelAt
            framework.threeFermionChannel
              framework.fourDimensionalGUTRegime :=
  assessment

theorem broken_and_unbroken_gauge_instantons_keep_distinct_zero_mode_status
    (framework : PaperFramework)
    (assessment : framework.FourDimensionalGaugeSectorZeroModeAssessment) :
    framework.brokenGaugeInstanton = framework.instanton ∧
      framework.instantonLiesInBrokenGaugePartAt
        framework.brokenGaugeInstanton framework.fourDimensionalGUTRegime ∧
        framework.fermionZeroModeCount framework.brokenGaugeInstanton = 4 ∧
          ¬framework.twoSuperchargesAnnihilateInstantonAt
            framework.brokenGaugeInstanton
              framework.fourDimensionalGUTRegime ∧
            framework.instantonLiesInUnbrokenGaugeSymmetryAt
              framework.unbrokenGaugeInstanton
                framework.fourDimensionalGUTRegime ∧
              framework.twoSuperchargesAnnihilateInstantonAt
                framework.unbrokenGaugeInstanton
                  framework.fourDimensionalGUTRegime ∧
                framework.fermionZeroModeCount
                    framework.unbrokenGaugeInstanton = 2 ∧
                  framework.unbrokenGaugeInstantonDynamicsDeferredAt
                    framework.fourDimensionalGUTRegime :=
  assessment

theorem four_dimensional_obstruction_retains_qualified_loopholes
    (framework : PaperFramework)
    (calculation : framework.FourDimensionalZeroModeCalculation)
    (threeFermion :
      framework.FourDimensionalThreeFermionLoopholeAssessment)
    (gaugeSectors :
      framework.FourDimensionalGaugeSectorZeroModeAssessment) :
    ¬framework.StraightforwardFourDimensionalInstantonRouteWorks ∧
      framework.FourDimensionalThreeFermionLoopholeAssessment ∧
        framework.FourDimensionalGaugeSectorZeroModeAssessment :=
  ⟨calculation.2.2, threeFermion, gaugeSectors⟩

/-! ## Gravitational instantons -/

def LocalSupersymmetryMassCriterion
    (framework : PaperFramework) (regime : Regime) : Prop :=
  framework.localSupersymmetryBrokenAt regime ↔
    framework.raritaSchwingerFieldMassiveAt regime

def PureSupergravityInstantonObstruction
    (framework : PaperFramework) : Prop :=
  ¬framework.asymptoticallyEuclideanInstantonExistsAt
      framework.pureSupergravityRegime ∧
    ¬framework.masslessSpinHalfForSuperHiggsExistsAt
      framework.pureSupergravityRegime

def GravityMatterTwoZeroModeSetup
    (framework : PaperFramework) : Prop :=
  framework.asymptoticallyEuclideanInstantonExistsAt
      framework.gravityMatterRegime ∧
    framework.gravitationalInstantonZeroModeCountAt
        framework.gravityMatterRegime = 2 ∧
      framework.masslessSpinHalfForSuperHiggsExistsAt
        framework.gravityMatterRegime

def GravitationalMassGenerationCalculation
    (framework : PaperFramework) : Prop :=
  framework.GravityMatterTwoZeroModeSetup →
    framework.raritaSchwingerFieldMassiveAt
      framework.gravityMatterRegime

theorem pure_supergravity_instanton_route_is_blocked
    (framework : PaperFramework)
    (obstruction : framework.PureSupergravityInstantonObstruction) :
    ¬framework.asymptoticallyEuclideanInstantonExistsAt
        framework.pureSupergravityRegime ∧
      ¬framework.masslessSpinHalfForSuperHiggsExistsAt
        framework.pureSupergravityRegime :=
  obstruction

theorem gravity_matter_two_zero_mode_route_conditionally_breaks_supersymmetry
    (framework : PaperFramework)
    (setup : framework.GravityMatterTwoZeroModeSetup)
    (massCalculation : framework.GravitationalMassGenerationCalculation)
    (criterion :
      framework.LocalSupersymmetryMassCriterion
        framework.gravityMatterRegime) :
    framework.localSupersymmetryBrokenAt
      framework.gravityMatterRegime :=
  criterion.mpr (massCalculation setup)

/-! ## Strong-coupling technicolor proposal -/

def SupersymmetricTechnicolorSetup
    (framework : PaperFramework) : Prop :=
  framework.strongGaugeDynamicsAt framework.technicolorRegime ∧
    framework.boundGoldstinoExistsAt framework.technicolorRegime

def BoundGoldstinoBreakingBridge
    (framework : PaperFramework) : Prop :=
  framework.SupersymmetricTechnicolorSetup →
    framework.SupersymmetryBrokenAt framework.technicolorRegime ∧
      framework.electroweakSymmetryBrokenAt framework.technicolorRegime

theorem bound_goldstino_would_break_supersymmetry_and_electroweak_symmetry
    (framework : PaperFramework)
    (setup : framework.SupersymmetricTechnicolorSetup)
    (bridge : framework.BoundGoldstinoBreakingBridge) :
    framework.SupersymmetryBrokenAt framework.technicolorRegime ∧
    framework.electroweakSymmetryBrokenAt framework.technicolorRegime :=
  bridge setup

namespace GoldstinoCouplingData

structure ReducedGoldstinoCouplingReadout where
  fermionMassValue : Real
  fermionChargeValue : Real
  derivativeSupercurrentCouplingValue : Real
  nonderivativeSupercurrentCouplingValue : Real

def ReducedGoldstinoCouplingReadout.HasMasslessFermion
    (readout : ReducedGoldstinoCouplingReadout) : Prop :=
  readout.fermionMassValue = 0

def ReducedGoldstinoCouplingReadout.HasNeutralFermion
    (readout : ReducedGoldstinoCouplingReadout) : Prop :=
  readout.fermionChargeValue = 0

def ReducedGoldstinoCouplingReadout.HasDerivativeSupercurrentCoupling
    (readout : ReducedGoldstinoCouplingReadout) : Prop :=
  readout.derivativeSupercurrentCouplingValue ≠ 0

def ReducedGoldstinoCouplingReadout.HasGoldstinoSupercurrentCoupling
    (readout : ReducedGoldstinoCouplingReadout) : Prop :=
  readout.HasMasslessFermion ∧
    readout.HasNeutralFermion ∧
      readout.nonderivativeSupercurrentCouplingValue ≠ 0

noncomputable def derivativeNeutralFermionWithoutGoldstinoCoupling :
    ReducedGoldstinoCouplingReadout where
  fermionMassValue := 0
  fermionChargeValue := 0
  derivativeSupercurrentCouplingValue := 1
  nonderivativeSupercurrentCouplingValue := 0

theorem derivative_massless_neutral_fermion_does_not_supply_goldstino :
    derivativeNeutralFermionWithoutGoldstinoCoupling.HasMasslessFermion ∧
      derivativeNeutralFermionWithoutGoldstinoCoupling.HasNeutralFermion ∧
        derivativeNeutralFermionWithoutGoldstinoCoupling.HasDerivativeSupercurrentCoupling ∧
          ¬derivativeNeutralFermionWithoutGoldstinoCoupling.HasGoldstinoSupercurrentCoupling := by
  norm_num [ReducedGoldstinoCouplingReadout.HasMasslessFermion,
    ReducedGoldstinoCouplingReadout.HasNeutralFermion,
    ReducedGoldstinoCouplingReadout.HasDerivativeSupercurrentCoupling,
    ReducedGoldstinoCouplingReadout.HasGoldstinoSupercurrentCoupling,
    derivativeNeutralFermionWithoutGoldstinoCoupling]

end GoldstinoCouplingData

namespace FourDimensionalZeroModeData

structure ReducedInstantonZeroModeReadout where
  countedFermionZeroModes : Nat
  unresolvedThreeFermionCouplingCount : Nat

def ReducedInstantonZeroModeReadout.HasFourFermionZeroModes
    (readout : ReducedInstantonZeroModeReadout) : Prop :=
  readout.countedFermionZeroModes = 4

def ReducedInstantonZeroModeReadout.HasClosedThreeFermionLoophole
    (readout : ReducedInstantonZeroModeReadout) : Prop :=
  readout.unresolvedThreeFermionCouplingCount = 0

def fourZeroModesWithUnresolvedThreeFermionCoupling :
    ReducedInstantonZeroModeReadout where
  countedFermionZeroModes := 4
  unresolvedThreeFermionCouplingCount := 1

theorem four_zero_mode_count_does_not_close_three_fermion_loophole :
    fourZeroModesWithUnresolvedThreeFermionCoupling.HasFourFermionZeroModes ∧
      ¬fourZeroModesWithUnresolvedThreeFermionCoupling.HasClosedThreeFermionLoophole := by
  norm_num [ReducedInstantonZeroModeReadout.HasFourFermionZeroModes,
    ReducedInstantonZeroModeReadout.HasClosedThreeFermionLoophole,
    fourZeroModesWithUnresolvedThreeFermionCoupling]

structure ReducedUnbrokenGaugeInstantonReadout where
  candidateGaugeInstantonZeroModeCount : Nat
  completedSupersymmetryBreakingCalculationCount : Nat

def ReducedUnbrokenGaugeInstantonReadout.HasTwoZeroModeCandidate
    (readout : ReducedUnbrokenGaugeInstantonReadout) : Prop :=
  readout.candidateGaugeInstantonZeroModeCount = 2

def ReducedUnbrokenGaugeInstantonReadout.HasEstablishedSupersymmetryBreaking
    (readout : ReducedUnbrokenGaugeInstantonReadout) : Prop :=
  0 < readout.completedSupersymmetryBreakingCalculationCount

def deferredTwoZeroModeInstantonWithoutBreakingCalculation :
    ReducedUnbrokenGaugeInstantonReadout where
  candidateGaugeInstantonZeroModeCount := 2
  completedSupersymmetryBreakingCalculationCount := 0

theorem deferred_unbroken_two_zero_mode_sector_does_not_establish_breaking :
    deferredTwoZeroModeInstantonWithoutBreakingCalculation.HasTwoZeroModeCandidate ∧
      ¬deferredTwoZeroModeInstantonWithoutBreakingCalculation.HasEstablishedSupersymmetryBreaking := by
  norm_num [ReducedUnbrokenGaugeInstantonReadout.HasTwoZeroModeCandidate,
    ReducedUnbrokenGaugeInstantonReadout.HasEstablishedSupersymmetryBreaking,
    deferredTwoZeroModeInstantonWithoutBreakingCalculation]

end FourDimensionalZeroModeData

structure ChiralOrderData where
  chiralSymmetryBroken : Bool
  fermionBilinearNonzero : Bool
  scalarBilinearNonzero : Bool
  supersymmetryBroken : Bool

namespace ChiralOrderData

def scalarOnlyCountermodel : ChiralOrderData where
  chiralSymmetryBroken := true
  fermionBilinearNonzero := false
  scalarBilinearNonzero := true
  supersymmetryBroken := false

theorem chiral_breaking_does_not_logically_force_supersymmetry_breaking :
    scalarOnlyCountermodel.chiralSymmetryBroken = true ∧
      scalarOnlyCountermodel.scalarBilinearNonzero = true ∧
        scalarOnlyCountermodel.fermionBilinearNonzero = false ∧
          scalarOnlyCountermodel.supersymmetryBroken = false := by
  decide

end ChiralOrderData

namespace ChiralCondensateCountermodels

structure ReducedChiralCondensateReadout where
  scalarCondensateValue : Real
  fermionCondensateValue : Real
  vacuumEnergyDensityValue : Real

def ReducedChiralCondensateReadout.HasBrokenScalarChiralSymmetry
    (readout : ReducedChiralCondensateReadout) : Prop :=
  readout.scalarCondensateValue ≠ 0

def ReducedChiralCondensateReadout.HasSupersymmetryBreakingOrderParameter
    (readout : ReducedChiralCondensateReadout) : Prop :=
  readout.fermionCondensateValue ≠ 0 ∨
    0 < readout.vacuumEnergyDensityValue

noncomputable def scalarCondensateWithoutSupersymmetryBreaking :
    ReducedChiralCondensateReadout where
  scalarCondensateValue := 1
  fermionCondensateValue := 0
  vacuumEnergyDensityValue := 0

theorem scalar_chiral_condensate_does_not_force_supersymmetry_breaking :
    scalarCondensateWithoutSupersymmetryBreaking.HasBrokenScalarChiralSymmetry ∧
      ¬scalarCondensateWithoutSupersymmetryBreaking.HasSupersymmetryBreakingOrderParameter := by
  norm_num [ReducedChiralCondensateReadout.HasBrokenScalarChiralSymmetry,
    ReducedChiralCondensateReadout.HasSupersymmetryBreakingOrderParameter,
    scalarCondensateWithoutSupersymmetryBreaking]

end ChiralCondensateCountermodels

namespace SourceFormulaCountermodels

open GoldstinoCurrentFormulaReadout
open SupersymmetricQuantumMechanicsFormulaReadout
open MonopoleInstantonFormulaReadout

noncomputable def wrongGoldstinoSquaredCoupling :
    GoldstinoCurrentFormulaReadout :=
  { GoldstinoCurrentFormulaReadout.originalGoldstinoCurrentReadout with
      vacuumEnergyDensityValue := 3 }

theorem positive_vacuum_energy_does_not_determine_goldstino_coupling_formula :
    0 < wrongGoldstinoSquaredCoupling.vacuumEnergyDensityValue ∧
      ¬wrongGoldstinoSquaredCoupling.EquationSevenVacuumCouplingAt := by
  norm_num [GoldstinoCurrentFormulaReadout.EquationSevenVacuumCouplingAt,
    wrongGoldstinoSquaredCoupling,
    GoldstinoCurrentFormulaReadout.originalGoldstinoCurrentReadout]

noncomputable def derivativeOnlyCurrent : GoldstinoCurrentFormulaReadout :=
  { GoldstinoCurrentFormulaReadout.originalGoldstinoCurrentReadout with
      vacuumEnergyDensityValue := 0
      nonderivativeCouplingValue := 0
      currentAlgebraSurfaceResidue := 0 }

theorem derivative_current_coefficient_does_not_give_nonzero_soft_coupling :
    (derivativeOnlyCurrent.DerivativeCurrentMatrixElementAt ∧
      derivativeOnlyCurrent.derivativeCouplingCoefficient ≠ 0) ∧
        ¬derivativeOnlyCurrent.derivativeMatrixElementAt 0 ≠ 0 := by
  constructor
  · constructor
    · intro momentum
      simp [derivativeOnlyCurrent,
        GoldstinoCurrentFormulaReadout.originalGoldstinoCurrentReadout]
    · norm_num [derivativeOnlyCurrent,
        GoldstinoCurrentFormulaReadout.originalGoldstinoCurrentReadout]
  · norm_num [derivativeOnlyCurrent,
      GoldstinoCurrentFormulaReadout.originalGoldstinoCurrentReadout]

theorem correct_current_falloff_does_not_supply_nonzero_surface_residue :
    derivativeOnlyCurrent.currentTwoPointFalloffPower = 3 ∧
      ¬0 < derivativeOnlyCurrent.currentAlgebraSurfaceResidue := by
  norm_num [derivativeOnlyCurrent,
    GoldstinoCurrentFormulaReadout.originalGoldstinoCurrentReadout]

theorem derivative_supercurrent_formula_does_not_supply_goldstino_coupling :
    derivativeOnlyCurrent.DerivativeCurrentMatrixElementAt ∧
      ¬derivativeOnlyCurrent.nonderivativeCouplingValue ≠ 0 := by
  constructor
  · exact
      derivative_current_coefficient_does_not_give_nonzero_soft_coupling.1.1
  · norm_num [derivativeOnlyCurrent,
      GoldstinoCurrentFormulaReadout.originalGoldstinoCurrentReadout]

noncomputable def wrongCurrentSurfacePole : GoldstinoCurrentFormulaReadout :=
  { GoldstinoCurrentFormulaReadout.originalGoldstinoCurrentReadout with
      currentTwoPointFalloffPower := 4 }

theorem vacuum_coupling_identity_does_not_supply_goldstino_surface_pole :
    wrongCurrentSurfacePole.EquationSevenVacuumCouplingAt ∧
      ¬wrongCurrentSurfacePole.GoldstinoSurfaceTermAt := by
  norm_num [GoldstinoCurrentFormulaReadout.EquationSevenVacuumCouplingAt,
    GoldstinoCurrentFormulaReadout.GoldstinoSurfaceTermAt,
    wrongCurrentSurfacePole,
    GoldstinoCurrentFormulaReadout.originalGoldstinoCurrentReadout]

theorem two_classical_zeros_do_not_supply_a_normalizable_exact_state :
    quadraticTwoZeroWitnessReadout.TwoZeroSuperpotentialAt ∧
      ¬∃ component : QuantumMechanicsSpinComponent,
        quadraticTwoZeroWitnessReadout.SpinComponentNormalizableAt
          component := by
  have source :=
    quadratic_two_zero_witness_realizes_original_general_equations
  refine ⟨source.2.2.2.1, ?_⟩
  rintro ⟨component, normalizable⟩
  exact two_zero_model_has_no_normalizable_zero_energy_spin_component
    _ source component normalizable

theorem one_decaying_tail_does_not_make_a_spin_component_normalizable :
    quadraticTwoZeroWitnessReadout.tailLeadingExponentCoefficientAt
        .up .negativeInfinity < 0 ∧
      ¬quadraticTwoZeroWitnessReadout.SpinComponentNormalizableAt
        .up := by
  constructor
  · norm_num [quadraticTwoZeroWitnessReadout]
  · exact two_zero_model_has_no_normalizable_zero_energy_spin_component _
      quadratic_two_zero_witness_realizes_original_general_equations
      .up

def CorrectSuperchargeScalarCoefficientsAt
    (readout : SupersymmetricQuantumMechanicsFormulaReadout) : Prop :=
  readout.firstSuperchargeMomentumCoefficient = (1 / 2 : Real) ∧
    readout.firstSuperchargePotentialCoefficient = (1 / 2 : Real) ∧
      readout.secondSuperchargeMomentumCoefficient = (1 / 2 : Real) ∧
        readout.secondSuperchargePotentialCoefficient = -(1 / 2 : Real)

noncomputable def swappedPauliAxisSupercharges :
    SupersymmetricQuantumMechanicsFormulaReadout :=
  { quadraticTwoZeroWitnessReadout with
      firstSuperchargeMomentumAxis := .sigmaTwo }

theorem scalar_supercharge_coefficients_do_not_determine_pauli_axis_assignment :
    CorrectSuperchargeScalarCoefficientsAt swappedPauliAxisSupercharges ∧
      ¬swappedPauliAxisSupercharges.EquationTwentyEightSuperchargesAt := by
  constructor
  · norm_num [CorrectSuperchargeScalarCoefficientsAt,
      swappedPauliAxisSupercharges, quadraticTwoZeroWitnessReadout]
  · intro supercharges
    cases supercharges.1

noncomputable def wrongSpinDerivativeHamiltonian :
    SupersymmetricQuantumMechanicsFormulaReadout :=
  { quadraticTwoZeroWitnessReadout with
      hamiltonianValueAt := fun position momentum _component =>
        (momentum ^ 2 + (position ^ 2 - 1) ^ 2) / 2 }

theorem correct_supercharges_do_not_supply_hamiltonian_spin_derivative :
    wrongSpinDerivativeHamiltonian.EquationTwentyEightSuperchargesAt ∧
      ¬wrongSpinDerivativeHamiltonian.EquationTwentyNineHamiltonianAt := by
  constructor
  · exact
      quadratic_two_zero_witness_realizes_original_general_equations.2.1
  · intro hamiltonian
    have contradiction := hamiltonian.2 1 0 .up
    norm_num [wrongSpinDerivativeHamiltonian,
      quadraticTwoZeroWitnessReadout,
      quantumMechanicsSpinEigenvalue] at contradiction
    change (0 : Real) = (0 : Real) ^ 2 + (2 : Real) at contradiction
    norm_num at contradiction

def HamiltonianNumericFormulaAt
    (readout : SupersymmetricQuantumMechanicsFormulaReadout) : Prop :=
  ∀ position momentum component,
    readout.hamiltonianValueAt position momentum component =
      (momentum ^ 2 + readout.superpotentialValueAt position ^ 2 +
        readout.planckConstantValue *
          quantumMechanicsSpinEigenvalue component *
            readout.superpotentialDerivativeValueAt position) / 2

noncomputable def wrongHamiltonianPauliAxis :
    SupersymmetricQuantumMechanicsFormulaReadout :=
  { quadraticTwoZeroWitnessReadout with
      hamiltonianSpinAxis := .sigmaOne }

theorem numerical_hamiltonian_formula_does_not_determine_sigma_three_axis :
    HamiltonianNumericFormulaAt wrongHamiltonianPauliAxis ∧
      ¬wrongHamiltonianPauliAxis.EquationTwentyNineHamiltonianAt := by
  constructor
  · exact
      quadratic_two_zero_witness_realizes_original_general_equations.2.2.1.2
  · intro hamiltonian
    cases hamiltonian.1

def HiggsedGaugeBreakingAt
    (readout : MonopoleInstantonFormulaReadout) : Prop :=
  readout.ultravioletGaugeGroup = .suTwo ∧
    readout.residualGaugeGroup = .uOne ∧
      readout.vacuumBranch = .higgsed ∧
        readout.higgsFieldMagnitudeValue = readout.higgsVacuumMagnitude

def SymmetricGaugeVacuumAt
    (readout : MonopoleInstantonFormulaReadout) : Prop :=
  readout.ultravioletGaugeGroup = .suTwo ∧
    readout.residualGaugeGroup = .suTwo ∧
      readout.vacuumBranch = .symmetric ∧
        readout.higgsFieldMagnitudeValue = 0

noncomputable def symmetricUnresolvedGaugeVacuum :
    MonopoleInstantonFormulaReadout :=
  { originalMonopoleInstantonReadout with
      residualGaugeGroup := .suTwo
      vacuumBranch := .symmetric
      higgsFieldMagnitudeValue := 0 }

theorem symmetric_su_two_vacuum_is_not_the_analyzed_higgsed_monopole_branch :
    SymmetricGaugeVacuumAt symmetricUnresolvedGaugeVacuum ∧
      ¬symmetricUnresolvedGaugeVacuum.FormulaDomainAt := by
  constructor
  · norm_num [SymmetricGaugeVacuumAt, symmetricUnresolvedGaugeVacuum,
      originalMonopoleInstantonReadout]
  · intro selected
    cases selected.2.2.2.2.1

noncomputable def higgsedVacuumWithoutMasslessFermion :
    MonopoleInstantonFormulaReadout :=
  { originalMonopoleInstantonReadout with
      masslessFermionCount := 0 }

theorem higgsed_gauge_breaking_does_not_supply_massless_goldstino_candidate :
    HiggsedGaugeBreakingAt higgsedVacuumWithoutMasslessFermion ∧
      ¬higgsedVacuumWithoutMasslessFermion.masslessFermionCount = 1 := by
  norm_num [HiggsedGaugeBreakingAt, higgsedVacuumWithoutMasslessFermion,
    originalMonopoleInstantonReadout]

noncomputable def higgsedVacuumWithoutHiggsTriplet :
    MonopoleInstantonFormulaReadout :=
  { originalMonopoleInstantonReadout with
      higgsTripletComponentCount := 1 }

theorem higgsed_gauge_breaking_does_not_determine_higgs_triplet_content :
    HiggsedGaugeBreakingAt higgsedVacuumWithoutHiggsTriplet ∧
      ¬higgsedVacuumWithoutHiggsTriplet.higgsTripletComponentCount = 3 := by
  norm_num [HiggsedGaugeBreakingAt, higgsedVacuumWithoutHiggsTriplet,
    originalMonopoleInstantonReadout]

noncomputable def chargedMonopoleWithoutBianchiReduction :
    MonopoleInstantonFormulaReadout :=
  { originalMonopoleInstantonReadout with
      covariantMagneticDivergenceValue := 1 }

def OppositeNonzeroMagneticChargesAt
    (readout : MonopoleInstantonFormulaReadout) : Prop :=
  readout.instantonTopologicalCharge = 1 ∧
    readout.antiInstantonTopologicalCharge = -1 ∧
      readout.instantonMagneticFluxValue ≠ 0 ∧
        readout.antiInstantonMagneticFluxValue =
          -readout.instantonMagneticFluxValue

theorem opposite_nonzero_monopole_fluxes_do_not_supply_bianchi_identity :
    OppositeNonzeroMagneticChargesAt chargedMonopoleWithoutBianchiReduction ∧
      ¬chargedMonopoleWithoutBianchiReduction.OppositeTopologicalChargesAt := by
  constructor
  · refine ⟨rfl, rfl, ?_, rfl⟩
    exact ne_of_gt Real.pi_pos
  · intro monopoles
    have bianchi := monopoles.2.2.2.2.2.2.1
    norm_num [chargedMonopoleWithoutBianchiReduction,
      originalMonopoleInstantonReadout] at bianchi

noncomputable def higgsedOnlyScalarPotential :
    MonopoleInstantonFormulaReadout :=
  { originalMonopoleInstantonReadout with
      scalarPotentialValueAtMagnitude := fun magnitude =>
        (magnitude - 1) ^ 2 }

def SelectedHiggsedZeroEnergyAt
    (readout : MonopoleInstantonFormulaReadout) : Prop :=
  readout.vacuumBranch = .higgsed ∧
    readout.scalarPotentialValueAtMagnitude
      readout.higgsVacuumMagnitude = 0

theorem selected_higgsed_zero_energy_does_not_supply_the_symmetric_vacuum :
    SelectedHiggsedZeroEnergyAt higgsedOnlyScalarPotential ∧
      ¬higgsedOnlyScalarPotential.scalarPotentialValueAtMagnitude 0 = 0 := by
  constructor
  · refine ⟨rfl, ?_⟩
    change ((1 : Real) - 1) ^ 2 = 0
    norm_num
  · change ¬((0 : Real) - 1) ^ 2 = 0
    norm_num

def TwoTotalModesAndBilinearCapacityAt
    (readout : MonopoleInstantonFormulaReadout) : Prop :=
  readout.instantonFermionZeroModeCount = 2 ∧
    readout.antiInstantonFermionZeroModeCount = 2 ∧
      readout.orderParameterInsertionCapacity = 2

noncomputable def sameSpeciesZeroModeMonopole :
    MonopoleInstantonFormulaReadout :=
  { originalMonopoleInstantonReadout with
      instantonGauginoZeroModeCount := 2
      instantonHiggsinoZeroModeCount := 0 }

theorem two_total_zero_modes_do_not_supply_mixed_fermion_bilinear_saturation :
    TwoTotalModesAndBilinearCapacityAt sameSpeciesZeroModeMonopole ∧
      ¬sameSpeciesZeroModeMonopole.TwoZeroModeSaturationAt := by
  constructor
  · norm_num [TwoTotalModesAndBilinearCapacityAt, sameSpeciesZeroModeMonopole,
      originalMonopoleInstantonReadout]
  · intro saturation
    have mismatch := saturation.2.2.1
    norm_num [sameSpeciesZeroModeMonopole,
      originalMonopoleInstantonReadout] at mismatch

def VacuumInsertionSaturatesAt
    (readout : MonopoleInstantonFormulaReadout) : Prop :=
  readout.instantonFermionZeroModeCount ≤ readout.vacuumInsertionCapacity

def OrderParameterInsertionSaturatesAt
    (readout : MonopoleInstantonFormulaReadout) : Prop :=
  readout.instantonFermionZeroModeCount ≤
    readout.orderParameterInsertionCapacity

theorem two_fermion_zero_modes_do_not_saturate_a_vacuum_insertion :
    originalMonopoleInstantonReadout.TwoZeroModeSaturationAt ∧
      ¬VacuumInsertionSaturatesAt
        originalMonopoleInstantonReadout := by
  constructor
  · exact
      original_monopole_and_deformation_formulas_are_nonvacuously_realized.1.2.2.1
  · norm_num [VacuumInsertionSaturatesAt,
      MonopoleInstantonFormulaReadout.originalMonopoleInstantonReadout]

theorem bilinear_saturation_does_not_imply_vacuum_saturation :
    OrderParameterInsertionSaturatesAt
        MonopoleInstantonFormulaReadout.originalMonopoleInstantonReadout ∧
      ¬VacuumInsertionSaturatesAt
        MonopoleInstantonFormulaReadout.originalMonopoleInstantonReadout := by
  norm_num [OrderParameterInsertionSaturatesAt, VacuumInsertionSaturatesAt,
    MonopoleInstantonFormulaReadout.originalMonopoleInstantonReadout]

theorem nonzero_monopole_insertion_does_not_prevent_signed_cancellation :
    originalMonopoleInstantonReadout.instantonTopologicalIntegral ≠ 0 ∧
      ¬originalMonopoleInstantonReadout.undeformedSignedOrderParameter ≠ 0 := by
  constructor
  · exact ne_of_gt Real.pi_pos
  · norm_num [MonopoleInstantonFormulaReadout.originalMonopoleInstantonReadout]

theorem opposite_monopole_charges_do_not_make_undeformed_weights_unequal :
    originalMonopoleInstantonReadout.OppositeTopologicalChargesAt ∧
      ¬originalMonopoleInstantonReadout.undeformedInstantonWeight ≠
        originalMonopoleInstantonReadout.undeformedAntiInstantonWeight := by
  constructor
  · exact
      original_monopole_and_deformation_formulas_are_nonvacuously_realized.1.2.1
  · norm_num [MonopoleInstantonFormulaReadout.originalMonopoleInstantonReadout]

noncomputable def totalDerivativeOnlyMonopoleReadout :
    MonopoleInstantonFormulaReadout :=
  { MonopoleInstantonFormulaReadout.originalMonopoleInstantonReadout with
      deformedInstantonWeight := 1
      deformedAntiInstantonWeight := 1
      deformedSignedOrderParameter := 0
      genuineDiscreteBreakingContribution := 0 }

theorem total_derivative_theta_term_does_not_supply_genuine_discrete_breaking :
    (totalDerivativeOnlyMonopoleReadout.OppositeTopologicalChargesAt ∧
      totalDerivativeOnlyMonopoleReadout.totalDerivativeThetaContribution = 0) ∧
        ¬totalDerivativeOnlyMonopoleReadout.GenuineDiscreteBreakingDeformationAt := by
  constructor
  · constructor
    · exact
        original_monopole_and_deformation_formulas_are_nonvacuously_realized.1.2.1
    · rfl
  · intro deformation
    exact deformation.2.2.1 rfl

theorem two_zero_modes_do_not_supply_genuine_discrete_breaking :
    totalDerivativeOnlyMonopoleReadout.TwoZeroModeSaturationAt ∧
      ¬totalDerivativeOnlyMonopoleReadout.GenuineDiscreteBreakingDeformationAt := by
  constructor
  · exact
      original_monopole_and_deformation_formulas_are_nonvacuously_realized.1.2.2.1
  · exact total_derivative_theta_term_does_not_supply_genuine_discrete_breaking.2

noncomputable def equalWeightSameChargeMonopoles :
    MonopoleInstantonFormulaReadout :=
  { MonopoleInstantonFormulaReadout.originalMonopoleInstantonReadout with
      antiInstantonTopologicalCharge := 1
      antiInstantonMagneticFluxValue := Real.pi
      antiInstantonTopologicalIntegral := Real.pi
      antiInstantonBulkOrderParameterValue := Real.pi
      undeformedSignedOrderParameter := 2 }

theorem equal_weights_do_not_cancel_without_opposite_topological_charges :
    equalWeightSameChargeMonopoles.undeformedInstantonWeight =
        equalWeightSameChargeMonopoles.undeformedAntiInstantonWeight ∧
      ¬equalWeightSameChargeMonopoles.undeformedSignedOrderParameter = 0 := by
  norm_num [equalWeightSameChargeMonopoles,
    MonopoleInstantonFormulaReadout.originalMonopoleInstantonReadout]

structure DimensionScopedBreakingReadout where
  threeDimensionalInstantonReadout : MonopoleInstantonFormulaReadout
  fourDimensionalVacuumEnergyDensity : Real
  fourDimensionalOrderParameterValue : Real

def DimensionScopedBreakingReadout.FourDimensionalBreakingAt
    (readout : DimensionScopedBreakingReadout) : Prop :=
  0 < readout.fourDimensionalVacuumEnergyDensity ∨
    readout.fourDimensionalOrderParameterValue ≠ 0

noncomputable def threeDimensionalBreakingWithUnbrokenFourDimensionalSector :
    DimensionScopedBreakingReadout where
  threeDimensionalInstantonReadout :=
    MonopoleInstantonFormulaReadout.originalMonopoleInstantonReadout
  fourDimensionalVacuumEnergyDensity := 0
  fourDimensionalOrderParameterValue := 0

theorem three_dimensional_deformed_weights_do_not_establish_four_dimensional_breaking :
    MonopoleInstantonFormulaReadout.SourceDeformationFormulaAt
        threeDimensionalBreakingWithUnbrokenFourDimensionalSector.threeDimensionalInstantonReadout ∧
      ¬threeDimensionalBreakingWithUnbrokenFourDimensionalSector.FourDimensionalBreakingAt := by
  constructor
  · exact original_monopole_and_deformation_formulas_are_nonvacuously_realized
  · norm_num [DimensionScopedBreakingReadout.FourDimensionalBreakingAt,
      threeDimensionalBreakingWithUnbrokenFourDimensionalSector]

structure PerturbativeVersusExactVacuumReadout where
  finiteOrderVacuumEnergyAt : Nat -> Real
  exactVacuumEnergy : Real
  nonperturbativeTunnelingAction : Real

def PerturbativeVersusExactVacuumReadout.AllFiniteOrderEnergiesVanishAt
    (readout : PerturbativeVersusExactVacuumReadout) : Prop :=
  (∀ order : Nat, readout.finiteOrderVacuumEnergyAt order = 0) ∧
    0 < readout.nonperturbativeTunnelingAction

def PerturbativeVersusExactVacuumReadout.ExactZeroEnergyVacuumAt
    (readout : PerturbativeVersusExactVacuumReadout) : Prop :=
  readout.exactVacuumEnergy = 0

noncomputable def finiteOrderProtectionWithExactBreaking :
    PerturbativeVersusExactVacuumReadout where
  finiteOrderVacuumEnergyAt := fun _ => 0
  exactVacuumEnergy := 1
  nonperturbativeTunnelingAction := 1

theorem finite_order_zero_vacuum_energy_does_not_imply_exact_unbroken_vacuum :
    finiteOrderProtectionWithExactBreaking.AllFiniteOrderEnergiesVanishAt ∧
      ¬finiteOrderProtectionWithExactBreaking.ExactZeroEnergyVacuumAt := by
  norm_num [PerturbativeVersusExactVacuumReadout.AllFiniteOrderEnergiesVanishAt,
    PerturbativeVersusExactVacuumReadout.ExactZeroEnergyVacuumAt,
    finiteOrderProtectionWithExactBreaking]

end SourceFormulaCountermodels

/-! ## Paper-level scope -/

def PaperScopeAssessment
    (framework : PaperFramework) : Prop :=
  framework.discussionIsQualitativeAt framework.paperAssessmentRegime ∧
    ¬framework.realisticFourDimensionalMechanismEstablishedAt
        framework.fourDimensionalGUTRegime ∧
      ¬framework.globalBreakingWithZeroVacuumEnergyPossibleAt
          framework.globalVacuumRegime ∧
        framework.supergravityBreakingWithZeroVacuumEnergyPossibleAt
          framework.gravityMatterRegime

theorem paper_scope_excludes_realistic_four_dimensional_mechanism
    (framework : PaperFramework)
    (assessment : framework.PaperScopeAssessment) :
    ¬framework.realisticFourDimensionalMechanismEstablishedAt
      framework.fourDimensionalGUTRegime :=
  assessment.2.1

theorem paper_scope_distinguishes_global_and_local_vacuum_energy
    (framework : PaperFramework)
    (assessment : framework.PaperScopeAssessment) :
    ¬framework.globalBreakingWithZeroVacuumEnergyPossibleAt
        framework.globalVacuumRegime ∧
      framework.supergravityBreakingWithZeroVacuumEnergyPossibleAt
        framework.gravityMatterRegime :=
  ⟨assessment.2.2.1, assessment.2.2.2⟩

theorem qualitative_scope_and_no_mechanism_keep_question_open
    (framework : PaperFramework)
    (assessment : framework.PaperScopeAssessment)
    (noRealisticMechanism :
      ¬framework.realisticFourDimensionalMechanismEstablishedAt
        framework.fourDimensionalGUTRegime) :
    framework.discussionIsQualitativeAt
        framework.paperAssessmentRegime ∧
      ¬framework.realisticFourDimensionalMechanismEstablishedAt
        framework.fourDimensionalGUTRegime :=
  ⟨assessment.1, noRealisticMechanism⟩

theorem paper_concludes_four_dimensional_mechanism_remains_open
    (framework : PaperFramework)
    (assessment : framework.PaperScopeAssessment) :
    framework.discussionIsQualitativeAt framework.paperAssessmentRegime ∧
      ¬framework.realisticFourDimensionalMechanismEstablishedAt
          framework.fourDimensionalGUTRegime ∧
        ¬framework.globalBreakingWithZeroVacuumEnergyPossibleAt
            framework.globalVacuumRegime ∧
          framework.supergravityBreakingWithZeroVacuumEnergyPossibleAt
            framework.gravityMatterRegime :=
  assessment

end DynamicalBreakingFramework

end PhysicsLogic.Papers.WittenDynamicalBreaking1981
