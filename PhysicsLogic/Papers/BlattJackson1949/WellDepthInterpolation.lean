import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The Literal Well-Depth Interpolations in Table V

Blatt-Jackson 1949, printed p. 37. These are numerical approximations, not
exact potential solutions. The ellipses in part III are not set to zero in
the physical depth: the printed truncation is compared with that depth by
an explicit error claim. The printed interval is distinct from accuracy at
an actual physical input. In particular, the literal Yukawa row of part I
does not support a uniform positive-depth interpretation on that interval.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogic.Papers.BlattJackson1949.WellDepthInterpolation

noncomputable section

inductive Shape where
  | square | gaussian | exponential | yukawa
deriving DecidableEq, Repr

inductive Coordinate where
  | inverseLengthEffectiveRange | inverseLengthIntrinsicRange | bindingMomentumIntrinsicRange
deriving DecidableEq, Repr

def effectiveRangeNumerator (shape : Shape) (x : Real) : Real :=
  match shape with
  | .square => 1 - 1.574 * x + 0.353 * x ^ 2
  | .gaussian => 1 - 2.030 * x + 0.587 * x ^ 2
  | .exponential => 1 - 2.9739 * x + 1.3602 * x ^ 2
  | .yukawa => 1 - 3.5093 * x + 2.0354 * x ^ 2

def effectiveRangeDenominator (shape : Shape) (x : Real) : Real :=
  match shape with
  | .square => 1 - 2.384 * x + 1.30 * x ^ 2
  | .gaussian => 1 - 2.810 * x + 1.805 * x ^ 2
  | .exponential => 1 - 3.7134 * x + 3.1177 * x ^ 2
  | .yukawa => 1 - 4.1348 * x + 3.7072 * x ^ 2

def intrinsicRangePolynomial (shape : Shape) (x : Real) : Real :=
  match shape with
  | .square => 1 + 0.8098 * x + 0.6516 * x ^ 2 + 0.5229 * x ^ 3 +
      0.185 * x ^ 4 + 0.747 * x ^ 5
  | .gaussian => 1 + 0.7811 * x + 0.5687 * x ^ 2 + 0.352 * x ^ 3 +
      0.262 * x ^ 4 + 0.020 * x ^ 5
  | .exponential => 1 + 0.7109 * x + 0.4411 * x ^ 2 + 0.4658 * x ^ 3 - 0.3877 * x ^ 4
  | .yukawa => 1 + 0.6361 * x + 0.2837 * x ^ 2 + 0.0338 * x ^ 3 -
      0.150 * x ^ 4 - 0.031 * x ^ 5

def bindingMomentumPolynomial (shape : Shape) (x : Real) : Real :=
  match shape with
  | .square => 1 + 0.8104 * x + 0.2426 * x ^ 2 + 0.0184 * x ^ 3 + 0.0041 * x ^ 4
  | .gaussian => 1 + 0.7806 * x + 0.1773 * x ^ 2
  | .exponential => 1 + 0.7517 * x - 0.0046 * x ^ 2 + 0.0657 * x ^ 3
  | .yukawa => 1 + 0.6364 * x - 0.0340 * x ^ 2 + 0.0067 * x ^ 3 + 0.0139 * x ^ 4

def printedApproximation (shape : Shape) (coordinate : Coordinate) (x : Real) : Real :=
  match coordinate with
  | .inverseLengthEffectiveRange => effectiveRangeNumerator shape x / effectiveRangeDenominator shape x
  | .inverseLengthIntrinsicRange => intrinsicRangePolynomial shape x
  | .bindingMomentumIntrinsicRange => bindingMomentumPolynomial shape x

def DefinedAt (shape : Shape) (coordinate : Coordinate) (x : Real) : Prop :=
  match coordinate with
  | .inverseLengthEffectiveRange => effectiveRangeDenominator shape x ≠ 0
  | .inverseLengthIntrinsicRange => (1 : Real) ≠ 0
  | .bindingMomentumIntrinsicRange => (1 : Real) ≠ 0

def InReportedInterval (coordinate : Coordinate) (x : Real) : Prop :=
  match coordinate with
  | .inverseLengthEffectiveRange => -(1 / 5 : Real) < x ∧ x < 2 / 5
  | .inverseLengthIntrinsicRange => -(1 / 5 : Real) < x ∧ x < 3 / 5
  | .bindingMomentumIntrinsicRange => 0 < x ∧ x < 3 / 5

/-- 0.02 percent, as a relative fraction rather than 0.02. -/
def reportedRelativeError : Real := 1 / 5000

structure Parameters where
  inverseScatteringLength : Real
  effectiveRange : Real
  intrinsicRange : Real
  bindingMomentum : Real
  depth : Real

def Parameters.coordinateValue (parameters : Parameters) (coordinate : Coordinate) : Real :=
  match coordinate with
  | .inverseLengthEffectiveRange => parameters.inverseScatteringLength * parameters.effectiveRange
  | .inverseLengthIntrinsicRange => parameters.inverseScatteringLength * parameters.intrinsicRange
  | .bindingMomentumIntrinsicRange => parameters.bindingMomentum * parameters.intrinsicRange

/-- Accuracy is an input about the same positive physical depth, not a table-label property. -/
def AccurateAt (shape : Shape) (coordinate : Coordinate) (x depth : Real) : Prop :=
  InReportedInterval coordinate x ∧ DefinedAt shape coordinate x ∧ 0 < depth ∧
    |printedApproximation shape coordinate x - depth| ≤ reportedRelativeError * depth

def Parameters.ThreeCoordinateAccuracy (parameters : Parameters) (shape : Shape) : Prop :=
  ∀ coordinate, AccurateAt shape coordinate (parameters.coordinateValue coordinate) parameters.depth

/-- A literal unrestricted reading of the interval accuracy report, kept separate
from the selected physical application. Its truth is not assumed globally. -/
def UniformPositiveDepthAccuracy (shape : Shape) (coordinate : Coordinate)
    (depthAt : Real -> Real) : Prop :=
  ∀ x, InReportedInterval coordinate x → AccurateAt shape coordinate x (depthAt x)

theorem reported_accuracy_bounds_the_physical_depth
    (shape : Shape) (coordinate : Coordinate) (x depth : Real)
    (accurate : AccurateAt shape coordinate x depth) :
    printedApproximation shape coordinate x / (1 + reportedRelativeError) ≤ depth ∧
      depth ≤ printedApproximation shape coordinate x / (1 - reportedRelativeError) := by
  have lowerDenominator : 0 < 1 + reportedRelativeError := by norm_num [reportedRelativeError]
  have upperDenominator : 0 < 1 - reportedRelativeError := by norm_num [reportedRelativeError]
  rcases abs_le.mp accurate.2.2.2 with ⟨lower, upper⟩
  constructor
  · rw [div_le_iff₀ lowerDenominator]
    nlinarith
  · rw [le_div_iff₀ upperDenominator]
    nlinarith

theorem three_coordinates_bound_one_physical_depth
    (parameters : Parameters) (shape : Shape)
    (accurate : parameters.ThreeCoordinateAccuracy shape) (coordinate : Coordinate) :
    printedApproximation shape coordinate (parameters.coordinateValue coordinate) /
        (1 + reportedRelativeError) ≤ parameters.depth ∧
      parameters.depth ≤ printedApproximation shape coordinate (parameters.coordinateValue coordinate) /
        (1 - reportedRelativeError) :=
  reported_accuracy_bounds_the_physical_depth _ _ _ _ (accurate coordinate)

theorem accurate_positive_depth_requires_positive_interpolation
    (shape : Shape) (coordinate : Coordinate) (x depth : Real)
    (accurate : AccurateAt shape coordinate x depth) :
    0 < printedApproximation shape coordinate x := by
  have lower := (abs_le.mp accurate.2.2.2).1
  have positive := accurate.2.2.1
  norm_num [reportedRelativeError] at lower
  linarith

namespace Countermodels

theorem literal_yukawa_row_has_negative_value_inside_the_reported_interval :
    InReportedInterval .inverseLengthEffectiveRange (9 / 25) ∧
      DefinedAt .yukawa .inverseLengthEffectiveRange (9 / 25) ∧
      printedApproximation .yukawa .inverseLengthEffectiveRange (9 / 25) = -2749 / 50468 := by
  norm_num [InReportedInterval, DefinedAt, printedApproximation,
    effectiveRangeNumerator, effectiveRangeDenominator]

theorem printed_interval_does_not_supply_positive_depth_accuracy :
    (InReportedInterval .inverseLengthEffectiveRange (9 / 25) ∧
      DefinedAt .yukawa .inverseLengthEffectiveRange (9 / 25)) ∧
      ¬(∃ depth, AccurateAt .yukawa .inverseLengthEffectiveRange (9 / 25) depth) := by
  have literal := literal_yukawa_row_has_negative_value_inside_the_reported_interval
  refine ⟨⟨literal.1, literal.2.1⟩, ?_⟩
  rintro ⟨depth, accurate⟩
  have positive := accurate_positive_depth_requires_positive_interpolation _ _ _ _ accurate
  rw [literal.2.2] at positive
  norm_num at positive

theorem literal_yukawa_report_has_no_uniform_positive_depth_realization
    (depthAt : Real -> Real) : ¬UniformPositiveDepthAccuracy .yukawa .inverseLengthEffectiveRange depthAt := by
  intro uniform
  exact printed_interval_does_not_supply_positive_depth_accuracy.2
    ⟨depthAt (9 / 25), uniform _ printed_interval_does_not_supply_positive_depth_accuracy.1.1⟩

theorem threshold_value_does_not_make_zero_a_reported_binding_input :
    printedApproximation .square .bindingMomentumIntrinsicRange 0 = 1 ∧
      ¬InReportedInterval .bindingMomentumIntrinsicRange 0 := by
  norm_num [printedApproximation, bindingMomentumPolynomial, InReportedInterval]

end Countermodels
end
end PhysicsLogic.Papers.BlattJackson1949.WellDepthInterpolation
