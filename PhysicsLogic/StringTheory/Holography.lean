import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

open scoped BigOperators
open PhysicsLogic.QFT.PathIntegral

set_option autoImplicit false

noncomputable section

/-!
# Appendix R: finite holographic correlator substrate

The old version of this file stored Appendix-R statements behind source-backed
record walls.  This rewrite keeps the parts that can be honestly represented at
the current foundation level as explicit finite formulas.
-/

/-- The scalar dimension appearing in the EAdS boundary condition,
`Delta = d/2 + sqrt((mR)^2 + d^2/4)`. -/
def scalarAdSOperatorDimension (d : ℕ) (mR : ℝ) : ScalingDimension :=
  (d : ℝ) / 2 + Real.sqrt (mR ^ (2 : ℕ) + (d : ℝ) ^ (2 : ℕ) / 4)

/-- The standard source rescaling exponent in
`lim_{z -> 0} z^(Delta-d) phi = phi_0`. -/
def scalarBoundaryRescalingPower (d : ℕ) (Delta : ScalingDimension) :
    ScalingDimension :=
  Delta - (d : ℝ)

/-- The scalar two-point normalization coefficient
`(2 Delta - d) C_Delta`. -/
def scalarTwoPointCoefficient (d : ℕ) (Delta : ScalingDimension)
    (Cdelta : ComplexAmplitude) : ComplexAmplitude :=
  (((2 * Delta - (d : ℝ)) : ℝ) : ℂ) * Cdelta

/-- The boundary counterterm coefficient `(d - Delta)/2` used to cancel the
unwanted boundary variation in the scalar on-shell action. -/
def scalarBoundaryCountertermCoefficient (d : ℕ)
    (Delta : ScalingDimension) : ScalingDimension :=
  ((d : ℝ) - Delta) / 2

/-- The dimension of the boundary current dual to a bulk `U(1)` gauge field. -/
def adsGaugeCurrentDimension (d : ℕ) : ScalingDimension :=
  (d : ℝ) - 1

/-- The dimension of the boundary stress tensor dual to a bulk graviton. -/
def adsStressTensorDimension (d : ℕ) : ScalingDimension :=
  (d : ℝ)

/-- Finite functional-level form of the regularized AdS gravity action:
Einstein-Hilbert bulk term plus Gibbons-Hawking and local counterterm pieces. -/
def regulatedAdSGravityAction {BulkConfiguration : Type*}
    (bulkEinsteinHilbert gibbonsHawking localCounterterm :
      ComplexActionFunctional BulkConfiguration) :
    ComplexActionFunctional BulkConfiguration where
  eval cfg :=
    bulkEinsteinHilbert.eval cfg + gibbonsHawking.eval cfg +
      localCounterterm.eval cfg

/-- Cubic scalar Witten-diagram correlator after factoring the conformal
distance denominator. -/
def scalarCubicWittenCorrelator (g3 aDelta distanceFactor : ComplexAmplitude) :
    ComplexAmplitude :=
  -(g3 * aDelta) / distanceFactor

/-- The three independent Mellin variables for a scalar three-point function.
They solve `delta12 + delta13 = Delta1`, and cyclic permutations. -/
structure ThreePointMellinVariables where
  delta12 : ComplexDimensionless
  delta13 : ComplexDimensionless
  delta23 : ComplexDimensionless

/-- Explicit solution of the three-point Mellin constraints. -/
def threePointMellinVariables (Delta1 Delta2 Delta3 : ComplexDimensionless) :
    ThreePointMellinVariables where
  delta12 := (Delta1 + Delta2 - Delta3) / 2
  delta13 := (Delta1 + Delta3 - Delta2) / 2
  delta23 := (Delta2 + Delta3 - Delta1) / 2

/-- Derivative-free contact Witten diagrams have Mellin amplitude `M = 1`
after the normalization factor is pulled out. -/
def contactMellinAmplitude (n : ℕ)
    (_deltaVars : Fin n → Fin n → ComplexDimensionless) : ComplexAmplitude :=
  1

/-- Tree-level scalar-exchange Mellin pole locations `Delta + 2k`. -/
def scalarExchangePoleLocation (Delta : ScalingDimension) (k : ℕ) :
    ScalingDimension :=
  Delta + 2 * (k : ℝ)

/-- Large-radius finite correction bound used by the Mellin-to-flat-space
transform interface. -/
def mellinFlatSpaceCorrectionBound (adsRadius : LengthScale) : ℝ :=
  (1 / adsRadius.value) ^ (2 : ℕ)

end

end PhysicsLogic.StringTheory
