import PhysicsLogic.QFT.RG.GellMannLow
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

/-!
# One-Loop Beta Function for Four-Dimensional Phi^4 Theory

This file supplies a small concrete RG computation.  The one-loop logarithmic
counterterm coefficient is represented symbolically as the product of the three
`s`, `t`, and `u` contraction channels with the scalar bubble logarithm
coefficient `1/(16*pi^2)`.  Differentiating the log counterterm with respect to
the logarithmic scale gives the beta function.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.Phi4OneLoopBetaFunction

/-- Three one-loop contraction channels in real scalar `phi^4`: `s`, `t`, `u`. -/
def phi4OneLoopChannelMultiplicity : ℕ := 3

/-- Four-dimensional scalar bubble logarithm coefficient in the conventional
normalization used here. -/
noncomputable def scalarBubbleLogCoefficient : ℝ :=
  1 / (16 * Real.pi ^ (2 : Nat))

/-- The symbolic one-loop coefficient multiplying `lambda^2 log(mu/mu0)`. -/
noncomputable def phi4OneLoopCoefficient : ℝ :=
  phi4OneLoopChannelMultiplicity * scalarBubbleLogCoefficient

/-- Logarithmic one-loop counterterm for the quartic coupling. -/
noncomputable def phi4OneLoopLogCounterterm
    (lambda logScale : ℝ) : ℝ :=
  phi4OneLoopCoefficient * lambda ^ (2 : Nat) * logScale

/-- One-loop beta function derived as the log-scale derivative of the
counterterm. -/
noncomputable def phi4OneLoopBeta (lambda : ℝ) : ℝ :=
  deriv (fun ell => phi4OneLoopLogCounterterm lambda ell) 0

/-- Minimal engineering-dimension labels for the canonical scalar composites
used by the phi^4 example. -/
inductive Phi4CompositeOperator where
  | identity
  | phiSquared
  | phiFourth
deriving DecidableEq, Repr

/-- Four-dimensional engineering dimensions:
`1`, `phi^2`, and `phi^4` have dimensions `0`, `2`, and `4`. -/
def engineeringDimension4 : Phi4CompositeOperator -> ℝ
  | .identity => 0
  | .phiSquared => 2
  | .phiFourth => 4

end PhysicsLogic.Examples.Phi4OneLoopBetaFunction
