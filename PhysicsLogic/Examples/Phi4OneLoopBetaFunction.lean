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

theorem phi4OneLoopCoefficient_eq :
    phi4OneLoopCoefficient = 3 / (16 * Real.pi ^ (2 : Nat)) := by
  unfold phi4OneLoopCoefficient phi4OneLoopChannelMultiplicity
    scalarBubbleLogCoefficient
  field_simp [Real.pi_ne_zero]
  norm_num

/-- Logarithmic one-loop counterterm for the quartic coupling. -/
noncomputable def phi4OneLoopLogCounterterm
    (lambda logScale : ℝ) : ℝ :=
  phi4OneLoopCoefficient * lambda ^ (2 : Nat) * logScale

theorem phi4OneLoopLogCounterterm_hasDerivAt
    (lambda logScale : ℝ) :
    HasDerivAt (fun ell => phi4OneLoopLogCounterterm lambda ell)
      (phi4OneLoopCoefficient * lambda ^ (2 : Nat)) logScale := by
  simpa [phi4OneLoopLogCounterterm, mul_assoc] using
    (hasDerivAt_id logScale).const_mul
      (phi4OneLoopCoefficient * lambda ^ (2 : Nat))

/-- One-loop beta function derived as the log-scale derivative of the
counterterm. -/
noncomputable def phi4OneLoopBeta (lambda : ℝ) : ℝ :=
  deriv (fun ell => phi4OneLoopLogCounterterm lambda ell) 0

theorem phi4OneLoopBeta_eq_logCoefficient (lambda : ℝ) :
    phi4OneLoopBeta lambda =
      phi4OneLoopCoefficient * lambda ^ (2 : Nat) := by
  exact (phi4OneLoopLogCounterterm_hasDerivAt lambda 0).deriv

/-- The familiar four-dimensional one-loop result
`beta(lambda) = 3 lambda^2/(16 pi^2)`. -/
theorem phi4OneLoopBeta_eq (lambda : ℝ) :
    phi4OneLoopBeta lambda =
      3 * lambda ^ (2 : Nat) / (16 * Real.pi ^ (2 : Nat)) := by
  rw [phi4OneLoopBeta_eq_logCoefficient, phi4OneLoopCoefficient_eq]
  ring_nf

/-- The Gaussian coupling is a fixed point of this one-loop beta function. -/
theorem phi4OneLoopBeta_zero :
    phi4OneLoopBeta 0 = 0 := by
  simp [phi4OneLoopBeta_eq]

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

theorem phiSquared_relevant_in_four_dimensions :
    engineeringDimension4 .phiSquared < 4 := by
  norm_num [engineeringDimension4]

theorem phiFourth_marginal_in_four_dimensions :
    engineeringDimension4 .phiFourth = 4 :=
  rfl

end PhysicsLogic.Examples.Phi4OneLoopBetaFunction
