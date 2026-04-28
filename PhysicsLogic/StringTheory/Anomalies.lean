import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-!
# Superstring Anomaly Coefficient Formulae

Appendix O gives explicit 10-dimensional anomaly-polynomial coefficient triples
for the Majorana-Weyl spin-1/2 field, the gravitino, and the self-dual four-form
sector.  This file keeps those triples and proves the type-IIB cancellation at
the coefficient level.
-/

/-- Coefficients of the three curvature monomials
`tr(R^6)`, `tr(R^4) tr(R^2)`, and `(tr(R^2))^3` in a 12-form anomaly
polynomial after factoring out the common `(2 pi)^(-5)`. -/
structure Anomaly12Coefficients where
  trR6 : ℚ
  trR4trR2 : ℚ
  trR2Cubed : ℚ
deriving DecidableEq, Repr

@[ext]
theorem Anomaly12Coefficients.ext {a b : Anomaly12Coefficients}
    (h_trR6 : a.trR6 = b.trR6)
    (h_trR4trR2 : a.trR4trR2 = b.trR4trR2)
    (h_trR2Cubed : a.trR2Cubed = b.trR2Cubed) :
    a = b := by
  cases a
  cases b
  simp_all

namespace Anomaly12Coefficients

/-- The zero coefficient triple. -/
def zero : Anomaly12Coefficients where
  trR6 := 0
  trR4trR2 := 0
  trR2Cubed := 0

/-- Addition of anomaly coefficient triples. -/
def add (a b : Anomaly12Coefficients) : Anomaly12Coefficients where
  trR6 := a.trR6 + b.trR6
  trR4trR2 := a.trR4trR2 + b.trR4trR2
  trR2Cubed := a.trR2Cubed + b.trR2Cubed

/-- Rational scalar multiplication of anomaly coefficient triples. -/
def smul (q : ℚ) (a : Anomaly12Coefficients) : Anomaly12Coefficients where
  trR6 := q * a.trR6
  trR4trR2 := q * a.trR4trR2
  trR2Cubed := q * a.trR2Cubed

/-- Evaluation of a coefficient triple on the three curvature monomial values. -/
def eval (a : Anomaly12Coefficients) (trR6 trR4trR2 trR2Cubed : ℂ) : ℂ :=
  (a.trR6 : ℂ) * trR6 +
    (a.trR4trR2 : ℂ) * trR4trR2 +
      (a.trR2Cubed : ℂ) * trR2Cubed

end Anomaly12Coefficients

/-- 10D Majorana-Weyl spin-`1/2` gravitational-anomaly coefficients. -/
def d10MajoranaWeylHalfCoefficients : Anomaly12Coefficients where
  trR6 := 1 / 725760
  trR4trR2 := 1 / 552960
  trR2Cubed := 1 / 1327104

/-- 10D gravitino gravitational-anomaly coefficients. -/
def d10GravitinoCoefficients : Anomaly12Coefficients where
  trR6 := -11 / 16128
  trR4trR2 := 5 / 12288
  trR2Cubed := -7 / 147456

/-- 10D self-dual four-form anomaly coefficients. -/
def d10SelfDualFourFormCoefficients : Anomaly12Coefficients where
  trR6 := 31 / 22680
  trR4trR2 := -7 / 8640
  trR2Cubed := 1 / 10368

/-- Type-IIB anomaly coefficient combination
`-2 I_{1/2} + 2 I_{3/2} + I_SD`. -/
def typeIIBTotalAnomalyCoefficients : Anomaly12Coefficients :=
  Anomaly12Coefficients.add
    (Anomaly12Coefficients.smul (-2) d10MajoranaWeylHalfCoefficients)
    (Anomaly12Coefficients.add
      (Anomaly12Coefficients.smul 2 d10GravitinoCoefficients)
      d10SelfDualFourFormCoefficients)

/-- Appendix-O coefficient arithmetic: the type-IIB 12-form anomaly vanishes. -/
theorem typeIIBTotalAnomalyCoefficients_eq_zero :
    typeIIBTotalAnomalyCoefficients = Anomaly12Coefficients.zero := by
  ext <;>
    norm_num [typeIIBTotalAnomalyCoefficients, Anomaly12Coefficients.add,
      Anomaly12Coefficients.smul, Anomaly12Coefficients.zero,
      d10MajoranaWeylHalfCoefficients, d10GravitinoCoefficients,
      d10SelfDualFourFormCoefficients]

/-- The type-IIB cancellation holds after evaluating on any curvature monomials. -/
theorem typeIIBAnomalyPolynomial_eval_eq_zero
    (trR6 trR4trR2 trR2Cubed : ℂ) :
    Anomaly12Coefficients.eval typeIIBTotalAnomalyCoefficients
      trR6 trR4trR2 trR2Cubed = 0 := by
  rw [typeIIBTotalAnomalyCoefficients_eq_zero]
  simp [Anomaly12Coefficients.eval, Anomaly12Coefficients.zero]

/-- Factorized type-I/heterotic 12-form anomaly polynomial after the group trace
identities are imposed and the residual `dim G - 496` term has vanished. -/
noncomputable def typeIHeteroticFactorizedPolynomial
    (x8 trR2 trAdjF2 : ℂ) : ℂ :=
  (1 / ((768 : ℂ) * ((2 * Real.pi : ℂ) ^ (5 : ℕ)))) *
    x8 * (trR2 + (1 / (30 : ℂ)) * trAdjF2)

/-- The residual Majorana-Weyl term in the type-I/heterotic total anomaly. -/
def typeIHeteroticResidualCoefficient (gaugeGroupDimension : ℚ) : ℚ :=
  gaugeGroupDimension - 496

/-- Gauge groups of dimension `496` kill the residual Majorana-Weyl term. -/
theorem typeIHeteroticResidualCoefficient_dim496 :
    typeIHeteroticResidualCoefficient 496 = 0 := by
  norm_num [typeIHeteroticResidualCoefficient]

/-- Total type-I/heterotic anomaly after trace identities, separating the
residual Majorana-Weyl coefficient from the factorized `X_8` term. -/
noncomputable def typeIHeteroticTotalAfterTraceIdentities
    (gaugeGroupDimension : ℚ) (mwPolynomial x8 trR2 trAdjF2 : ℂ) : ℂ :=
  (typeIHeteroticResidualCoefficient gaugeGroupDimension : ℂ) * mwPolynomial +
    typeIHeteroticFactorizedPolynomial x8 trR2 trAdjF2

/-- At dimension `496`, the type-I/heterotic total anomaly reduces to the
factorized Green-Schwarz form. -/
theorem typeIHeteroticTotal_dim496_factorizes
    (mwPolynomial x8 trR2 trAdjF2 : ℂ) :
    typeIHeteroticTotalAfterTraceIdentities 496 mwPolynomial x8 trR2 trAdjF2 =
      typeIHeteroticFactorizedPolynomial x8 trR2 trAdjF2 := by
  simp [typeIHeteroticTotalAfterTraceIdentities,
    typeIHeteroticResidualCoefficient_dim496]

/-- Green-Schwarz counter-variation chosen against a displayed anomaly variation. -/
def greenSchwarzCounterVariation (quantumAnomalyVariation : ℂ) : ℂ :=
  -quantumAnomalyVariation

/-- Combined quantum plus Green-Schwarz variation. -/
def greenSchwarzTotalVariation (quantumAnomalyVariation gsVariation : ℂ) : ℂ :=
  quantumAnomalyVariation + gsVariation

end PhysicsLogic.StringTheory
