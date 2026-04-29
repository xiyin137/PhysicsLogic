import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.QFT.PathIntegral

open scoped BigOperators

set_option autoImplicit false

/-- 2D axial-anomaly data for a massless Dirac fermion coupled to a background `U(1)` field. -/
structure TwoDAxialAnomalyData where
  axialCurrentDivergence : DensityScale
  fieldStrengthDual : DensityScale
  /-- 2D axial anomaly relation `∂_μ j_A^μ = (1 / 2π) ε^{μν} F_{μν}`. -/
  axialAnomalyLaw :
    axialCurrentDivergence = (1 / (2 * Real.pi)) * fieldStrengthDual

/-- 4D axial-anomaly data for a massless Dirac fermion in a background Abelian field. -/
structure FourDAxialAnomalyData where
  axialCurrentDivergence : DensityScale
  pontryaginDensity : DensityScale
  /-- 4D axial anomaly relation `∂_μ j_A^μ = (1 / 16π²) ε^{μνρσ} F_{μν} F_{ρσ}`. -/
  axialAnomalyLaw :
    axialCurrentDivergence =
      (1 / (16 * Real.pi ^ (2 : ℕ))) * pontryaginDensity

/-- 4D `U(1)` chiral-gauge anomaly data (`δ_ζ Γ` against `ζ F∧F`). -/
structure U1ChiralGaugeAnomalyData where
  VariationSource : Type
  sourceConfiguration : VariationSource
  effectiveActionVariationFunctional : ActionFunctional VariationSource
  integratedZetaFF : ActionFunctional VariationSource
  /-- 4D chiral `U(1)` gauge-anomaly variation relation:
  `δ_ζ Γ = -(1 / 96π²) ∫ ζ ε^{μνρσ} F_{μν} F_{ρσ}`. -/
  variationAnomalyLaw :
    effectiveActionVariationFunctional.eval sourceConfiguration =
      -((1 / (96 * Real.pi ^ (2 : ℕ))) *
        integratedZetaFF.eval sourceConfiguration)

/-- Multi-`U(1)` chiral-fermion charge data and cubic-anomaly coefficients. -/
structure MultiU1ChargeData (nFermions nU1 : ℕ) where
  charges : Fin nFermions → Fin nU1 → ScalingDimension
  dCoeff : Fin nU1 → Fin nU1 → Fin nU1 → ScalingDimension
  /-- Cubic anomaly coefficients:
  `d_{abc} = Σ_j q_j^{(a)} q_j^{(b)} q_j^{(c)}`. -/
  cubicAnomalyCoefficientLaw : ∀ a b c : Fin nU1,
    dCoeff a b c = ∑ j : Fin nFermions, charges j a * charges j b * charges j c

/-- Local-functional ambiguity data for multi-`U(1)` gauge-anomaly coefficients.
The local functional is part of a chosen bare/effective presentation; it is not
modeled as an external term added to an already-defined theory. -/
structure MultiU1LocalFunctionalShiftData (nU1 : ℕ) where
  baseDCoeff : Fin nU1 → Fin nU1 → Fin nU1 → ScalingDimension
  shiftedDCoeff : Fin nU1 → Fin nU1 → Fin nU1 → ScalingDimension
  hCoeff : Fin nU1 → Fin nU1 → Fin nU1 → ScalingDimension
  /-- Local counterterm coefficient antisymmetry `h_{ab,c} = -h_{ba,c}`. -/
  hCoeffAntisymmetric : ∀ a b c : Fin nU1, hCoeff a b c = -hCoeff b a c
  /-- Local-functional ambiguity relation
  `d'_{abc} = d_{abc} + 1/2 (h_{ab,c} + h_{ac,b})`. -/
  localFunctionalShiftLaw : ∀ a b c : Fin nU1,
    shiftedDCoeff a b c =
      baseDCoeff a b c + (1 / 2 : ℝ) * (hCoeff a b c + hCoeff a c b)

/-- General gauge-anomaly descent data in even spacetime dimension `d`. -/
structure GaugeDescentData where
  d : ℕ
  deltaGamma : ComplexAmplitude
  integralId : ComplexAmplitude
  dId : ComplexAmplitude
  deltaIdPlus1 : ComplexAmplitude
  dIdPlus1 : ComplexAmplitude
  idPlus2 : ComplexAmplitude
  evenDimension : Even d
  /-- Gauge variation relation `δ_ζ Γ = -∫ I_d`. -/
  gaugeVariationLaw : deltaGamma = -integralId
  /-- First descent relation `d I_d = δ_ζ I_{d+1}`. -/
  firstDescentLaw : dId = deltaIdPlus1
  /-- Second descent relation `d I_{d+1} = I_{d+2}`. -/
  secondDescentLaw : dIdPlus1 = idPlus2

/-- Chiral-fermion gauge-anomaly-polynomial data in even spacetime dimension `d`. -/
structure ChiralFermionGaugeAnomalyPolynomialData where
  d : ℕ
  anomalyPolynomial : ComplexAmplitude
  tracePower : ComplexAmplitude
  evenDimension : Even d
  /-- Anomaly-polynomial relation for a Weyl fermion in representation `R`:
  `I_{d+2} = 1 / (((d+2)/2)! (2π)^{d/2}) * tr_R(F^{(d+2)/2})`. -/
  anomalyPolynomialLaw :
    anomalyPolynomial =
      (1 /
        ((Nat.factorial ((d + 2) / 2) : ℂ) *
          ((2 * Real.pi : ℂ) ^ (d / 2)))) *
        tracePower

/-- Gravitational-anomaly descent data in `d = 4k+2` dimensions. -/
structure GravitationalDescentData where
  k : ℕ
  dimension : ℕ
  dI4k2 : ComplexAmplitude
  deltaI4k3 : ComplexAmplitude
  dI4k3 : ComplexAmplitude
  i4k4 : ComplexAmplitude
  dimensionLaw : dimension = 4 * k + 2
  /-- First gravitational descent relation `d I_{4k+2} = δ I_{4k+3}`. -/
  firstDescentLaw : dI4k2 = deltaI4k3
  /-- Second gravitational descent relation `d I_{4k+3} = I_{4k+4}`. -/
  secondDescentLaw : dI4k3 = i4k4

/-- Gravitational-anomaly-polynomial data for a complex Weyl fermion in `d = 4k+2`. -/
structure GravitationalAnomalyPolynomialData where
  k : ℕ
  anomalyPolynomial : ComplexAmplitude
  ahatTopFormComponent : ComplexAmplitude
  /-- Gravitational anomaly-polynomial relation:
  `I_{4k+4} = -(2π)^{-(2k+1)} [det((R/2)/sinh(R/2))]^{1/2}|_{R^{2k+2}}`. -/
  anomalyPolynomialLaw :
    anomalyPolynomial =
      -((1 / ((2 * Real.pi : ℂ) ^ (2 * k + 1))) * ahatTopFormComponent)

/-- Explicit 10D Majorana-Weyl gravitational anomaly-polynomial coefficient data. -/
structure D10MajoranaWeylAnomalyData where
  anomalyPolynomial : ComplexAmplitude
  trR6 : ComplexAmplitude
  trR4trR2 : ComplexAmplitude
  trR2cubed : ComplexAmplitude
  /-- 10D Majorana-Weyl anomaly-polynomial coefficient law from Appendix O. -/
  anomalyPolynomialLaw :
    anomalyPolynomial =
      (1 / ((2 * Real.pi : ℂ) ^ (5 : ℕ))) *
        ((1 / (725760 : ℂ)) * trR6 +
          (1 / (552960 : ℂ)) * trR4trR2 +
          (1 / (1327104 : ℂ)) * trR2cubed)

end PhysicsLogic.QFT.PathIntegral
