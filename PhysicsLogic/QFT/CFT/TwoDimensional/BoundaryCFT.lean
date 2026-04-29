import PhysicsLogic.Units
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.QFT.CFT.TwoDimensional

open scoped BigOperators

set_option autoImplicit false

/-- Boundary spin-structure sign choice in fermionic boundary conditions. -/
inductive BoundarySpinStructure where
  | plus
  | minus
deriving DecidableEq, Repr

/-- NS-sector identification with/without diagonal GSO projection. -/
inductive IsingBoundarySector where
  | nsGsoProjected
  | nsUnprojected
deriving DecidableEq, Repr

/-- Data for conformal boundary conditions in a 2D CFT. -/
structure BoundaryConformalData where
  centralChargeLeft : CentralCharge
  centralChargeRight : CentralCharge
  boundaryStressMismatch : ScalingDimension
  /-- Boundary stress-tensor gluing: `T = T̃` on the boundary. -/
  boundaryStressGluing : boundaryStressMismatch = 0
  /-- Left and right Virasoro central charges agree at a conformal boundary. -/
  centralChargeMatching : centralChargeLeft = centralChargeRight

/-- Kinematic data for boundary two-point and three-point functions. -/
structure BoundaryCorrelatorData where
  weightA : ScalingDimension
  weightB : ScalingDimension
  weightC : ScalingDimension
  twoPointExponent : ScalingDimension
  threePointExponent12 : ScalingDimension
  threePointExponent23 : ScalingDimension
  threePointExponent13 : ScalingDimension
  twoPointCoeffAB : ComplexAmplitude
  twoPointCoeffBA : ComplexAmplitude
  threePointCoeffABC : ComplexAmplitude
  threePointCoeffBCA : ComplexAmplitude
  threePointCoeffCAB : ComplexAmplitude
  /-- Boundary two-point exponent fixed by global conformal symmetry. -/
  twoPointExponentFormula : twoPointExponent = 2 * weightA
  /-- A nonzero two-point function pairs equal weights. -/
  twoPointWeightsMatch : weightA = weightB
  /-- Boundary two-point coefficients are symmetric under exchange. -/
  twoPointCoeffSymmetry : twoPointCoeffAB = twoPointCoeffBA
  /-- Three-point exponent for the 12 separation. -/
  threePointExponent12Formula : threePointExponent12 = weightA + weightB - weightC
  /-- Three-point exponent for the 23 separation. -/
  threePointExponent23Formula : threePointExponent23 = weightB + weightC - weightA
  /-- Three-point exponent for the 13 separation. -/
  threePointExponent13Formula : threePointExponent13 = weightA + weightC - weightB
  /-- Boundary three-point coefficient cyclicity. -/
  threePointCoeffCyclicAB_BC : threePointCoeffABC = threePointCoeffBCA
  /-- Boundary three-point coefficient cyclicity. -/
  threePointCoeffCyclicBC_CA : threePointCoeffBCA = threePointCoeffCAB

/-- Finite-rank boundary-state data (`|B⟩` expansion coefficients and gluing mismatch). -/
structure BoundaryStateData (rank : ℕ) where
  modeMismatch : ℤ → ℂ
  ishbCoeff : Fin rank → ℂ
  onePointCoeff : Fin rank → ℂ
  bulkTwoPoint : Fin rank → Fin rank → ℂ
  bulkBoundaryCoeff : Fin rank → ℂ
  /-- Boundary-state gluing condition `(L_n - L̃_{-n})|B⟩ = 0`. -/
  gluingCondition : ∀ n : ℤ, modeMismatch n = 0
  /-- Bulk-boundary one-point relation `R_{i0} = D_{ij} U_B^j`. -/
  bulkBoundaryOnePointFormula : ∀ i : Fin rank,
    bulkBoundaryCoeff i =
      ∑ j : Fin rank, bulkTwoPoint i j * onePointCoeff j

/-- Cylinder modular-duality data between closed-channel and strip-channel descriptions. -/
structure BoundaryCylinderDualityData where
  modulus : ScalingDimension
  openChannelModulus : ScalingDimension
  closedChannelAmplitude : ComplexAmplitude
  openChannelTrace : ComplexAmplitude
  /-- Closed-channel modulus is positive. -/
  modulusPositive : modulus > 0
  /-- Open-channel modulus after the cylinder modular transformation. -/
  openChannelModulusFormula : openChannelModulus = 2 / modulus
  /-- Open-channel modulus is positive. -/
  openChannelModulusPositive : openChannelModulus > 0
  /-- Closed-channel boundary-state amplitude equals the open-channel trace. -/
  channelDualityFormula : closedChannelAmplitude = openChannelTrace

/-- Chan-Paton enhancement data for boundary-condition sums. -/
structure ChanPatonBoundaryData where
  n : ℕ
  m : ℕ
  hbbDim : ℕ
  hBnmDim : ℕ
  matrixDim : ℕ
  matrixProductCoeff : Fin n → Fin m → Fin m → Fin n → ℂ
  /-- Chan-Paton matrix factor has dimension `n*m`. -/
  matrixDimFormula : matrixDim = n * m
  /-- Boundary Hilbert-space multiplicity after Chan-Paton enhancement. -/
  hBnmDimFormula : hBnmDim = hbbDim * matrixDim
  /-- Matrix-unit multiplication law `E_{ij} E_{kℓ} = δ_{jk} E_{iℓ}`. -/
  matrixProductFormula : ∀ i : Fin n, ∀ j k : Fin m, ∀ l : Fin n,
    matrixProductCoeff i j k l = if j = k then 1 else 0

/-- Free-boson (`X`) Neumann/Dirichlet boundary-condition data. -/
structure FreeBosonBoundaryData where
  alphaPrime : StringSlope
  neumannDerivativeMismatch : Dimless
  dirichletDerivativeMismatch : Dimless
  boundaryXValue : LengthScale
  dirichletPosition : LengthScale
  neumannNorm : ProbabilityWeight
  dirichletNorm : ProbabilityWeight
  /-- Positive string slope for the free-boson boundary CFT. -/
  alphaPrimePositive : alphaPrime > 0
  /-- Neumann boundary derivative mismatch vanishes. -/
  neumannDerivativeCondition : neumannDerivativeMismatch = 0
  /-- Dirichlet boundary derivative mismatch vanishes. -/
  dirichletDerivativeCondition : dirichletDerivativeMismatch = 0
  /-- Dirichlet boundary value fixes the string coordinate. -/
  dirichletPositionCondition : boundaryXValue = dirichletPosition
  /-- Neumann boundary-state normalization, tracked by squared magnitude. -/
  neumannNormFormula : neumannNorm ^ (2 : ℕ) =
    1 / (2 * Real.pi * Real.sqrt (2 * alphaPrime))
  /-- Dirichlet boundary-state normalization, tracked by squared magnitude. -/
  dirichletNormFormula : dirichletNorm ^ (2 : ℕ) =
    Real.pi * Real.sqrt (2 * alphaPrime)

/-- Free-fermion boundary-state data for Ising/diagonal-GSO boundary conditions. -/
structure FreeFermionBoundaryData where
  spinStructure : BoundarySpinStructure
  neumannBoundaryMismatch : ComplexAmplitude
  dirichletBoundaryMismatch : ComplexAmplitude
  n1 : ProbabilityWeight
  n2 : ProbabilityWeight
  n3 : ProbabilityWeight
  hNNGroundDegeneracy : ℕ
  hDDGroundDegeneracy : ℕ
  sectorNN : IsingBoundarySector
  sectorDD : IsingBoundarySector
  /-- Free-fermion Neumann boundary equation from Appendix P. -/
  neumannBoundaryCondition : neumannBoundaryMismatch = 0
  /-- Free-fermion Dirichlet boundary equation from Appendix P. -/
  dirichletBoundaryCondition : dirichletBoundaryMismatch = 0
  /-- Boundary-state coefficient `N_1 = 1/sqrt(2)`. -/
  n1Formula : n1 = 1 / Real.sqrt 2
  /-- Boundary-state coefficient `N_2 = ±2^{-1/4}`, tracked by `N_2^4 = 1/2`. -/
  n2FourthPowerFormula : n2 ^ (4 : ℕ) = 1 / 2
  /-- Boundary-state coefficient `N_3 = 1`. -/
  n3Formula : n3 = 1
  /-- `NN` ground-sector degeneracy. -/
  hNNGroundDegeneracyFormula : hNNGroundDegeneracy = 1
  /-- `DD` ground-sector degeneracy. -/
  hDDGroundDegeneracyFormula : hDDGroundDegeneracy = 1
  /-- `NN` sector is projected NS. -/
  sectorNNFormula : sectorNN = IsingBoundarySector.nsGsoProjected
  /-- `DD` sector is unprojected NS. -/
  sectorDDFormula : sectorDD = IsingBoundarySector.nsUnprojected

end PhysicsLogic.QFT.CFT.TwoDimensional
