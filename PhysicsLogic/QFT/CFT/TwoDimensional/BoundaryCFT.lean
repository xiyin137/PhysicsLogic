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

/-- Conformal boundary-condition package:
`T = T̃` on the boundary and `c = c̃`. -/
def BoundaryConformalInvariance (data : BoundaryConformalData) : Prop :=
  data.boundaryStressMismatch = 0 ∧
  data.centralChargeLeft = data.centralChargeRight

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

/-- Boundary correlator-kinematics package from global conformal symmetry on the disc/UHP. -/
def BoundaryCorrelatorKinematics (data : BoundaryCorrelatorData) : Prop :=
  data.twoPointExponent = 2 * data.weightA ∧
  data.weightA = data.weightB ∧
  data.twoPointCoeffAB = data.twoPointCoeffBA ∧
  data.threePointExponent12 = data.weightA + data.weightB - data.weightC ∧
  data.threePointExponent23 = data.weightB + data.weightC - data.weightA ∧
  data.threePointExponent13 = data.weightA + data.weightC - data.weightB ∧
  data.threePointCoeffABC = data.threePointCoeffBCA ∧
  data.threePointCoeffBCA = data.threePointCoeffCAB

/-- Finite-rank boundary-state data (`|B⟩` expansion coefficients and gluing mismatch). -/
structure BoundaryStateData (rank : ℕ) where
  modeMismatch : ℤ → ℂ
  ishbCoeff : Fin rank → ℂ
  onePointCoeff : Fin rank → ℂ
  bulkTwoPoint : Fin rank → Fin rank → ℂ
  bulkBoundaryCoeff : Fin rank → ℂ

/-- Boundary-state gluing condition `(L_n - L̃_{-n})|B⟩ = 0`. -/
def BoundaryStateGluing {rank : ℕ} (data : BoundaryStateData rank) : Prop :=
  ∀ n : ℤ, data.modeMismatch n = 0

/-- Bulk-boundary one-point relation `R_{i0} = D_{ij} U_B^j` (finite-rank interface). -/
def BulkBoundaryOnePointRelation {rank : ℕ} (data : BoundaryStateData rank) : Prop :=
  ∀ i : Fin rank,
    data.bulkBoundaryCoeff i =
      ∑ j : Fin rank, data.bulkTwoPoint i j * data.onePointCoeff j

/-- Cylinder modular-duality data between closed-channel and strip-channel descriptions. -/
structure BoundaryCylinderDualityData where
  modulus : ScalingDimension
  openChannelModulus : ScalingDimension
  closedChannelAmplitude : ComplexAmplitude
  openChannelTrace : ComplexAmplitude

/-- Cylinder modular duality relation:
`⟨⟨B| e^{-π t (L_0+L̃_0-c/12)} |B'⟩ = Tr_{H_{BB'}} e^{-(2π/t)(L_0-c/24)}`. -/
def BoundaryCylinderModularDuality (data : BoundaryCylinderDualityData) : Prop :=
  data.modulus > 0 ∧
  data.openChannelModulus = 2 / data.modulus ∧
  data.openChannelModulus > 0 ∧
  data.closedChannelAmplitude = data.openChannelTrace

/-- Chan-Paton enhancement data for boundary-condition sums. -/
structure ChanPatonBoundaryData where
  n : ℕ
  m : ℕ
  hbbDim : ℕ
  hBnmDim : ℕ
  matrixDim : ℕ
  matrixProductCoeff : Fin n → Fin m → Fin m → Fin n → ℂ

/-- Chan-Paton factorization and matrix-unit multiplication interface:
`H_{B^{⊕n},B^{⊕m}} ≃ H_{BB} ⊗ Mat(n,m)` and
`E_{ij} E_{kℓ} = δ_{jk} E_{iℓ}`. -/
def ChanPatonFactorization (data : ChanPatonBoundaryData) : Prop :=
  data.matrixDim = data.n * data.m ∧
  data.hBnmDim = data.hbbDim * data.matrixDim ∧
  (∀ i : Fin data.n, ∀ j k : Fin data.m, ∀ l : Fin data.n,
    data.matrixProductCoeff i j k l =
      if j = k then 1 else 0)

/-- Free-boson (`X`) Neumann/Dirichlet boundary-condition data. -/
structure FreeBosonBoundaryData where
  alphaPrime : StringSlope
  neumannDerivativeMismatch : Dimless
  dirichletDerivativeMismatch : Dimless
  boundaryXValue : LengthScale
  dirichletPosition : LengthScale
  neumannNorm : ProbabilityWeight
  dirichletNorm : ProbabilityWeight

/-- Free-boson Neumann/Dirichlet conformal boundary-condition package. -/
def FreeBosonNDBoundaryConditions (data : FreeBosonBoundaryData) : Prop :=
  data.alphaPrime > 0 ∧
  data.neumannDerivativeMismatch = 0 ∧
  data.dirichletDerivativeMismatch = 0 ∧
  data.boundaryXValue = data.dirichletPosition

/-- Free-boson boundary-state normalization package.
The interface tracks the Appendix-P normalizations through squared magnitudes. -/
def FreeBosonBoundaryStateNormalization (data : FreeBosonBoundaryData) : Prop :=
  data.alphaPrime > 0 ∧
  data.neumannNorm ^ (2 : ℕ) =
    1 / (2 * Real.pi * Real.sqrt (2 * data.alphaPrime)) ∧
  data.dirichletNorm ^ (2 : ℕ) =
    Real.pi * Real.sqrt (2 * data.alphaPrime)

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

/-- Free-fermion Neumann/Dirichlet boundary equations from Appendix P. -/
def FreeFermionNDBoundaryConditions (data : FreeFermionBoundaryData) : Prop :=
  data.neumannBoundaryMismatch = 0 ∧
  data.dirichletBoundaryMismatch = 0

/-- Free-fermion boundary-state coefficient package from Appendix P.
`N_1 = 1/sqrt(2)`, `N_2 = ±2^{-1/4}` (tracked by `N_2^4 = 1/2`), `N_3 = 1`. -/
def FreeFermionBoundaryStateCoefficients (data : FreeFermionBoundaryData) : Prop :=
  data.n1 = 1 / Real.sqrt 2 ∧
  data.n2 ^ (4 : ℕ) = 1 / 2 ∧
  data.n3 = 1

/-- Ising-boundary-sector identification package (`NN` projected NS, `DD` unprojected NS). -/
def FreeFermionBoundarySectorIdentification (data : FreeFermionBoundaryData) : Prop :=
  data.hNNGroundDegeneracy = 1 ∧
  data.hDDGroundDegeneracy = 1 ∧
  data.sectorNN = IsingBoundarySector.nsGsoProjected ∧
  data.sectorDD = IsingBoundarySector.nsUnprojected

end PhysicsLogic.QFT.CFT.TwoDimensional
