import PhysicsLogic.Units
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace PhysicsLogic.QFT.RG

set_option autoImplicit false

universe u

/-- Polynomial scalar potential data for 2D Landau-Ginzburg deformations. -/
structure PolynomialPotentialData where
  maxDegree : ℕ
  coupling : ℕ → DimensionlessCoupling

/-- Truncation condition: couplings vanish above the maximal degree. -/
structure PolynomialTruncation (V : PolynomialPotentialData) : Prop where
  coupling_zero_above_maxDegree :
    ∀ n : ℕ, n > V.maxDegree → V.coupling n = 0

/-- Even-potential condition implementing the `φ ↦ -φ` symmetry. -/
structure Z2EvenPotential (V : PolynomialPotentialData) : Prop where
  odd_coupling_zero :
    ∀ n : ℕ, n % 2 = 1 → V.coupling n = 0

/-- Flow interface from even polynomial LG model to the `m`-th minimal model. -/
structure LandauGinzburgMinimalModelFlow
    (V : PolynomialPotentialData) (m : ℕ) (cIR : CentralCharge) : Prop where
  minimalModelRange : m ≥ 2
  maxDegree_eq : V.maxDegree = 2 * m - 2
  polynomialTruncation : PolynomialTruncation V
  z2EvenPotential : Z2EvenPotential V
  centralCharge_eq : cIR = 1 - 6 / (m * (m + 1 : ℝ))

/-- Basic `${\cal N}=2` LG superpotential package `W(X)=g X^k`. -/
structure N2LandauGinzburgData where
  k : ℕ
  coupling : ComplexCoupling

/-- Chiral-primary weight relation `h = n/(2k)` in the LG minimal-model flow. -/
structure N2LandauGinzburgChiralWeight
    (data : N2LandauGinzburgData) (n : ℕ) (h : ScalingDimension) : Prop where
  exponent_in_chiral_range : n ≤ data.k - 2
  weight_eq : h = n / (2 * data.k : ℝ)

/-- `${\cal N}=2` LG flow data whose laws encode the Wilsonian
non-renormalization of `W` and the minimal-model IR central charge. -/
structure N2LandauGinzburgIRFlow where
  data : N2LandauGinzburgData
  effectiveSuperpotential : ℂ → ℂ
  irCentralCharge : CentralCharge
  exponentRange : data.k ≥ 2
  superpotentialLaw :
    ∀ X : ℂ, effectiveSuperpotential X = data.coupling * X ^ data.k
  centralChargeLaw :
    irCentralCharge = (3 : ℝ) * (data.k - 2) / data.k

/-- Charge/FI-theta data for abelian `(2,2)` GLSM analyses. -/
structure GlsmChargeData where
  charges : List ℤ
  t : ℂ

/-- Sum of GLSM matter charges. -/
def totalCharge (data : GlsmChargeData) : ℤ :=
  data.charges.foldl (fun acc q => acc + q) 0

/-- Axial-anomaly theta-angle shift relation `θ -> θ + 2(Σ q_a) φ`. -/
structure AxialAnomalyThetaShift
    (data : GlsmChargeData) (theta theta' varphi : ThetaAngle) : Prop where
  theta_shift_eq :
    theta' = theta + (2 : ℝ) * (totalCharge data : ℝ) * varphi

/-- One-loop twisted-superpotential coefficient constraints for abelian GLSM. -/
structure GlsmTwistedSuperpotentialOneLoop
    (data : GlsmChargeData) (linearCoeff logCoeff : ℂ) : Prop where
  linearCoeff_eq : linearCoeff = Complex.I * data.t / 2
  logCoeff_eq : logCoeff = -((totalCharge data : ℂ) / (4 * Real.pi))

/-- IR phase labels for the GLSM FI-parameter regimes. -/
inductive GlsmIRPhase where
  | calabiYau
  | landauGinzburgOrbifold
  | singularPoint
deriving DecidableEq, Repr

/-- Effective Coulomb-branch lift data for a `(2,2)` GLSM.

The branch is represented by its would-be Coulomb coordinate and by the
gradient of the effective twisted superpotential.  Saying that the branch is
lifted then means there is no critical point of this gradient, rather than an
arbitrary theta-indexed predicate. -/
structure CoulombBranchLiftData where
  CoulombCoordinate : Type u
  coordinate_nonempty : Nonempty CoulombCoordinate
  effectiveTwistedSuperpotentialGradient : ThetaAngle → CoulombCoordinate → ℂ

namespace CoulombBranchLiftData

/-- Critical-point equation for the effective twisted superpotential. -/
structure CriticalAtTheta (data : CoulombBranchLiftData.{u})
    (theta : ThetaAngle) (sigma : data.CoulombCoordinate) : Prop where
  gradient_zero : data.effectiveTwistedSuperpotentialGradient theta sigma = 0

/-- The Coulomb branch is lifted when the effective twisted superpotential has
no Coulomb-branch critical point at the selected theta angle. -/
structure LiftedAtTheta (data : CoulombBranchLiftData.{u}) (theta : ThetaAngle) : Prop where
  no_critical_point :
    ¬ ∃ sigma : data.CoulombCoordinate, data.CriticalAtTheta theta sigma

end CoulombBranchLiftData

/-- Data controlling the Calabi-Yau/LG phase structure in abelian GLSM. -/
structure CalabiYauLgPhaseData where
  k : ℕ
  r : DimensionlessCoupling
  theta : ThetaAngle
  totalCharge : ℤ
  irPhase : GlsmIRPhase
  /-- Effective twisted-superpotential data controlling Coulomb-branch lifting. -/
  coulombBranch : CoulombBranchLiftData.{u}
  /-- Nonzero theta lifts the Coulomb branch in the phase-flow regime. -/
  coulombBranchLiftedAtNonzeroTheta :
    ∀ θ, θ ≠ 0 → coulombBranch.LiftedAtTheta θ

/-- Phase-flow data between CY and LG orbifold regimes, including anomaly
cancellation, FI-sign phases, theta lifting at `r=0`, and central-charge
agreement. -/
structure CalabiYauLandauGinzburgPhaseFlow where
  data : CalabiYauLgPhaseData
  totalCentralCharge : CentralCharge
  vanishingGaugeAnomaly : data.totalCharge = 0
  positiveFIPhase : 0 < data.r → data.irPhase = GlsmIRPhase.calabiYau
  negativeFIPhase : data.r < 0 → data.irPhase = GlsmIRPhase.landauGinzburgOrbifold
  nonzeroThetaLiftsCoulomb :
    data.r = 0 ∧ data.theta ≠ 0 → data.coulombBranch.LiftedAtTheta data.theta
  centralChargeAgreement : totalCentralCharge = (3 : ℝ) * (data.k - 2)

/-- Abelian-duality constraint: twisted superpotentials match up to linear/constant redefinition. -/
structure AbelianDualityTwistedSuperpotentialMatch
    (W_dual W_vector : ℂ → ℂ) (a b : ℂ) : Prop where
  twistedSuperpotential_match :
    ∀ sigma : ℂ, W_vector sigma = W_dual sigma + a * sigma + b

/-- Minimal data for the `${\cal N}=2` cigar/Liouville mirror pair. -/
structure CigarLiouvilleMirrorData where
  k : ℕ
  asymptoticKahlerCoeff : DimensionlessCoupling
  cigarCentralCharge : CentralCharge
  liouvilleCentralCharge : CentralCharge

/-- Mirror-duality interface for `${\cal N}=2` cigar and Liouville SCFTs. -/
structure CigarLiouvilleMirrorDuality (data : CigarLiouvilleMirrorData) : Prop where
  level_pos : data.k > 0
  asymptoticKahlerCoeff_eq :
    data.asymptoticKahlerCoeff = 1 / (8 * Real.pi * data.k)
  centralCharge_match : data.cigarCentralCharge = data.liouvilleCentralCharge

/-- Label for a unitary Virasoro minimal model `M(m,m+1)`.

    The lower bound is part of the data because the formula is not intended as
    an arbitrary numerical assignment outside the unitary minimal-model series. -/
structure UnitaryMinimalModelLabel where
  m : ℕ
  unitaryRange : 2 ≤ m

/-- Formula data for the unitary minimal-model central charge
`c_m = 1 - 6/(m(m+1))`. -/
structure MinimalModelCentralChargeFormula where
  vacuumCharge : ℝ
  deficitNumerator : ℝ

/-- The unitary Virasoro minimal-model central-charge formula. -/
def unitaryMinimalModelFormula : MinimalModelCentralChargeFormula where
  vacuumCharge := 1
  deficitNumerator := 6

/-- Evaluate the minimal-model central-charge formula at a unitary label. -/
noncomputable def MinimalModelCentralChargeFormula.evaluate
    (formula : MinimalModelCentralChargeFormula)
    (label : UnitaryMinimalModelLabel) : CentralCharge :=
  formula.vacuumCharge -
    formula.deficitNumerator / ((label.m : ℝ) * (label.m + 1 : ℝ))

/-- Unitary Virasoro minimal-model central charge
`c_m = 1 - 6/(m(m+1))`. -/
noncomputable def unitaryMinimalModelCentralCharge
    (label : UnitaryMinimalModelLabel) : CentralCharge :=
  unitaryMinimalModelFormula.evaluate label

/-- Ising model as the unitary minimal model `M(3,4)`. -/
def isingMinimalModelLabel : UnitaryMinimalModelLabel where
  m := 3
  unitaryRange := by norm_num

/-- Tricritical Ising model as the unitary minimal model `M(4,5)`. -/
def tricriticalIsingMinimalModelLabel : UnitaryMinimalModelLabel where
  m := 4
  unitaryRange := by norm_num

/-- Linear c-function data connecting two unitary minimal-model endpoints.

    This is only a typed finite-dimensional model of the endpoint c-values and
    an interpolation parameter; Zamolodchikov monotonicity remains a separate
    theorem/assumption about actual RG flows. -/
structure LinearCFunctionFlow where
  uvEndpoint : UnitaryMinimalModelLabel
  irEndpoint : UnitaryMinimalModelLabel

/-- Evaluate the endpoint-linear c-function at a parameter `t`. -/
noncomputable def LinearCFunctionFlow.evaluate
    (flow : LinearCFunctionFlow) (t : ℝ) : ℝ :=
  (1 - t) * unitaryMinimalModelCentralCharge flow.uvEndpoint +
    t * unitaryMinimalModelCentralCharge flow.irEndpoint

/-- Endpoint data for the tricritical-Ising-to-Ising minimal-model flow. -/
def tricriticalIsingToIsingCFlowData : LinearCFunctionFlow where
  uvEndpoint := tricriticalIsingMinimalModelLabel
  irEndpoint := isingMinimalModelLabel

/-- A concrete endpoint-linear c-function from tricritical Ising to Ising.

    The numerical endpoint values are supplied by the minimal-model formula
    evaluated at `M(4,5)` and `M(3,4)`, not by a closed literal interpolation. -/
noncomputable def tricriticalIsingToIsingLinearCFlow (t : ℝ) : ℝ :=
  tricriticalIsingToIsingCFlowData.evaluate t

end PhysicsLogic.QFT.RG
