import PhysicsLogic.Assumptions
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

/-- Polynomial scalar potential data for 2D Landau-Ginzburg deformations. -/
structure PolynomialPotentialData where
  maxDegree : ℕ
  coupling : ℕ → DimensionlessCoupling

/-- Truncation condition: couplings vanish above the maximal degree. -/
def PolynomialTruncation (V : PolynomialPotentialData) : Prop :=
  ∀ n : ℕ, n > V.maxDegree → V.coupling n = 0

/-- Even-potential condition implementing the `φ ↦ -φ` symmetry. -/
def Z2EvenPotential (V : PolynomialPotentialData) : Prop :=
  ∀ n : ℕ, n % 2 = 1 → V.coupling n = 0

/-- Flow interface from even polynomial LG model to the `m`-th minimal model. -/
def LandauGinzburgMinimalModelFlow
    (V : PolynomialPotentialData) (m : ℕ) (cIR : CentralCharge) : Prop :=
  m ≥ 2 ∧
  V.maxDegree = 2 * m - 2 ∧
  PolynomialTruncation V ∧
  Z2EvenPotential V ∧
  cIR = 1 - 6 / (m * (m + 1 : ℝ))

/-- Assumption-discharge definition for LG-to-minimal-model IR flow relation from Appendix K. -/
def landau_ginzburg_minimal_model_flow_via_assumption
    (V : PolynomialPotentialData) (m : ℕ) (cIR : CentralCharge)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dLandauGinzburgMinimalModelFlow
      (LandauGinzburgMinimalModelFlow V m cIR)) :
    LandauGinzburgMinimalModelFlow V m cIR := by
  exact h_phys.proof

/-- Basic `${\cal N}=2` LG superpotential package `W(X)=g X^k`. -/
structure N2LandauGinzburgData where
  k : ℕ
  coupling : ComplexCoupling

/-- Superpotential non-renormalization interface in a supersymmetric Wilsonian scheme. -/
def N2SuperpotentialNonRenormalized
    (data : N2LandauGinzburgData) (W_eff : ℂ → ℂ) : Prop :=
  ∀ X : ℂ, W_eff X = data.coupling * X ^ data.k

/-- `${\cal N}=2` minimal-model central-charge relation reached in the IR. -/
def N2MinimalModelCentralCharge
    (data : N2LandauGinzburgData) (c : CentralCharge) : Prop :=
  data.k ≥ 2 ∧ c = (3 : ℝ) * (data.k - 2) / data.k

/-- Chiral-primary weight relation `h = n/(2k)` in the LG minimal-model flow. -/
def N2LandauGinzburgChiralWeight
    (data : N2LandauGinzburgData) (n : ℕ) (h : ScalingDimension) : Prop :=
  n ≤ data.k - 2 ∧ h = n / (2 * data.k : ℝ)

/-- Combined `${\cal N}=2` LG IR package used in this abstraction layer. -/
def N2LandauGinzburgIRPackage
    (data : N2LandauGinzburgData) (W_eff : ℂ → ℂ) (c : CentralCharge) : Prop :=
  N2SuperpotentialNonRenormalized data W_eff ∧
    N2MinimalModelCentralCharge data c

/-- Assumption-discharge definition for `${\cal N}=2` LG non-renormalization and minimal-model IR package. -/
def n2_landau_ginzburg_ir_package_via_assumption
    (data : N2LandauGinzburgData) (W_eff : ℂ → ℂ) (c : CentralCharge)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dN2LandauGinzburgNonRenormalization
      (N2LandauGinzburgIRPackage data W_eff c)) :
    N2LandauGinzburgIRPackage data W_eff c := by
  exact h_phys.proof

/-- Charge/FI-theta data for abelian `(2,2)` GLSM analyses. -/
structure GlsmChargeData where
  charges : List ℤ
  t : ℂ

/-- Sum of GLSM matter charges. -/
def totalCharge (data : GlsmChargeData) : ℤ :=
  data.charges.foldl (fun acc q => acc + q) 0

/-- Axial-anomaly theta-angle shift relation `θ -> θ + 2(Σ q_a) φ`. -/
def AxialAnomalyThetaShift
    (data : GlsmChargeData) (theta theta' varphi : ThetaAngle) : Prop :=
  theta' = theta + (2 : ℝ) * (totalCharge data : ℝ) * varphi

/-- Assumption-discharge definition for axial-anomaly theta-angle shift in the Appendix-K GLSM setting. -/
def axial_anomaly_theta_shift_via_assumption
    (data : GlsmChargeData) (theta theta' varphi : ThetaAngle)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dGlsmAxialAnomalyThetaShift
      (AxialAnomalyThetaShift data theta theta' varphi)) :
    AxialAnomalyThetaShift data theta theta' varphi := by
  exact h_phys.proof

/-- One-loop twisted-superpotential coefficient constraints for abelian GLSM. -/
def GlsmTwistedSuperpotentialOneLoop
    (data : GlsmChargeData) (linearCoeff logCoeff : ℂ) : Prop :=
  linearCoeff = Complex.I * data.t / 2 ∧
    logCoeff = -((totalCharge data : ℂ) / (4 * Real.pi))

/-- Assumption-discharge definition for one-loop GLSM twisted-superpotential coefficient constraints. -/
def glsm_twisted_superpotential_one_loop_via_assumption
    (data : GlsmChargeData) (linearCoeff logCoeff : ℂ)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dGlsmTwistedSuperpotentialOneLoop
      (GlsmTwistedSuperpotentialOneLoop data linearCoeff logCoeff)) :
    GlsmTwistedSuperpotentialOneLoop data linearCoeff logCoeff := by
  exact h_phys.proof

/-- IR phase labels for the GLSM FI-parameter regimes. -/
inductive GlsmIRPhase where
  | calabiYau
  | landauGinzburgOrbifold
  | singularPoint
deriving DecidableEq, Repr

/-- Data controlling the Calabi-Yau/LG phase structure in abelian GLSM. -/
structure CalabiYauLgPhaseData where
  k : ℕ
  r : DimensionlessCoupling
  theta : ThetaAngle
  totalCharge : ℤ
  irPhase : GlsmIRPhase
  /-- Coulomb-branch vacua/critical points in the GLSM effective description. -/
  CoulombBranchVacuum : Type
  /-- Predicate saying that the Coulomb branch is lifted at a theta angle. -/
  coulombBranchLiftedAtTheta : ThetaAngle → Prop
  /-- Nonzero theta lifts the Coulomb branch in the phase-flow regime. -/
  coulombBranchLiftedAtNonzeroTheta :
    ∀ θ, θ ≠ 0 → coulombBranchLiftedAtTheta θ

/-- Phase-flow interface between CY and LG orbifold regimes (including `θ`-lifting at `r=0`). -/
def CalabiYauLandauGinzburgPhaseFlow (data : CalabiYauLgPhaseData) : Prop :=
  data.totalCharge = 0 ∧
  (0 < data.r → data.irPhase = GlsmIRPhase.calabiYau) ∧
  (data.r < 0 → data.irPhase = GlsmIRPhase.landauGinzburgOrbifold) ∧
  (data.r = 0 ∧ data.theta ≠ 0 → data.coulombBranchLiftedAtTheta data.theta)

/-- Central-charge agreement interface for the CY/LG phase pair (`c = 3(k-2)`). -/
def CalabiYauLandauGinzburgCentralCharge
    (data : CalabiYauLgPhaseData) (cTotal : CentralCharge) : Prop :=
  cTotal = (3 : ℝ) * (data.k - 2)

/-- Combined CY/LG phase-flow package. -/
def CalabiYauLandauGinzburgPhasePackage
    (data : CalabiYauLgPhaseData) (cTotal : CentralCharge) : Prop :=
  CalabiYauLandauGinzburgPhaseFlow data ∧
    CalabiYauLandauGinzburgCentralCharge data cTotal

/-- Assumption-discharge definition for Appendix-K CY/LG phase-flow package in abelian GLSM. -/
def calabi_yau_landau_ginzburg_phase_package_via_assumption
    (data : CalabiYauLgPhaseData) (cTotal : CentralCharge)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dCalabiYauLandauGinzburgPhaseFlow
      (CalabiYauLandauGinzburgPhasePackage data cTotal)) :
    CalabiYauLandauGinzburgPhasePackage data cTotal := by
  exact h_phys.proof

/-- Abelian-duality constraint: twisted superpotentials match up to linear/constant redefinition. -/
def AbelianDualityTwistedSuperpotentialMatch
    (W_dual W_vector : ℂ → ℂ) (a b : ℂ) : Prop :=
  ∀ sigma : ℂ, W_vector sigma = W_dual sigma + a * sigma + b

/-- Assumption-discharge definition for Appendix-K abelian-duality twisted-superpotential matching relation. -/
def abelian_duality_twisted_superpotential_match_via_assumption
    (W_dual W_vector : ℂ → ℂ) (a b : ℂ)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dAbelianDualityTwistedSuperpotentialMatch
      (AbelianDualityTwistedSuperpotentialMatch W_dual W_vector a b)) :
    AbelianDualityTwistedSuperpotentialMatch W_dual W_vector a b := by
  exact h_phys.proof

/-- Minimal data for the `${\cal N}=2` cigar/Liouville mirror pair. -/
structure CigarLiouvilleMirrorData where
  k : ℕ
  asymptoticKahlerCoeff : DimensionlessCoupling
  cigarCentralCharge : CentralCharge
  liouvilleCentralCharge : CentralCharge

/-- Mirror-duality interface for `${\cal N}=2` cigar and Liouville SCFTs. -/
def CigarLiouvilleMirrorDuality (data : CigarLiouvilleMirrorData) : Prop :=
  data.k > 0 ∧
  data.asymptoticKahlerCoeff = 1 / (8 * Real.pi * data.k) ∧
  data.cigarCentralCharge = data.liouvilleCentralCharge

/-- Assumption-discharge definition for Appendix-K mirror-duality relation between cigar and Liouville SCFT descriptions. -/
def cigar_liouville_mirror_duality_via_assumption
    (data : CigarLiouvilleMirrorData)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dCigarLiouvilleMirrorDuality
      (CigarLiouvilleMirrorDuality data)) :
    CigarLiouvilleMirrorDuality data := by
  exact h_phys.proof

/-! ## Concrete two-dimensional c-flow computations

These computations are deliberately small but theorem-bearing: they model the
unitary minimal-model central charges and the linear c-function for the
tricritical-Ising-to-Ising RG flow.  They are not assumption-discharge wrappers.
-/

/-- Unitary Virasoro minimal-model central charge
`c_m = 1 - 6/(m(m+1))`. -/
noncomputable def unitaryMinimalModelCentralCharge (m : ℕ) : CentralCharge :=
  1 - 6 / ((m : ℝ) * (m + 1 : ℝ))

theorem unitaryMinimalModelCentralCharge_m3 :
    unitaryMinimalModelCentralCharge 3 = 1 / 2 := by
  norm_num [unitaryMinimalModelCentralCharge]

theorem unitaryMinimalModelCentralCharge_m4 :
    unitaryMinimalModelCentralCharge 4 = 7 / 10 := by
  norm_num [unitaryMinimalModelCentralCharge]

/-- The tricritical Ising central charge exceeds the Ising central charge by
`1/5`. -/
theorem tricriticalIsing_to_Ising_c_drop :
    unitaryMinimalModelCentralCharge 4 -
      unitaryMinimalModelCentralCharge 3 = 1 / 5 := by
  norm_num [unitaryMinimalModelCentralCharge]

theorem tricriticalIsing_to_Ising_c_decreases :
    unitaryMinimalModelCentralCharge 3 ≤
      unitaryMinimalModelCentralCharge 4 := by
  norm_num [unitaryMinimalModelCentralCharge]

/-- A concrete c-function interpolating linearly from tricritical Ising
`c=7/10` at `t=0` to Ising `c=1/2` at `t=1`. -/
noncomputable def tricriticalIsingToIsingLinearCFlow (t : ℝ) : ℝ :=
  (7 : ℝ) / 10 - (1 / 5) * t

theorem tricriticalIsingToIsingLinearCFlow_uv :
    tricriticalIsingToIsingLinearCFlow 0 =
      unitaryMinimalModelCentralCharge 4 := by
  norm_num [tricriticalIsingToIsingLinearCFlow, unitaryMinimalModelCentralCharge]

theorem tricriticalIsingToIsingLinearCFlow_ir :
    tricriticalIsingToIsingLinearCFlow 1 =
      unitaryMinimalModelCentralCharge 3 := by
  norm_num [tricriticalIsingToIsingLinearCFlow, unitaryMinimalModelCentralCharge]

theorem tricriticalIsingToIsingLinearCFlow_hasDerivAt (t : ℝ) :
    HasDerivAt tricriticalIsingToIsingLinearCFlow (-(1 / 5)) t := by
  unfold tricriticalIsingToIsingLinearCFlow
  simpa using
    (hasDerivAt_const (x := t) (c := (7 : ℝ) / 10)).sub
      ((hasDerivAt_id t).const_mul ((1 : ℝ) / 5))

theorem tricriticalIsingToIsingLinearCFlow_deriv (t : ℝ) :
    deriv tricriticalIsingToIsingLinearCFlow t = -(1 / 5) :=
  (tricriticalIsingToIsingLinearCFlow_hasDerivAt t).deriv

theorem tricriticalIsingToIsingLinearCFlow_deriv_nonpositive (t : ℝ) :
    deriv tricriticalIsingToIsingLinearCFlow t ≤ 0 := by
  rw [tricriticalIsingToIsingLinearCFlow_deriv]
  norm_num

theorem tricriticalIsingToIsingLinearCFlow_ir_le_uv :
    tricriticalIsingToIsingLinearCFlow 1 ≤
      tricriticalIsingToIsingLinearCFlow 0 := by
  norm_num [tricriticalIsingToIsingLinearCFlow]

end PhysicsLogic.QFT.RG
