import PhysicsLogic.Units
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-!
Section 04 perturbative bosonic string interactions are represented here by
finite formula substrate rather than source-claim packages.  Full moduli-space
forms, BRST contour manipulations, ghost CFT correlators, and analytic
regularization of tachyon amplitudes remain future theorem frontiers.
-/

/-- Real dimension of the closed-string punctured Riemann-surface moduli space
in the stable range: `dim_R M_{h,n} = 6h - 6 + 2n`. -/
def closedStringModuliRealDimension (genus punctures : ℕ) : ℤ :=
  6 * (genus : ℤ) - 6 + 2 * (punctures : ℤ)

/-- Local arithmetic check: sewing two once-extra-punctured surfaces through a
complex plumbing parameter has the expected real dimension count. -/
example
    (genus₁ genus₂ external₁ external₂ : ℕ) :
    closedStringModuliRealDimension (genus₁ + genus₂) (external₁ + external₂) =
      closedStringModuliRealDimension genus₁ (external₁ + 1) +
        closedStringModuliRealDimension genus₂ (external₂ + 1) + 2 := by
  simp [closedStringModuliRealDimension]
  ring

/-- Local arithmetic check: self-plumbing two punctures of one surface increases
genus by one and adds the same complex plumbing parameter to the dimension
count. -/
example (genus external : ℕ) :
    closedStringModuliRealDimension (genus + 1) external =
      closedStringModuliRealDimension genus (external + 2) + 2 := by
  simp [closedStringModuliRealDimension]
  ring

/-- Holomorphic complex dimension, equivalently the number of holomorphic
`b`-ghost insertions in the gauge-fixed bosonic amplitude. -/
def holomorphicBInsertionCount (genus punctures : ℕ) : ℤ :=
  3 * (genus : ℤ) - 3 + (punctures : ℤ)

/-- Ghost number carried by `n` unintegrated holomorphic tachyon insertions. -/
def tachyonUnintegratedGhostNumber (punctures : ℕ) : ℤ :=
  punctures

/-- Genus-dependent holomorphic ghost-number selection rule. -/
def requiredHolomorphicGhostNumber (genus : ℕ) : ℤ :=
  3 - 3 * (genus : ℤ)

/-- The count of unintegrated `c` insertions minus holomorphic `b` insertions
reproduces the genus-dependent ghost-number anomaly selection rule. -/
theorem ghostNumberAnomaly_selection_from_moduli_count
    (genus punctures : ℕ) :
    tachyonUnintegratedGhostNumber punctures -
        holomorphicBInsertionCount genus punctures =
      requiredHolomorphicGhostNumber genus := by
  simp [tachyonUnintegratedGhostNumber, holomorphicBInsertionCount,
    requiredHolomorphicGhostNumber]

/-- Difference between Beltrami and contour representatives of a `b`-ghost
moduli insertion.  Vanishing is the local equality condition used below. -/
def beltramiContourMismatch (beltrami contour : ℂ) : ℂ :=
  beltrami - contour

/-- Vanishing Beltrami/contour mismatch recovers equality of the two local
representations. -/
theorem beltramiContour_eq_of_mismatch_zero {beltrami contour : ℂ}
    (h_zero : beltramiContourMismatch beltrami contour = 0) :
    beltrami = contour := by
  exact sub_eq_zero.mp h_zero

/-- BRST variation of a moduli integrand split into a total derivative plus a
boundary contribution. -/
def brstBoundaryVariation (totalDerivative boundary : ℂ) : ℂ :=
  totalDerivative + boundary

/-- If the boundary term cancels the total derivative contribution, the
integrated BRST variation vanishes. -/
theorem brstBoundaryVariation_zero_of_boundary_cancel
    {totalDerivative boundary : ℂ}
    (h_cancel : totalDerivative = -boundary) :
    brstBoundaryVariation totalDerivative boundary = 0 := by
  simp [brstBoundaryVariation, h_cancel]

/-- Plumbing fixture coordinate `z' = q/z`. -/
noncomputable def plumbingFixtureCoordinate
    (sewingParameter localCoordinate : ℂ) : ℂ :=
  sewingParameter / localCoordinate

/-- Local arithmetic check: the plumbing relation is equivalently `z' z = q`
away from the puncture. -/
example
    {sewingParameter localCoordinate : ℂ}
    (h_local : localCoordinate ≠ 0) :
    plumbingFixtureCoordinate sewingParameter localCoordinate *
        localCoordinate = sewingParameter := by
  unfold plumbingFixtureCoordinate
  field_simp [h_local]

/-- Cylinder length associated to a plumbing parameter, `-log |q|`. -/
noncomputable def plumbingCylinderLength (sewingParameter : ℂ) : ℝ :=
  -Real.log ‖sewingParameter‖

/-- Local analytic check: a nonzero plumbing parameter inside the unit disk gives
a positive cylinder length for the displayed formula. -/
example {sewingParameter : ℂ}
    (h_nonzero : sewingParameter ≠ 0) (h_unit : ‖sewingParameter‖ < 1) :
    0 < plumbingCylinderLength sewingParameter := by
  unfold plumbingCylinderLength
  have h_norm_pos : 0 < ‖sewingParameter‖ := norm_pos_iff.mpr h_nonzero
  have h_log_neg : Real.log ‖sewingParameter‖ < 0 :=
    Real.log_neg h_norm_pos h_unit
  linarith

/-- Real-channel denominator `P^2 + M^2 - i epsilon`. -/
noncomputable def treeChannelDenominator
    (momentumSq massSq epsilon : ℝ) : ℂ :=
  (momentumSq + massSq : ℂ) - Complex.I * (epsilon : ℂ)

/-- The `i epsilon` prescription keeps the real-channel denominator nonzero
when `epsilon` is nonzero. -/
theorem treeChannelDenominator_ne_zero
    {momentumSq massSq epsilon : ℝ} (h_epsilon : epsilon ≠ 0) :
    treeChannelDenominator momentumSq massSq epsilon ≠ 0 := by
  intro h_zero
  have h_imag := congrArg Complex.im h_zero
  simp [treeChannelDenominator] at h_imag
  exact h_epsilon h_imag

/-- One-particle channel propagator factor. -/
noncomputable def treeChannelPropagator
    (momentumSq massSq epsilon : ℝ) : ℂ :=
  1 / treeChannelDenominator momentumSq massSq epsilon

/-- Local arithmetic check: multiplying the channel propagator by its
denominator gives one whenever the `i epsilon` regulator is nonzero. -/
example
    {momentumSq massSq epsilon : ℝ} (h_epsilon : epsilon ≠ 0) :
    treeChannelPropagator momentumSq massSq epsilon *
        treeChannelDenominator momentumSq massSq epsilon = 1 := by
  unfold treeChannelPropagator
  field_simp [treeChannelDenominator_ne_zero h_epsilon]

/-- Sphere normalization fixed by perturbative factorization,
`K_{S^2}=8 pi / alpha'`. -/
noncomputable def sphereNormalization (alphaPrime : StringSlope) : ℝ :=
  8 * Real.pi / alphaPrime.value

/-- Factorization prefactor before substituting the sphere normalization. -/
noncomputable def factorizationPrefactor
    (alphaPrime : StringSlope) (sphereNorm : ℝ) : ℂ :=
  (-Complex.I) *
    ((8 * Real.pi / (alphaPrime.value * sphereNorm) : ℝ) : ℂ)

/-- Local arithmetic check: substituting `K_{S^2}=8 pi/alpha'` collapses the
factorization prefactor to the phase `-i`. -/
example
    {alphaPrime : StringSlope} (h_alpha : alphaPrime.value ≠ 0) :
    factorizationPrefactor alphaPrime (sphereNormalization alphaPrime) =
      -Complex.I := by
  unfold factorizationPrefactor sphereNormalization
  rw [show
    8 * Real.pi /
        (alphaPrime.value * (8 * Real.pi / alphaPrime.value)) =
      (1 : ℝ) by
    field_simp [h_alpha, Real.pi_ne_zero]]
  simp

/-- The tachyon four-point Mandelstam variable fixed by
`s + t + u = 16 / alpha'`. -/
noncomputable def tachyonMandelstamU
    (alphaPrime : StringSlope) (s t : ℝ) : ℝ :=
  16 / alphaPrime.value - s - t

/-- Local arithmetic check: the displayed definition of `u` enforces the bosonic
tachyon kinematic constraint. -/
example
    {alphaPrime : StringSlope} (h_alpha : alphaPrime.value ≠ 0)
    (s t : ℝ) :
    s + t + tachyonMandelstamU alphaPrime s t =
      16 / alphaPrime.value := by
  unfold tachyonMandelstamU
  field_simp [h_alpha]
  ring

/-- Reduced Virasoro-Shapiro amplitude as a kernel times the conventional
tree-level coefficient. -/
noncomputable def virasoroShapiroReducedAmplitude
    (alphaPrime : StringSlope) (stringCoupling : DimensionlessCoupling)
    (kernel : ComplexAmplitude) : ComplexAmplitude :=
  (((8 * Real.pi / alphaPrime.value) *
      stringCoupling ^ (2 : ℕ) : ℝ) : ℂ) * kernel

/-- Local arithmetic check: if the Virasoro-Shapiro kernel is nonzero, dividing
the reduced amplitude by the kernel recovers the conventional tree-level
coefficient. -/
example
    {alphaPrime : StringSlope} {stringCoupling : DimensionlessCoupling}
    {kernel : ComplexAmplitude} (h_kernel : kernel ≠ 0) :
    virasoroShapiroReducedAmplitude alphaPrime stringCoupling kernel / kernel =
      (((8 * Real.pi / alphaPrime.value) *
        stringCoupling ^ (2 : ℕ) : ℝ) : ℂ) := by
  unfold virasoroShapiroReducedAmplitude
  field_simp [h_kernel]

/-- One-loop torus fundamental-domain evidence. -/
structure InClosedStringTorusFundamentalDomain (tauRe tauIm : ℝ) : Prop where
  real_bound : |tauRe| ≤ 1 / 2
  imaginary_positive : 0 < tauIm
  modular_radius_ge_one : 1 ≤ tauRe ^ (2 : ℕ) + tauIm ^ (2 : ℕ)

/-- Bosonic ghost-measure weight `|eta(tau)|^4/(2 tau_2)`. -/
noncomputable def torusGhostMeasureWeight
    (etaAbsFourth tauIm : ℝ) : ProbabilityWeight :=
  etaAbsFourth / (2 * tauIm)

/-- Local arithmetic check: the torus ghost-measure weight is positive when
`tau_2` and the eta factor are positive. -/
example
    {etaAbsFourth tauIm : ℝ}
    (h_eta : 0 < etaAbsFourth) (h_tau : 0 < tauIm) :
    0 < torusGhostMeasureWeight etaAbsFourth tauIm := by
  unfold torusGhostMeasureWeight
  positivity

/-- One-loop torus amplitude with the conventional `1/2` modular quotient
factor. -/
noncomputable def torusOneLoopAmplitude
    (etaAbsFourth tauIm : ℝ) (matterCorrelator : ComplexAmplitude) :
    ComplexAmplitude :=
  (1 / 2 : ℂ) *
    ((torusGhostMeasureWeight etaAbsFourth tauIm : ℝ) : ℂ) *
      matterCorrelator

/-- Thermal T-dual radius `R_dual = alpha'/R`. -/
noncomputable def cOneThermalDualRadius
    (alphaPrime : StringSlope) (radius : LengthScale) : LengthScale :=
  ⟨alphaPrime.value / radius.value⟩

/-- `c=1` one-loop thermal-circle vacuum-density expression
`(1/12)(R/alpha' + 1/R)`. -/
noncomputable def cOneThermalVacuumDensity
    (alphaPrime : StringSlope) (radius : LengthScale) : ℝ :=
  (1 / 12 : ℝ) *
    (radius.value / alphaPrime.value + 1 / radius.value)

/-- Local arithmetic check: the finite `c=1` thermal vacuum-density expression
is invariant under `R -> alpha'/R`. -/
example
    {alphaPrime : StringSlope} {radius : LengthScale}
    (h_alpha : alphaPrime.value ≠ 0) (h_radius : radius.value ≠ 0) :
    cOneThermalVacuumDensity alphaPrime
        (cOneThermalDualRadius alphaPrime radius) =
      cOneThermalVacuumDensity alphaPrime radius := by
  unfold cOneThermalVacuumDensity cOneThermalDualRadius
  simp
  field_simp [h_alpha, h_radius]
  ring

end PhysicsLogic.StringTheory
