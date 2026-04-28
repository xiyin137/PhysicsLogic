import PhysicsLogic.StringTheory.Conventions
import PhysicsLogic.StringTheory.DBraneDynamicsBosonic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Type-II D-brane dynamics computations

This file replaces the former source-claim packages for String Book Section 14.
The objects below are finite algebraic substrates for the formulas that can be
checked directly in Lean: boundary supermoduli dimension bookkeeping, disc
normalizations, BPS cylinder cancellation, RR charge quantization, BIon
normalization, stacked-brane masses, and the leading D0 scattering term.

Deep analytic or field-theoretic claims from the same section remain outside the
trusted core until their primitives are available.  In particular, kappa-symmetry
of the full super-DBI action, the wrapped-brane calibration theorem, and the
BFSS threshold-bound-state index are not represented here as theorem conclusions.
-/

namespace PhysicsLogic
namespace StringTheory

noncomputable section

section BoundarySupermoduli

/-- Even complex-dimension core for boundary super-Riemann surfaces:
`6 h - 6 + 3 b + n_NS + n_R`. -/
def typeIIBoundarySupermoduliEvenCore
    (genus boundaries nsPunctures rPunctures : ℤ) : ℤ :=
  6 * genus - 6 + 3 * boundaries + nsPunctures + rPunctures

/--
Twice the odd dimension core for boundary super-Riemann surfaces:
`2 * (4 h - 4 + 2 b + n_NS + n_R / 2)`.

The doubled form avoids half-integers while retaining the source formula.
-/
def typeIIBoundarySupermoduliOddCoreTwice
    (genus boundaries nsPunctures rPunctures : ℤ) : ℤ :=
  2 * (4 * genus - 4 + 2 * boundaries + nsPunctures) + rPunctures

/-- Total even real dimension after including the complex conjugate sector. -/
def typeIIBoundarySupermoduliEvenRealDimension
    (genus boundaries nsPunctures rPunctures : ℤ) : ℤ :=
  2 * typeIIBoundarySupermoduliEvenCore
    genus boundaries nsPunctures rPunctures

/--
Adding a boundary component shifts the source dimension formula by the expected
`3` even complex moduli and `4` doubled odd moduli.
-/
theorem typeIIBoundarySupermoduli_boundary_shift
    (genus boundaries nsPunctures rPunctures : ℤ) :
    typeIIBoundarySupermoduliEvenCore
        genus (boundaries + 1) nsPunctures rPunctures
      - typeIIBoundarySupermoduliEvenCore
        genus boundaries nsPunctures rPunctures = 3 ∧
    typeIIBoundarySupermoduliOddCoreTwice
        genus (boundaries + 1) nsPunctures rPunctures
      - typeIIBoundarySupermoduliOddCoreTwice
        genus boundaries nsPunctures rPunctures = 4 := by
  constructor
  · unfold typeIIBoundarySupermoduliEvenCore
    ring
  · unfold typeIIBoundarySupermoduliOddCoreTwice
    ring

/--
Adding one Neveu-Schwarz puncture shifts the source dimension formula by one
even complex modulus and two doubled odd moduli.
-/
theorem typeIIBoundarySupermoduli_ns_puncture_shift
    (genus boundaries nsPunctures rPunctures : ℤ) :
    typeIIBoundarySupermoduliEvenCore
        genus boundaries (nsPunctures + 1) rPunctures
      - typeIIBoundarySupermoduliEvenCore
        genus boundaries nsPunctures rPunctures = 1 ∧
    typeIIBoundarySupermoduliOddCoreTwice
        genus boundaries (nsPunctures + 1) rPunctures
      - typeIIBoundarySupermoduliOddCoreTwice
        genus boundaries nsPunctures rPunctures = 2 := by
  constructor
  · unfold typeIIBoundarySupermoduliEvenCore
    ring
  · unfold typeIIBoundarySupermoduliOddCoreTwice
    ring

/--
For at least one boundary, the source spin-structure count
`2 ^ (4 h + 2 b - 1)` is encoded by writing `boundaryMinusOne = b - 1`.
-/
def typeIIBoundarySpinStructureCount
    (genus boundaryMinusOne : ℕ) : ℕ :=
  2 ^ (4 * genus + 2 * boundaryMinusOne + 1)

/-- Adding an additional boundary multiplies the spin-structure count by four. -/
theorem typeIIBoundarySpinStructureCount_nextBoundary
    (genus boundaryMinusOne : ℕ) :
    typeIIBoundarySpinStructureCount genus (boundaryMinusOne + 1)
      = 4 * typeIIBoundarySpinStructureCount genus boundaryMinusOne := by
  unfold typeIIBoundarySpinStructureCount
  have h_exp :
      4 * genus + 2 * (boundaryMinusOne + 1) + 1
        = (4 * genus + 2 * boundaryMinusOne + 1) + 2 := by
    omega
  rw [h_exp, pow_add]
  norm_num
  ring

/-- Denominator power `2 ^ (2 h + b)` in the open-closed perturbation expansion. -/
def typeIIOpenClosedNormalizationDenominator
    (genus boundaries : ℕ) : ℕ :=
  2 ^ (2 * genus + boundaries)

/-- Adding a boundary doubles the open-closed normalization denominator. -/
theorem typeIIOpenClosedNormalization_boundary
    (genus boundaries : ℕ) :
    typeIIOpenClosedNormalizationDenominator genus (boundaries + 1)
      = 2 * typeIIOpenClosedNormalizationDenominator genus boundaries := by
  unfold typeIIOpenClosedNormalizationDenominator
  have h_exp :
      2 * genus + (boundaries + 1)
        = (2 * genus + boundaries) + 1 := by
    omega
  rw [h_exp, pow_add]
  norm_num
  ring

/-- Adding a handle multiplies the open-closed normalization denominator by four. -/
theorem typeIIOpenClosedNormalization_handle
    (genus boundaries : ℕ) :
    typeIIOpenClosedNormalizationDenominator (genus + 1) boundaries
      = 4 * typeIIOpenClosedNormalizationDenominator genus boundaries := by
  unfold typeIIOpenClosedNormalizationDenominator
  have h_exp :
      2 * (genus + 1) + boundaries
        = (2 * genus + boundaries) + 2 := by
    omega
  rw [h_exp, pow_add]
  norm_num
  ring

end BoundarySupermoduli

section DiscAmplitudes

/--
Disc gauge coupling in the Section 14 convention:
`g_YM = g_o / sqrt (8 alpha')`.
-/
def typeIIDiscYangMillsCoupling
    (alphaPrime openCoupling : ℝ) : ℝ :=
  openCoupling / Real.sqrt (8 * alphaPrime)

/-- The disc gauge-coupling formula recovers the open coupling after rescaling. -/
theorem typeIIDiscYangMillsCoupling_rescale
    {alphaPrime openCoupling : ℝ} (h_alpha : 0 < alphaPrime) :
    typeIIDiscYangMillsCoupling alphaPrime openCoupling
        * Real.sqrt (8 * alphaPrime)
      = openCoupling := by
  have h_inside : 0 < 8 * alphaPrime := by positivity
  have h_sqrt : Real.sqrt (8 * alphaPrime) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos_of_pos h_inside)
  unfold typeIIDiscYangMillsCoupling
  field_simp [h_sqrt]

/-- Coefficient of the first non-Yang-Mills four-field correction on the disc. -/
def typeIIFourGaugeAlphaPrimeSquaredCoefficient
    (alphaPrime yangMillsCoupling : ℝ) : ℝ :=
  Real.pi ^ 2 * alphaPrime ^ 2 / (48 * yangMillsCoupling ^ 2)

/--
The four-gauge-field correction has the Section 14 denominator
`48 g_YM^2`.
-/
theorem typeIIFourGaugeAlphaPrimeSquaredCoefficient_rescale
    {alphaPrime yangMillsCoupling : ℝ}
    (h_g : yangMillsCoupling ≠ 0) :
    typeIIFourGaugeAlphaPrimeSquaredCoefficient
        alphaPrime yangMillsCoupling
        * (48 * yangMillsCoupling ^ 2)
      = Real.pi ^ 2 * alphaPrime ^ 2 := by
  have h_den : 48 * yangMillsCoupling ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero h_g]
  unfold typeIIFourGaugeAlphaPrimeSquaredCoefficient
  field_simp [h_den]

/--
Open-string representation of the BPS Dp-brane tension appearing before the
closed-string coupling rewrite.
-/
def typeIIOpenStringDbraneTension
    (alphaPrime openCoupling : ℝ) : ℝ :=
  2 / (Real.pi ^ 2 * alphaPrime * openCoupling ^ 2)

/-- The open-string D-brane tension formula recovers its numerator after rescaling. -/
theorem typeIIOpenStringDbraneTension_rescale
    {alphaPrime openCoupling : ℝ}
    (h_alpha : alphaPrime ≠ 0) (h_open : openCoupling ≠ 0) :
    typeIIOpenStringDbraneTension alphaPrime openCoupling
        * (Real.pi ^ 2 * alphaPrime * openCoupling ^ 2)
      = 2 := by
  have h_pi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h_den : Real.pi ^ 2 * alphaPrime * openCoupling ^ 2 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h_pi) h_alpha)
      (pow_ne_zero 2 h_open)
  unfold typeIIOpenStringDbraneTension
  field_simp [h_den]

end DiscAmplitudes

section CylinderAndCharges

/-- Total long-distance cylinder amplitude after separating NSNS and RR exchange. -/
def typeIICylinderExchangeTotal (nsns rr : ℝ) : ℝ :=
  nsns + rr

/-- BPS branes cancel the cylinder force when the RR exchange is minus NSNS. -/
theorem typeIICylinderBpsCancellation
    {nsns rr : ℝ} (h_rr : rr = -nsns) :
    typeIICylinderExchangeTotal nsns rr = 0 := by
  unfold typeIICylinderExchangeTotal
  rw [h_rr]
  ring

/-- A brane-antibrane flips the RR sign and doubles the attractive exchange. -/
theorem typeIICylinderBraneAntibraneDoubling
    (nsns : ℝ) :
    typeIICylinderExchangeTotal nsns nsns = 2 * nsns := by
  unfold typeIICylinderExchangeTotal
  ring

/-- Product of electric and magnetic RR charge densities in Section 14 units. -/
def typeIIRrChargeProduct (kappa : ℝ) : ℝ :=
  Real.pi / kappa ^ 2

/-- Dirac pairing `2 kappa^2 mu_p mu_{6-p}` built from the charge product. -/
def typeIIDiracPairingUnits (kappa : ℝ) : ℝ :=
  2 * kappa ^ 2 * typeIIRrChargeProduct kappa

/--
The Section 14 charge product gives the minimal Dirac pairing `2 pi` whenever
the gravitational coupling is nonzero.
-/
theorem typeIIDiracPairingUnits_minimal
    {kappa : ℝ} (h_kappa : kappa ≠ 0) :
    typeIIDiracPairingUnits kappa = 2 * Real.pi := by
  have h_sq : kappa ^ 2 ≠ 0 := pow_ne_zero 2 h_kappa
  unfold typeIIDiracPairingUnits typeIIRrChargeProduct
  field_simp [h_sq]

/-- Type-IIB string coupling obtained from the D1 tension. -/
def typeIIBStringCouplingFromD1Tension
    (alphaPrime d1Tension : ℝ) : ℝ :=
  1 / (2 * Real.pi * alphaPrime * d1Tension)

/-- Rescaling the D1-tension formula recovers the unit numerator. -/
theorem typeIIBStringCouplingFromD1Tension_rescale
    {alphaPrime d1Tension : ℝ}
    (h_alpha : alphaPrime ≠ 0) (h_tension : d1Tension ≠ 0) :
    typeIIBStringCouplingFromD1Tension alphaPrime d1Tension
        * (2 * Real.pi * alphaPrime * d1Tension)
      = 1 := by
  have h_den : 2 * Real.pi * alphaPrime * d1Tension ≠ 0 := by
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) h_alpha)
      h_tension
  unfold typeIIBStringCouplingFromD1Tension
  field_simp [h_den]

/-- Type-IIA string coupling obtained from the D0 mass. -/
def typeIIAStringCouplingFromD0Mass
    (alphaPrime d0Mass : ℝ) : ℝ :=
  1 / (Real.sqrt alphaPrime * d0Mass)

/-- Rescaling the D0-mass formula recovers the unit numerator. -/
theorem typeIIAStringCouplingFromD0Mass_rescale
    {alphaPrime d0Mass : ℝ}
    (h_alpha : 0 < alphaPrime) (h_mass : d0Mass ≠ 0) :
    typeIIAStringCouplingFromD0Mass alphaPrime d0Mass
        * (Real.sqrt alphaPrime * d0Mass)
      = 1 := by
  have h_sqrt : Real.sqrt alphaPrime ≠ 0 :=
    ne_of_gt (Real.sqrt_pos_of_pos h_alpha)
  have h_den : Real.sqrt alphaPrime * d0Mass ≠ 0 := by
    exact mul_ne_zero h_sqrt h_mass
  unfold typeIIAStringCouplingFromD0Mass
  field_simp [h_den]

/-- D0 mass in Type-IIA variables, `T_0 = 1 / (g_A sqrt alpha')`. -/
def typeIIAD0MassFromStringCoupling
    (alphaPrime stringCoupling : ℝ) : ℝ :=
  1 / (stringCoupling * Real.sqrt alphaPrime)

/-- Rescaling the Type-IIA D0 mass formula recovers the unit numerator. -/
theorem typeIIAD0MassFromStringCoupling_rescale
    {alphaPrime stringCoupling : ℝ}
    (h_alpha : 0 < alphaPrime) (h_coupling : stringCoupling ≠ 0) :
    typeIIAD0MassFromStringCoupling alphaPrime stringCoupling
        * (stringCoupling * Real.sqrt alphaPrime)
      = 1 := by
  have h_sqrt : Real.sqrt alphaPrime ≠ 0 :=
    ne_of_gt (Real.sqrt_pos_of_pos h_alpha)
  have h_den : stringCoupling * Real.sqrt alphaPrime ≠ 0 :=
    mul_ne_zero h_coupling h_sqrt
  unfold typeIIAD0MassFromStringCoupling
  field_simp [h_den]

end CylinderAndCharges

section WrappedBranesAndBions

/--
Worldvolume electric field forced by the flat BIon BPS equation
`dX/dr = -2 pi alpha' F_{0r}`.
-/
def typeIIBionElectricFieldFromSlope
    (alphaPrime transverseSlope : ℝ) : ℝ :=
  -transverseSlope / (2 * Real.pi * alphaPrime)

/-- The BIon electric field solves the first-order BPS relation. -/
theorem typeIIBionElectricField_solves_bps_equation
    {alphaPrime transverseSlope : ℝ} (h_alpha : alphaPrime ≠ 0) :
    transverseSlope
        + 2 * Real.pi * alphaPrime
          * typeIIBionElectricFieldFromSlope alphaPrime transverseSlope
      = 0 := by
  have h_den : 2 * Real.pi * alphaPrime ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) h_alpha
  unfold typeIIBionElectricFieldFromSlope
  field_simp [h_den]
  ring

/-- Energy density per distance for `q` fundamental strings ending on a BIon spike. -/
def typeIIBionEnergyDensityPerDistance
    (alphaPrime q : ℝ) : ℝ :=
  q / (2 * Real.pi * alphaPrime)

/-- The BIon spike energy density is `q` times the fundamental-string tension. -/
theorem typeIIBionEnergyDensity_fundamentalStringTension
    (alphaPrime q : ℝ) :
    typeIIBionEnergyDensityPerDistance alphaPrime q
      = q * fundamentalStringTension alphaPrime := by
  unfold typeIIBionEnergyDensityPerDistance fundamentalStringTension
  ring

end WrappedBranesAndBions

section StackedBranesAndD0

/-- Number of adjoint matrix components for a stack of `N` coincident D-branes. -/
def typeIIAdjointMatrixModeCount (rank : ℕ) : ℕ :=
  rank * rank

/-- Mass of a string stretched by a transverse separation in a brane stack. -/
def typeIIStackedDbraneStretchedMass
    (alphaPrime separation : ℝ) : ℝ :=
  separation / (2 * Real.pi * alphaPrime)

/-- Rescaling the stretched-string mass recovers the geometric separation. -/
theorem typeIIStackedDbraneStretchedMass_rescale
    {alphaPrime separation : ℝ} (h_alpha : alphaPrime ≠ 0) :
    typeIIStackedDbraneStretchedMass alphaPrime separation
        * (2 * Real.pi * alphaPrime)
      = separation := by
  have h_den : 2 * Real.pi * alphaPrime ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) h_alpha
  unfold typeIIStackedDbraneStretchedMass
  field_simp [h_den]

/-- Dimension of the fermionic Clifford module in the BFSS matrix model. -/
def typeIIBfssFermionicCliffordModuleDimension
    (rank : ℕ) : ℕ :=
  2 ^ (8 * rank * rank)

/-- Leading small-velocity long-distance potential between D0-branes. -/
def typeIID0LongDistancePotentialLeading
    (alphaPrime velocity separation : ℝ) : ℝ :=
  -((2 * Real.pi * alphaPrime) ^ 3
      * (15 / 16 : ℝ)
      * velocity ^ 4
      / separation ^ 7)

/-- Rescaling by `r^7` recovers the Section 14 D0 scattering numerator. -/
theorem typeIID0LongDistancePotentialLeading_rescale
    {alphaPrime velocity separation : ℝ} (h_sep : separation ≠ 0) :
    typeIID0LongDistancePotentialLeading alphaPrime velocity separation
        * separation ^ 7
      =
    -((2 * Real.pi * alphaPrime) ^ 3
      * (15 / 16 : ℝ)
      * velocity ^ 4) := by
  have h_sep7 : separation ^ (7 : ℕ) ≠ 0 :=
    pow_ne_zero 7 h_sep
  unfold typeIID0LongDistancePotentialLeading
  field_simp [h_sep7]

/-- Center-of-mass kinetic term in the BFSS Hamiltonian split. -/
def typeIIBfssCenterOfMassKinetic
    (massScale : ℝ) (rank : ℕ) (momentum : ℝ) : ℝ :=
  massScale / (2 * (rank : ℝ)) * momentum ^ 2

/-- Rescaling the BFSS center-of-mass term recovers `M p^2`. -/
theorem typeIIBfssCenterOfMassKinetic_rescale
    {massScale momentum : ℝ} {rank : ℕ}
    (h_rank : (rank : ℝ) ≠ 0) :
    typeIIBfssCenterOfMassKinetic massScale rank momentum
        * (2 * (rank : ℝ))
      = massScale * momentum ^ 2 := by
  have h_den : 2 * (rank : ℝ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) h_rank
  unfold typeIIBfssCenterOfMassKinetic
  field_simp [h_den]

end StackedBranesAndD0

end

end StringTheory
end PhysicsLogic
