import PhysicsLogic.StringTheory.SuperstringQuantization
import PhysicsLogic.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-!
Section 09 superstrings in general backgrounds are represented here by finite
theorem-bearing substrate: NS/R sector picture bookkeeping, marginal NSNS
deformation weights, NSNS sigma-model and tree-action coefficients,
Calabi-Yau central-charge and supersymmetry counts, flat-`B` instanton phase
bookkeeping, Green-Schwarz BPS/light-cone counts, and the sign pattern in the
Green-Schwarz superspace torsion and `H` constraints.  Full SCFT deformation
theory, Yau's theorem, kappa-symmetry variation of the curved superspace
action, and explicit nontrivial supergravity backgrounds remain theorem
frontiers.
-/

/-- Holomorphic or antiholomorphic NSR spin-structure sector. -/
inductive NsrBoundaryCondition
  | neveuSchwarz
  | ramond
  deriving DecidableEq, Repr

/-- Canonical beta-gamma picture number used by the NS and R sectors. -/
def nsrCanonicalPicture : NsrBoundaryCondition → PictureNumber
  | .neveuSchwarz => -1
  | .ramond => (-1 / 2 : PictureNumber)

/-- Closed type-II NSR sectors pair one holomorphic and one antiholomorphic
boundary condition. -/
structure ClosedNsrSector where
  holomorphic : NsrBoundaryCondition
  antiholomorphic : NsrBoundaryCondition
  deriving DecidableEq, Repr

/-- Total canonical picture of a closed NSR sector. -/
def closedNsrCanonicalPicture (sector : ClosedNsrSector) : PictureNumber :=
  nsrCanonicalPicture sector.holomorphic + nsrCanonicalPicture sector.antiholomorphic

/-- Canonical closed NSR sectors from the decomposition
`H = ⊕_{ε,\tilde ε = ±} H_{ε,\tilde ε}`. -/
def closedNsrSectors : List ClosedNsrSector :=
  [ ⟨.neveuSchwarz, .neveuSchwarz⟩
  , ⟨.neveuSchwarz, .ramond⟩
  , ⟨.ramond, .neveuSchwarz⟩
  , ⟨.ramond, .ramond⟩
  ]

/-- A mixed NS/R closed sector has total canonical picture `-3/2`. -/
theorem closedNsrMixedCanonicalPicture :
    closedNsrCanonicalPicture ⟨.neveuSchwarz, .ramond⟩ =
      (-3 / 2 : PictureNumber) := by
  calc
    closedNsrCanonicalPicture ⟨.neveuSchwarz, .ramond⟩ =
        (-1 : PictureNumber) + (-1 / 2 : PictureNumber) := by
          norm_num [closedNsrCanonicalPicture, nsrCanonicalPicture]
    _ = (-3 / 2 : PictureNumber) := by
          norm_num

/-- The R/R closed sector has total canonical picture `-1`. -/
theorem closedNsrRamondRamondCanonicalPicture :
    closedNsrCanonicalPicture ⟨.ramond, .ramond⟩ =
      (-1 : PictureNumber) := by
  calc
    closedNsrCanonicalPicture ⟨.ramond, .ramond⟩ =
        (-1 / 2 : PictureNumber) + (-1 / 2 : PictureNumber) := by
          norm_num [closedNsrCanonicalPicture, nsrCanonicalPicture]
    _ = (-1 : PictureNumber) := by
          norm_num

/-- Left and right conformal weights of an NSNS matter superprimary. -/
structure SuperprimaryWeight where
  left : ScalingDimension
  right : ScalingDimension

/-- Acting with `G_{-1/2}` and `G~_{-1/2}` raises the two matter weights by
one half. -/
noncomputable def nsnsIntegratedDescendantWeight
    (weight : SuperprimaryWeight) : SuperprimaryWeight where
  left := weight.left + (1 / 2 : ScalingDimension)
  right := weight.right + (1 / 2 : ScalingDimension)

/-- The matter superprimary weight used for massless NSNS deformations. -/
noncomputable def nsnsMasslessSuperprimaryWeight : SuperprimaryWeight where
  left := (1 / 2 : ScalingDimension)
  right := (1 / 2 : ScalingDimension)

/-- The integrated descendant of a `(1/2,1/2)` NSNS superprimary is marginal,
with weight `(1,1)`. -/
theorem nsnsIntegratedDescendantWeight_massless :
    nsnsIntegratedDescendantWeight nsnsMasslessSuperprimaryWeight =
      { left := (1 : ScalingDimension), right := (1 : ScalingDimension) } := by
  rw [nsnsIntegratedDescendantWeight, nsnsMasslessSuperprimaryWeight]
  congr <;> norm_num

/-- Overall coefficient of the `(1,1)` superspace NSNS sigma-model action. -/
noncomputable def nsnsSuperspaceActionCoefficient (alphaPrime : ℝ) : ℝ :=
  1 / (2 * Real.pi * alphaPrime)

/-- Bosonic kinetic coefficient after the component reduction in a constant
dilaton background. -/
noncomputable def nsnsComponentBosonicKineticCoefficient
    (alphaPrime : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * (2 / alphaPrime)

/-- The component kinetic coefficient matches the superspace normalization. -/
theorem nsnsComponentBosonicKineticCoefficient_eq_superspace
    (alphaPrime : ℝ) :
    nsnsComponentBosonicKineticCoefficient alphaPrime =
      nsnsSuperspaceActionCoefficient alphaPrime := by
  rw [nsnsComponentBosonicKineticCoefficient, nsnsSuperspaceActionCoefficient]
  ring_nf

/-- String-frame two-derivative NSNS tree-action integrand without the common
`sqrt(-G)/(2 kappa^2)` volume factor. -/
noncomputable def nsnsTreeIntegrand
    (dilaton ricciScalar hNormSq dilatonGradientNormSq : ℝ) : ℝ :=
  Real.exp (-2 * dilaton) *
    (ricciScalar - hNormSq / 12 + 4 * dilatonGradientNormSq)

/-- With vanishing curvature and dilaton-gradient term, the NSNS tree-action
integrand reduces to the expected `-H^2/12` contribution. -/
theorem nsnsTreeIntegrand_pureH
    (dilaton hNormSq : ℝ) :
    nsnsTreeIntegrand dilaton 0 hNormSq 0 =
      -(Real.exp (-2 * dilaton) * hNormSq) / 12 := by
  rw [nsnsTreeIntegrand]
  ring

/-- Real dimension of a complex `n`-fold target. -/
def kahlerRealDimension (complexDimension : ℕ) : ℕ :=
  2 * complexDimension

/-- Free-field content of the large-radius Calabi-Yau NLSM: `2n` real bosons
and `2n` real Majorana fermions. -/
structure CalabiYauNlsmFreeFieldContent where
  complexCoordinates : ℕ
  realBosons : ℕ
  realMajoranaFermions : ℕ
  deriving DecidableEq, Repr

/-- Large-radius field content determined by a complex `n`-fold target. -/
def calabiYauNlsmFreeFieldContent
    (complexDimension : ℕ) : CalabiYauNlsmFreeFieldContent where
  complexCoordinates := complexDimension
  realBosons := kahlerRealDimension complexDimension
  realMajoranaFermions := kahlerRealDimension complexDimension

/-- Virasoro `c` for free real bosons and Majorana fermions. -/
noncomputable def nlsmFreeFieldC
    (content : CalabiYauNlsmFreeFieldContent) : CentralCharge :=
  (content.realBosons : ℝ) + (content.realMajoranaFermions : ℝ) / 2

/-- The Calabi-Yau NLSM central charge is `3n`. -/
theorem calabiYauNlsmCentralCharge_eq_three_mul
    (complexDimension : ℕ) :
    nlsmFreeFieldC (calabiYauNlsmFreeFieldContent complexDimension) =
      3 * (complexDimension : ℝ) := by
  rw [nlsmFreeFieldC, calabiYauNlsmFreeFieldContent, kahlerRealDimension, Nat.cast_mul]
  norm_num
  ring

/-- Holomorphic spectral-flow operator weight from the Calabi-Yau top form. -/
noncomputable def calabiYauSpectralFlowWeight
    (complexDimension : ℕ) : ScalingDimension :=
  (complexDimension : ℝ) / 2

/-- On a Calabi-Yau threefold the spectral-flow operator has weight `3/2`. -/
theorem calabiYauThreefoldSpectralFlowWeight :
    calabiYauSpectralFlowWeight 3 = (3 / 2 : ScalingDimension) := by
  calc
    calabiYauSpectralFlowWeight 3 = (3 : ℝ) / 2 := by
      rw [calabiYauSpectralFlowWeight]
      norm_num
    _ = (3 / 2 : ScalingDimension) := by
      norm_num

/-- Spacetime supercharge count from a type-II Calabi-Yau `n`-fold
compactification, for the range `1 ≤ n ≤ 4` used in the source discussion. -/
def calabiYauCompactificationSuperchargeCount (complexDimension : ℕ) : ℕ :=
  2 ^ (6 - complexDimension)

/-- A Calabi-Yau threefold compactification yields eight spacetime
supercharges by the `2^(6-n)` count. -/
theorem calabiYauThreefoldSuperchargeCount :
    calabiYauCompactificationSuperchargeCount 3 = 8 := by
  calc
    calabiYauCompactificationSuperchargeCount 3 = 2 ^ (6 - 3) := by
      rw [calabiYauCompactificationSuperchargeCount]
    _ = 8 := by
      norm_num

/-- Exponent controlling the flat-`B` worldsheet-instanton phase, omitting the
common factor of `i` in `exp(i * exponent)`. -/
noncomputable def flatBInstantonPhaseExponent
    (alphaPrime bPeriod : ℝ) : ℝ :=
  bPeriod / (2 * Real.pi * alphaPrime)

/-- Flat-`B` instanton phases add over homology classes because the period is
additive. -/
theorem flatBInstantonPhaseExponent_add
    (alphaPrime bPeriod₁ bPeriod₂ : ℝ) :
    flatBInstantonPhaseExponent alphaPrime (bPeriod₁ + bPeriod₂) =
      flatBInstantonPhaseExponent alphaPrime bPeriod₁ +
        flatBInstantonPhaseExponent alphaPrime bPeriod₂ := by
  simp [flatBInstantonPhaseExponent]
  ring_nf

/-- The perturbative flat-`B` contribution vanishes when the period is zero. -/
theorem flatBInstantonPhaseExponent_zero_period
    (alphaPrime : ℝ) :
    flatBInstantonPhaseExponent alphaPrime 0 = 0 := by
  rw [flatBInstantonPhaseExponent]
  ring

/-- Energy of a straight stretched superstring saturating the BPS bound. -/
noncomputable def stretchedSuperstringBpsEnergy
    (alphaPrime stretchLength : ℝ) : ℝ :=
  |stretchLength| / (2 * Real.pi * alphaPrime)

/-- Multiplying the saturated BPS energy by `2π alpha'` recovers the stretched
length. -/
theorem stretchedSuperstringBpsEnergy_mul_denominator
    {alphaPrime stretchLength : ℝ} (h_alpha : alphaPrime ≠ 0) :
    stretchedSuperstringBpsEnergy alphaPrime stretchLength *
        (2 * Real.pi * alphaPrime) =
      |stretchLength| := by
  rw [stretchedSuperstringBpsEnergy]
  field_simp [h_alpha, Real.pi_ne_zero]

/-- Light-cone transverse boson count in `D` spacetime dimensions. -/
def greenSchwarzTransverseBosonCount (spacetimeDimension : ℕ) : ℕ :=
  spacetimeDimension - 2

/-- Kappa symmetry removes half of the fermionic coordinates. -/
def kappaGaugePhysicalFermionCount (fermionicCoordinateCount : ℕ) : ℕ :=
  fermionicCoordinateCount / 2

/-- Ten-dimensional Green-Schwarz light-cone gauge leaves eight transverse
bosons. -/
theorem greenSchwarzTransverseBosonCount_ten :
    greenSchwarzTransverseBosonCount 10 = 8 := by
  calc
    greenSchwarzTransverseBosonCount 10 = 10 - 2 := by
      rw [greenSchwarzTransverseBosonCount]
    _ = 8 := by
      norm_num

/-- The 32 target-superspace fermionic coordinates reduce to 16 physical
fermionic modes after kappa gauge fixing. -/
theorem kappaGaugePhysicalFermionCount_thirtyTwo :
    kappaGaugePhysicalFermionCount 32 = 16 := by
  calc
    kappaGaugePhysicalFermionCount 32 = 32 / 2 := by
      rw [kappaGaugePhysicalFermionCount]
    _ = 16 := by
      norm_num

/-- Each chiral Green-Schwarz light-cone sector carries eight physical
fermions. -/
theorem greenSchwarzLightConeChiralFermionCount :
    kappaGaugePhysicalFermionCount 16 = 8 := by
  calc
    kappaGaugePhysicalFermionCount 16 = 16 / 2 := by
      rw [kappaGaugePhysicalFermionCount]
    _ = 8 := by
      norm_num

/-- The spinor-index block appearing in the dimension-zero torsion and `H`
constraints. -/
inductive GreenSchwarzSpinorBlock
  | leftLeft
  | rightRight
  | mixed
  deriving DecidableEq, Repr

/-- Coefficient of the dimension-zero vector torsion constraint, suppressing
the common factor `i Gamma^m`. -/
def gsTorsionVectorCoefficient : GreenSchwarzSpinorBlock → ℤ
  | .leftLeft => -2
  | .rightRight => -2
  | .mixed => 0

/-- Coefficient of the vector-spinor-spinor `H` constraint, suppressing the
common factor `i Gamma_m`. -/
def gsHVectorSpinorCoefficient : GreenSchwarzSpinorBlock → ℤ
  | .leftLeft => 1
  | .rightRight => -1
  | .mixed => 0

/-- The left/right dimension-zero `H` signs cancel, matching the absence of a
mixed-block vector torsion coefficient. -/
theorem gsHVectorSpinorCoefficient_left_right_cancel :
    gsHVectorSpinorCoefficient .leftLeft +
        gsHVectorSpinorCoefficient .rightRight =
      gsTorsionVectorCoefficient .mixed := by
  have h_left : gsHVectorSpinorCoefficient .leftLeft = 1 := by
    rfl
  have h_right : gsHVectorSpinorCoefficient .rightRight = -1 := by
    rfl
  have h_mixed : gsTorsionVectorCoefficient .mixed = 0 := by
    rfl
  calc
    gsHVectorSpinorCoefficient .leftLeft +
        gsHVectorSpinorCoefficient .rightRight = 1 + (-1 : ℤ) := by
          rw [h_left, h_right]
    _ = 0 := by
          norm_num
    _ = gsTorsionVectorCoefficient .mixed := by
          rw [h_mixed]

end PhysicsLogic.StringTheory
