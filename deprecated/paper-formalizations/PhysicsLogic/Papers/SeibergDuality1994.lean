import Mathlib.Data.Nat.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Seiberg Duality (1994)

This module formalizes central consistency routes in the original `SU(N_c)`
part of Seiberg's paper:

* the electric and magnetic gauge ranks and gauge-invariant operator map;
* exact matching of the six displayed continuous 't Hooft anomalies;
* the superpotential charge check;
* the conformal-window meson unitarity bound;
* the one-flavor mass deformation and magnetic Higgsing test;
* involutivity of the gauge-rank transformation.

The claim that the two theories describe the same infrared fixed point remains
an explicit author proposal. The checked calculations provide evidence for
that proposal; they do not turn it into a theorem of microscopic QFT.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.SeibergDuality1994

universe u

structure SQCDParameters where
  colors : Nat
  flavors : Nat
deriving DecidableEq, Repr

namespace SQCDParameters

def magneticColors (parameters : SQCDParameters) : Nat :=
  parameters.flavors - parameters.colors

def HasMagneticDescription (parameters : SQCDParameters) : Prop :=
  parameters.colors + 2 ≤ parameters.flavors

def InInteractingConformalWindow
    (parameters : SQCDParameters) : Prop :=
  3 * parameters.colors < 2 * parameters.flavors ∧
    parameters.flavors < 3 * parameters.colors

def AfterOneFlavorMass (parameters : SQCDParameters) : SQCDParameters :=
  { colors := parameters.colors
    flavors := parameters.flavors - 1 }

theorem dual_of_dual_recovers_electric_rank
    (parameters : SQCDParameters)
    (enoughFlavors : parameters.colors ≤ parameters.flavors) :
    parameters.flavors - parameters.magneticColors =
      parameters.colors := by
  exact Nat.sub_sub_self enoughFlavors

theorem one_flavor_mass_reduces_magnetic_rank_by_one
    (parameters : SQCDParameters)
    (_enoughFlavors : parameters.colors + 1 ≤ parameters.flavors) :
    parameters.magneticColors - 1 =
      parameters.AfterOneFlavorMass.magneticColors := by
  simp [magneticColors, AfterOneFlavorMass, Nat.sub_sub, Nat.add_comm]

end SQCDParameters

@[ext] structure AbelianCharges where
  baryon : Rat
  rCharge : Rat
deriving DecidableEq, Repr

namespace AbelianCharges

def add (left right : AbelianCharges) : AbelianCharges :=
  { baryon := left.baryon + right.baryon
    rCharge := left.rCharge + right.rCharge }

def scale (multiplicity : Rat) (charges : AbelianCharges) :
    AbelianCharges :=
  { baryon := multiplicity * charges.baryon
    rCharge := multiplicity * charges.rCharge }

end AbelianCharges

def electricQuarkCharges (colors flavors : Rat) : AbelianCharges :=
  { baryon := 1
    rCharge := (flavors - colors) / flavors }

def electricAntiquarkCharges (colors flavors : Rat) : AbelianCharges :=
  { baryon := -1
    rCharge := (flavors - colors) / flavors }

def magneticQuarkCharges (colors flavors : Rat) : AbelianCharges :=
  { baryon := colors / (flavors - colors)
    rCharge := colors / flavors }

def magneticAntiquarkCharges (colors flavors : Rat) : AbelianCharges :=
  { baryon := -colors / (flavors - colors)
    rCharge := colors / flavors }

def electricMesonCharges (colors flavors : Rat) : AbelianCharges :=
  AbelianCharges.add
    (electricQuarkCharges colors flavors)
    (electricAntiquarkCharges colors flavors)

def elementaryMagneticMesonCharges
    (colors flavors : Rat) : AbelianCharges :=
  { baryon := 0
    rCharge := 2 * (flavors - colors) / flavors }

def electricBaryonCharges (colors flavors : Rat) : AbelianCharges :=
  AbelianCharges.scale colors (electricQuarkCharges colors flavors)

def magneticBaryonCharges (colors flavors : Rat) : AbelianCharges :=
  AbelianCharges.scale
    (flavors - colors) (magneticQuarkCharges colors flavors)

def magneticSuperpotentialCharges
    (colors flavors : Rat) : AbelianCharges :=
  AbelianCharges.add
    (elementaryMagneticMesonCharges colors flavors)
    (AbelianCharges.add
      (magneticQuarkCharges colors flavors)
      (magneticAntiquarkCharges colors flavors))

inductive RepresentationKind where
  | fundamental
  | antifundamental
  | singlet
deriving DecidableEq, Repr

@[ext] structure NonAbelianRepresentations where
  gauge : RepresentationKind
  leftFlavor : RepresentationKind
  rightFlavor : RepresentationKind
deriving DecidableEq, Repr

def electricQuarkRepresentations : NonAbelianRepresentations :=
  { gauge := .fundamental
    leftFlavor := .fundamental
    rightFlavor := .singlet }

def electricAntiquarkRepresentations : NonAbelianRepresentations :=
  { gauge := .antifundamental
    leftFlavor := .singlet
    rightFlavor := .antifundamental }

def electricMesonRepresentations : NonAbelianRepresentations :=
  { gauge := .singlet
    leftFlavor := .fundamental
    rightFlavor := .antifundamental }

def magneticQuarkRepresentations : NonAbelianRepresentations :=
  { gauge := .fundamental
    leftFlavor := .antifundamental
    rightFlavor := .singlet }

def magneticAntiquarkRepresentations : NonAbelianRepresentations :=
  { gauge := .antifundamental
    leftFlavor := .singlet
    rightFlavor := .fundamental }

def elementaryMagneticMesonRepresentations :
    NonAbelianRepresentations :=
  { gauge := .singlet
    leftFlavor := .fundamental
    rightFlavor := .antifundamental }

def MatterFieldsHavePaperNonAbelianRepresentations : Prop :=
  electricQuarkRepresentations =
      { gauge := .fundamental
        leftFlavor := .fundamental
        rightFlavor := .singlet } ∧
    electricAntiquarkRepresentations =
      { gauge := .antifundamental
        leftFlavor := .singlet
        rightFlavor := .antifundamental } ∧
    magneticQuarkRepresentations =
      { gauge := .fundamental
        leftFlavor := .antifundamental
        rightFlavor := .singlet } ∧
    magneticAntiquarkRepresentations =
      { gauge := .antifundamental
        leftFlavor := .singlet
        rightFlavor := .fundamental } ∧
    elementaryMagneticMesonRepresentations =
      { gauge := .singlet
        leftFlavor := .fundamental
        rightFlavor := .antifundamental }

def RepresentationKind.ContractsToSinglet
    (left right : RepresentationKind) : Prop :=
  (left = .fundamental ∧ right = .antifundamental) ∨
    (left = .antifundamental ∧ right = .fundamental) ∨
    (left = .singlet ∧ right = .singlet)

def MagneticSuperpotentialNonAbelianIndicesContract : Prop :=
  RepresentationKind.ContractsToSinglet
      magneticQuarkRepresentations.gauge
      magneticAntiquarkRepresentations.gauge ∧
    RepresentationKind.ContractsToSinglet
      elementaryMagneticMesonRepresentations.leftFlavor
      magneticQuarkRepresentations.leftFlavor ∧
    RepresentationKind.ContractsToSinglet
      elementaryMagneticMesonRepresentations.rightFlavor
      magneticAntiquarkRepresentations.rightFlavor

/--
Paper-local field multiplicities in a chiral gauge-invariant operator. This
records the operator content used in Seiberg's dictionary.
-/
@[ext] structure ChiralOperatorContent where
  electricQuark : Nat
  electricAntiquark : Nat
  magneticQuark : Nat
  magneticAntiquark : Nat
  elementaryMagneticMeson : Nat
deriving DecidableEq, Repr

def electricMesonContent : ChiralOperatorContent :=
  { electricQuark := 1
    electricAntiquark := 1
    magneticQuark := 0
    magneticAntiquark := 0
    elementaryMagneticMeson := 0 }

def elementaryMagneticMesonContent : ChiralOperatorContent :=
  { electricQuark := 0
    electricAntiquark := 0
    magneticQuark := 0
    magneticAntiquark := 0
    elementaryMagneticMeson := 1 }

def electricBaryonContent (colors : Nat) : ChiralOperatorContent :=
  { electricQuark := colors
    electricAntiquark := 0
    magneticQuark := 0
    magneticAntiquark := 0
    elementaryMagneticMeson := 0 }

def magneticBaryonContent
    (colors flavors : Nat) : ChiralOperatorContent :=
  { electricQuark := 0
    electricAntiquark := 0
    magneticQuark := flavors - colors
    magneticAntiquark := 0
    elementaryMagneticMeson := 0 }

def magneticSuperpotentialContent : ChiralOperatorContent :=
  { electricQuark := 0
    electricAntiquark := 0
    magneticQuark := 1
    magneticAntiquark := 1
    elementaryMagneticMeson := 1 }

def MesonOperatorsHavePaperContent : Prop :=
  electricMesonContent =
      { electricQuark := 1
        electricAntiquark := 1
        magneticQuark := 0
        magneticAntiquark := 0
        elementaryMagneticMeson := 0 } ∧
    elementaryMagneticMesonContent =
      { electricQuark := 0
        electricAntiquark := 0
        magneticQuark := 0
        magneticAntiquark := 0
        elementaryMagneticMeson := 1 }

def BaryonOperatorsHavePaperContent
    (colors flavors : Nat) : Prop :=
  electricBaryonContent colors =
      { electricQuark := colors
        electricAntiquark := 0
        magneticQuark := 0
        magneticAntiquark := 0
        elementaryMagneticMeson := 0 } ∧
    magneticBaryonContent colors flavors =
      { electricQuark := 0
        electricAntiquark := 0
        magneticQuark := flavors - colors
        magneticAntiquark := 0
        elementaryMagneticMeson := 0 }

def MagneticSuperpotentialHasPaperContent : Prop :=
  magneticSuperpotentialContent =
    { electricQuark := 0
      electricAntiquark := 0
      magneticQuark := 1
      magneticAntiquark := 1
      elementaryMagneticMeson := 1 }

theorem meson_operators_have_composite_and_elementary_content :
    MesonOperatorsHavePaperContent := by
  constructor <;> rfl

theorem baryon_operators_have_electric_and_magnetic_quark_powers
    (colors flavors : Nat) :
    BaryonOperatorsHavePaperContent colors flavors := by
  constructor <;> rfl

theorem magnetic_superpotential_has_meson_quark_antiquark_content :
    MagneticSuperpotentialHasPaperContent := by
  rfl

theorem matter_fields_have_paper_nonabelian_representations :
    MatterFieldsHavePaperNonAbelianRepresentations := by
  repeat' apply And.intro
  all_goals rfl

theorem meson_nonabelian_representations_match :
    electricMesonRepresentations =
      elementaryMagneticMesonRepresentations := by
  rfl

theorem magnetic_superpotential_contracts_all_nonabelian_indices :
    MagneticSuperpotentialNonAbelianIndicesContract := by
  simp [MagneticSuperpotentialNonAbelianIndicesContract,
    RepresentationKind.ContractsToSinglet,
    magneticQuarkRepresentations, magneticAntiquarkRepresentations,
    elementaryMagneticMesonRepresentations]

theorem meson_operator_charges_match
    (colors flavors : Rat) :
    electricMesonCharges colors flavors =
      elementaryMagneticMesonCharges colors flavors := by
  ext
  · simp [electricMesonCharges, elementaryMagneticMesonCharges,
      electricQuarkCharges, electricAntiquarkCharges,
      AbelianCharges.add]
  · simp [electricMesonCharges, elementaryMagneticMesonCharges,
      electricQuarkCharges, electricAntiquarkCharges,
      AbelianCharges.add]
    ring

theorem baryon_operator_charges_match
    (colors flavors : Rat)
    (flavorsNonzero : flavors ≠ 0)
    (magneticRankNonzero : flavors - colors ≠ 0) :
    electricBaryonCharges colors flavors =
      magneticBaryonCharges colors flavors := by
  ext <;>
    simp [electricBaryonCharges, magneticBaryonCharges,
      electricQuarkCharges, magneticQuarkCharges,
      AbelianCharges.scale]
  all_goals field_simp

theorem magnetic_superpotential_has_baryon_zero_and_r_charge_two
    (colors flavors : Rat)
    (flavorsNonzero : flavors ≠ 0)
    (_magneticRankNonzero : flavors - colors ≠ 0) :
    (magneticSuperpotentialCharges colors flavors).baryon = 0 ∧
      (magneticSuperpotentialCharges colors flavors).rCharge = 2 := by
  constructor
  · simp [magneticSuperpotentialCharges,
      elementaryMagneticMesonCharges, magneticQuarkCharges,
      magneticAntiquarkCharges,
      AbelianCharges.add]
    ring
  · simp [magneticSuperpotentialCharges,
      elementaryMagneticMesonCharges, magneticQuarkCharges,
      magneticAntiquarkCharges,
      AbelianCharges.add]
    field_simp
    ring

/--
The coefficients listed in equation (3.5), with the common quadratic and
cubic flavor indices suppressed.
-/
@[ext] structure ContinuousAnomalies where
  flavorCubed : Rat
  flavorSquaredR : Rat
  flavorSquaredB : Rat
  gravitationalR : Rat
  rCubed : Rat
  baryonSquaredR : Rat
deriving DecidableEq, Repr

/-- Direct electric-field contribution to the six anomalies. -/
def electricAnomalies (colors flavors : Rat) : ContinuousAnomalies :=
  { flavorCubed := colors
    flavorSquaredR := colors * (-colors / flavors)
    flavorSquaredB := colors
    gravitationalR :=
      colors ^ 2 - 1 +
        2 * colors * flavors * (-colors / flavors)
    rCubed :=
      colors ^ 2 - 1 +
        2 * colors * flavors * (-colors / flavors) ^ 3
    baryonSquaredR :=
      2 * colors * flavors * (-colors / flavors) }

/--
Direct magnetic-field contribution: magnetic gauginos and quarks plus the
elementary meson fermions.
-/
def magneticAnomalies (colors flavors : Rat) : ContinuousAnomalies :=
  let magneticRank := flavors - colors
  let magneticQuarkFermionR := -magneticRank / flavors
  let mesonFermionR := (flavors - 2 * colors) / flavors
  { flavorCubed := -magneticRank + flavors
    flavorSquaredR :=
      magneticRank * magneticQuarkFermionR +
        flavors * mesonFermionR
    flavorSquaredB :=
      magneticRank * (colors / magneticRank)
    gravitationalR :=
      magneticRank ^ 2 - 1 +
        2 * magneticRank * flavors * magneticQuarkFermionR +
        flavors ^ 2 * mesonFermionR
    rCubed :=
      magneticRank ^ 2 - 1 +
        2 * magneticRank * flavors * magneticQuarkFermionR ^ 3 +
        flavors ^ 2 * mesonFermionR ^ 3
    baryonSquaredR :=
      2 * magneticRank * flavors *
        (colors / magneticRank) ^ 2 * magneticQuarkFermionR }

def paperAnomalies (colors flavors : Rat) : ContinuousAnomalies :=
  { flavorCubed := colors
    flavorSquaredR := -(colors ^ 2) / flavors
    flavorSquaredB := colors
    gravitationalR := -(colors ^ 2) - 1
    rCubed := colors ^ 2 - 1 - 2 * colors ^ 4 / flavors ^ 2
    baryonSquaredR := -2 * colors ^ 2 }

theorem electric_anomalies_have_paper_values
    (colors flavors : Rat)
    (flavorsNonzero : flavors ≠ 0) :
    electricAnomalies colors flavors =
      paperAnomalies colors flavors := by
  ext <;>
    simp [electricAnomalies, paperAnomalies]
  all_goals field_simp
  all_goals ring

theorem magnetic_anomalies_have_paper_values
    (colors flavors : Rat)
    (flavorsNonzero : flavors ≠ 0)
    (magneticRankNonzero : flavors - colors ≠ 0) :
    magneticAnomalies colors flavors =
      paperAnomalies colors flavors := by
  ext <;>
    simp [magneticAnomalies, paperAnomalies]
  all_goals field_simp
  all_goals ring

theorem all_six_continuous_anomalies_match
    (colors flavors : Rat)
    (flavorsNonzero : flavors ≠ 0)
    (magneticRankNonzero : flavors - colors ≠ 0) :
    electricAnomalies colors flavors =
      magneticAnomalies colors flavors := by
  ext <;>
    simp [electricAnomalies, magneticAnomalies]
  all_goals field_simp
  all_goals ring

def mesonScalingDimension (colors flavors : Rat) : Rat :=
  3 * (flavors - colors) / flavors

theorem meson_unitarity_bound_equivalent_to_lower_conformal_window
    (colors flavors : Rat)
    (positiveFlavors : 0 < flavors) :
    1 ≤ mesonScalingDimension colors flavors ↔
      3 * colors ≤ 2 * flavors := by
  unfold mesonScalingDimension
  rw [le_div_iff₀ positiveFlavors]
  constructor <;> intro inequality <;> linarith

inductive Description where
  | electric
  | magnetic
deriving DecidableEq, Repr

/--
Semantic relations for Seiberg's duality proposal. No field contains a proof
that the proposal or its supporting evidence is true.
-/
structure DualityFramework where
  parameters : SQCDParameters
  describesSameInfraredPhysics : Description → Description → Prop

namespace DualityFramework

def SeibergDualityProposal (framework : DualityFramework) : Prop :=
  framework.describesSameInfraredPhysics .electric .magnetic

end DualityFramework

/--
Paper-local scalar data for the meson sector obtained after dualizing the
magnetic theory a second time. The non-Abelian flavor contractions are
suppressed, as in the paper's displayed equation (3.6).
-/
structure DualOfDualFramework (FieldValue : Type u) where
  electricMesonComposite : FieldValue
  firstDualMeson : FieldValue
  secondDualMeson : FieldValue
  superpotentialValue : FieldValue

namespace DualOfDualFramework

variable {FieldValue : Type u} [Field FieldValue]

/-- Equation (3.6): `W = (M - Q Q-tilde) N`. -/
def HasPaperSuperpotential
    (framework : DualOfDualFramework FieldValue) : Prop :=
  framework.superpotentialValue =
    (framework.firstDualMeson - framework.electricMesonComposite) *
      framework.secondDualMeson

/--
The two meson equations of motion obtained from equation (3.6):
`M - Q Q-tilde = 0` and `N = 0`.
-/
def SatisfiesMesonFTerms
    (framework : DualOfDualFramework FieldValue) : Prop :=
  framework.firstDualMeson - framework.electricMesonComposite = 0 ∧
    framework.secondDualMeson = 0

def MesonsIntegrateOutToOriginal
    (framework : DualOfDualFramework FieldValue) : Prop :=
  framework.firstDualMeson = framework.electricMesonComposite ∧
    framework.secondDualMeson = 0

theorem second_dual_mesons_integrate_out_from_fterms
    (framework : DualOfDualFramework FieldValue)
    (fTerms : framework.SatisfiesMesonFTerms) :
    framework.MesonsIntegrateOutToOriginal := by
  exact ⟨sub_eq_zero.mp fTerms.1, fTerms.2⟩

end DualOfDualFramework

/--
Paper-local field data for the one-flavor mass deformation in section 4.
-/
structure MassDeformationFramework (FieldValue : Type u) where
  parameters : SQCDParameters
  mass : FieldValue
  magneticQuark : Nat → FieldValue
  magneticAntiquark : Nat → FieldValue
  magneticMeson : Nat → Nat → FieldValue
  deformedSuperpotentialValue : FieldValue
  lowEnergySuperpotentialValue : FieldValue
  lastMagneticQuarkRepresentation : RepresentationKind
  lastMagneticAntiquarkRepresentation : RepresentationKind
  higgsedMagneticRank : Nat
  lightFlavorCount : Nat

namespace MassDeformationFramework

variable {FieldValue : Type u} [Field FieldValue]

def lastFlavorIndex
    (framework : MassDeformationFramework FieldValue) : Nat :=
  framework.parameters.flavors - 1

def IsLightFlavor
    (framework : MassDeformationFramework FieldValue)
    (flavor : Nat) : Prop :=
  flavor < framework.lastFlavorIndex

def cubicSuperpotentialSum
    (framework : MassDeformationFramework FieldValue)
    (flavorCount : Nat) : FieldValue :=
  (Finset.range flavorCount).sum fun i =>
    (Finset.range flavorCount).sum fun j =>
      framework.magneticMeson i j *
        framework.magneticQuark i *
        framework.magneticAntiquark j

def HasNonzeroSingleFlavorMass
    (framework : MassDeformationFramework FieldValue) : Prop :=
  framework.mass ≠ 0

/-- The mass-deformed magnetic superpotential preceding equation (4.13). -/
def HasPaperMassDeformedSuperpotential
    (framework : MassDeformationFramework FieldValue) : Prop :=
  framework.deformedSuperpotentialValue =
    framework.cubicSuperpotentialSum framework.parameters.flavors +
      framework.mass *
        framework.magneticMeson
          framework.lastFlavorIndex framework.lastFlavorIndex

/-- All three component equations displayed in equation (4.13). -/
def SatisfiesMassDeformationFTerms
    (framework : MassDeformationFramework FieldValue) : Prop :=
  framework.magneticQuark framework.lastFlavorIndex *
        framework.magneticAntiquark framework.lastFlavorIndex =
      -framework.mass ∧
    (∀ flavor,
      framework.IsLightFlavor flavor →
        framework.magneticQuark flavor *
            framework.magneticAntiquark framework.lastFlavorIndex =
          0) ∧
    (∀ flavor,
      framework.IsLightFlavor flavor →
        framework.magneticQuark framework.lastFlavorIndex *
            framework.magneticAntiquark flavor =
          0)

def LastMagneticFlavorCondenses
    (framework : MassDeformationFramework FieldValue) : Prop :=
  framework.magneticQuark framework.lastFlavorIndex ≠ 0 ∧
    framework.magneticAntiquark framework.lastFlavorIndex ≠ 0

def LastMagneticFlavorIsFundamentalPair
    (framework : MassDeformationFramework FieldValue) : Prop :=
  framework.lastMagneticQuarkRepresentation =
      .fundamental ∧
    framework.lastMagneticAntiquarkRepresentation =
      .antifundamental

theorem mass_fterm_forces_last_magnetic_flavor_condensate
    (framework : MassDeformationFramework FieldValue)
    (nonzeroMass : framework.HasNonzeroSingleFlavorMass)
    (fTerms : framework.SatisfiesMassDeformationFTerms) :
    framework.LastMagneticFlavorCondenses := by
  unfold HasNonzeroSingleFlavorMass at nonzeroMass
  unfold SatisfiesMassDeformationFTerms at fTerms
  constructor
  · intro quarkZero
    rw [quarkZero, zero_mul] at fTerms
    exact nonzeroMass (neg_eq_zero.mp fTerms.1.symm)
  · intro antiquarkZero
    rw [antiquarkZero, mul_zero] at fTerms
    exact nonzeroMass (neg_eq_zero.mp fTerms.1.symm)

theorem mass_fterms_force_condensate_and_light_flavor_orthogonality
    (framework : MassDeformationFramework FieldValue)
    (nonzeroMass : framework.HasNonzeroSingleFlavorMass)
    (fTerms : framework.SatisfiesMassDeformationFTerms) :
    framework.LastMagneticFlavorCondenses ∧
      (∀ flavor,
        framework.IsLightFlavor flavor →
          framework.magneticQuark flavor *
              framework.magneticAntiquark framework.lastFlavorIndex =
            0) ∧
      (∀ flavor,
        framework.IsLightFlavor flavor →
          framework.magneticQuark framework.lastFlavorIndex *
              framework.magneticAntiquark flavor =
            0) := by
  exact
    ⟨framework.mass_fterm_forces_last_magnetic_flavor_condensate
        nonzeroMass fTerms,
      fTerms.2⟩

def FundamentalCondensateHiggsesOneColor
    (framework : MassDeformationFramework FieldValue) : Prop :=
  framework.LastMagneticFlavorIsFundamentalPair →
    framework.LastMagneticFlavorCondenses →
    framework.higgsedMagneticRank =
      framework.parameters.magneticColors - 1

/-- The three vanishing meson-component equations in equation (4.14). -/
def SatisfiesMassiveQuarkFTerms
    (framework : MassDeformationFramework FieldValue) : Prop :=
  framework.magneticMeson
      framework.lastFlavorIndex framework.lastFlavorIndex = 0 ∧
    (∀ flavor,
      framework.IsLightFlavor flavor →
        framework.magneticMeson flavor framework.lastFlavorIndex = 0) ∧
    (∀ flavor,
      framework.IsLightFlavor flavor →
        framework.magneticMeson framework.lastFlavorIndex flavor = 0)

def HasPaperLowEnergySuperpotential
    (framework : MassDeformationFramework FieldValue) : Prop :=
  framework.lowEnergySuperpotentialValue =
    framework.cubicSuperpotentialSum framework.lightFlavorCount

/--
Exact low-energy output after massive vector and chiral multiplets are
removed: the heavy meson row and column vanish, `N_f-1` flavors remain,
and equation (4.15) is the cubic superpotential restricted to light indices.
-/
def LowEnergyFieldCalculation
    (framework : MassDeformationFramework FieldValue) : Prop :=
  framework.lightFlavorCount = framework.parameters.flavors - 1 ∧
    framework.HasPaperLowEnergySuperpotential

def MassDeformationMatchesDualRankRule
    (framework : MassDeformationFramework FieldValue) : Prop :=
  framework.higgsedMagneticRank =
      framework.parameters.AfterOneFlavorMass.magneticColors ∧
    framework.lightFlavorCount =
      framework.parameters.AfterOneFlavorMass.flavors ∧
    framework.SatisfiesMassiveQuarkFTerms ∧
    framework.HasPaperLowEnergySuperpotential

theorem one_flavor_mass_deformation_matches_duality
    (framework : MassDeformationFramework FieldValue)
    (enoughFlavors :
      framework.parameters.colors + 1 ≤ framework.parameters.flavors)
    (nonzeroMass : framework.HasNonzeroSingleFlavorMass)
    (fTerms : framework.SatisfiesMassDeformationFTerms)
    (fundamentalPair : framework.LastMagneticFlavorIsFundamentalPair)
    (higgsing : framework.FundamentalCondensateHiggsesOneColor)
    (massiveQuarkFTerms : framework.SatisfiesMassiveQuarkFTerms)
    (lowEnergy : framework.LowEnergyFieldCalculation) :
    framework.MassDeformationMatchesDualRankRule := by
  have condensate :=
    framework.mass_fterm_forces_last_magnetic_flavor_condensate
      nonzeroMass fTerms
  have rankIdentity :=
    framework.parameters.one_flavor_mass_reduces_magnetic_rank_by_one
      enoughFlavors
  constructor
  · exact (higgsing fundamentalPair condensate).trans rankIdentity
  · constructor
    · simpa [SQCDParameters.AfterOneFlavorMass] using lowEnergy.1
    · exact ⟨massiveQuarkFTerms, lowEnergy.2⟩

end MassDeformationFramework

end PhysicsLogic.Papers.SeibergDuality1994
