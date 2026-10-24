import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PhysicsLogic.Philosophy.Representation
import PhysicsLogic.Framework.MagneticMassDeformationConsistency

/-!
# Formal Logic of Seiberg Duality (1994)

This module parses the `SU(N_c)` argument in Seiberg's original paper
*Electric-Magnetic Duality in Supersymmetric Non-Abelian Gauge Theories*.
It keeps five routes distinct:

1. construction of the proposed magnetic dictionary;
2. matching of the six displayed continuous anomalies;
3. the conditional conformal-window unitarity argument;
4. recovery of the electric description after dualizing twice;
5. consistency of a one-flavor mass deformation.

The final duality statement remains an author conjecture.  The consistency
routes support that conjecture but do not prove it.  Imported QFT statements,
including fixed-point existence, Higgsing, and low-energy field reduction,
occur as explicit theorem hypotheses.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.SeibergDuality1994

open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Framework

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

def InProposedInteractingWindow (parameters : SQCDParameters) : Prop :=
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

/-
Author TeX lines 664-700: at `N_f=N_c+2` the magnetic `SU(2)` group is
completely broken by the one-flavor mass. The additional instanton term has
coefficient `-1/(Lambda^(2 N_c-2) m)`, while scale matching gives
`Lambda_L^(2 N_c-1)=m Lambda^(2 N_c-2)`. The readout stores these printed
relations as values; it does not purport to prove the instanton calculation.
-/
structure ExceptionalInstantonFormulaReadout where
  parameters : SQCDParameters
  magneticRankBeforeHiggsing : Nat
  magneticRankAfterHiggsing : Nat
  massValue : Rat
  ultravioletScaleValue : Rat
  generatedDeterminantCoefficientValue : Rat
  lowEnergyScalePowerValue : Rat
  matchedDeterminantCoefficientValue : Rat

namespace ExceptionalInstantonFormulaReadout

def SourceFormulaAt (readout : ExceptionalInstantonFormulaReadout) : Prop :=
  readout.parameters.flavors = readout.parameters.colors + 2 ∧
    readout.magneticRankBeforeHiggsing =
      readout.parameters.magneticColors ∧
      readout.magneticRankBeforeHiggsing = 2 ∧
        readout.magneticRankAfterHiggsing = 0 ∧
          readout.massValue ≠ 0 ∧
            readout.ultravioletScaleValue ≠ 0 ∧
              readout.generatedDeterminantCoefficientValue *
                  (readout.ultravioletScaleValue ^
                      (2 * readout.parameters.colors - 2) *
                    readout.massValue) = -1 ∧
                readout.lowEnergyScalePowerValue =
                  readout.massValue *
                    readout.ultravioletScaleValue ^
                      (2 * readout.parameters.colors - 2) ∧
                  readout.matchedDeterminantCoefficientValue *
                    readout.lowEnergyScalePowerValue = -1

theorem scale_matching_identifies_instanton_and_confining_coefficients
    (readout : ExceptionalInstantonFormulaReadout)
    (source : readout.SourceFormulaAt) :
    readout.generatedDeterminantCoefficientValue =
      readout.matchedDeterminantCoefficientValue := by
  rcases source with
    ⟨_boundary, _rank, _suTwo, _completeBreaking, massNonzero,
      scaleNonzero, generated, scaleMatching, matched⟩
  have denominatorNonzero :
      readout.ultravioletScaleValue ^
            (2 * readout.parameters.colors - 2) *
          readout.massValue ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ scaleNonzero) massNonzero
  have matchedAtUltravioletScale :
      readout.matchedDeterminantCoefficientValue *
          (readout.ultravioletScaleValue ^
              (2 * readout.parameters.colors - 2) *
            readout.massValue) = -1 := by
    rw [scaleMatching] at matched
    simpa [mul_assoc, mul_comm, mul_left_comm] using matched
  have differenceTimesScale :
      (readout.generatedDeterminantCoefficientValue -
          readout.matchedDeterminantCoefficientValue) *
        (readout.ultravioletScaleValue ^
            (2 * readout.parameters.colors - 2) *
          readout.massValue) = 0 := by
    linarith [generated, matchedAtUltravioletScale]
  rcases mul_eq_zero.mp differenceTimesScale with differenceZero | scaleZero
  · exact sub_eq_zero.mp differenceZero
  · exact (denominatorNonzero scaleZero).elim

end ExceptionalInstantonFormulaReadout

inductive Description where
  | electric
  | magnetic
deriving DecidableEq, Repr

inductive GaugeInvariantOperator where
  | meson
  | baryon
  | antibaryon
deriving DecidableEq, Repr

inductive Theory where
  | n1SupersymmetricQCD
deriving DecidableEq, Repr

inductive World where
  | selectedInfraredSector
deriving DecidableEq, Repr

inductive MassFlowRegime where
  | oneFlavorMagneticFlow
deriving DecidableEq, Repr

/--
Typed source provenance for the paper's one-flavor magnetic mass test. The
token records the paper-local F-term and fundamental one-color Higgsing route,
not merely the shared magnetic mass-deformation endpoint.
-/
inductive SeibergMagneticMassDeformationDerivation where
  | magneticMesonFtermAndFundamentalOneColorHiggsing
deriving DecidableEq, Repr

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

def magneticMesonCharges (colors flavors : Rat) : AbelianCharges :=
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
    (magneticMesonCharges colors flavors)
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

def electricMesonRepresentations : NonAbelianRepresentations :=
  { gauge := .singlet
    leftFlavor := .fundamental
    rightFlavor := .antifundamental }

def magneticMesonRepresentations : NonAbelianRepresentations :=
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

def RepresentationKind.ContractsToSinglet
    (left right : RepresentationKind) : Prop :=
  (left = .fundamental ∧ right = .antifundamental) ∨
    (left = .antifundamental ∧ right = .fundamental) ∨
      (left = .singlet ∧ right = .singlet)

def MagneticSuperpotentialIndicesContract : Prop :=
  RepresentationKind.ContractsToSinglet
      magneticQuarkRepresentations.gauge
      magneticAntiquarkRepresentations.gauge ∧
    RepresentationKind.ContractsToSinglet
      magneticMesonRepresentations.leftFlavor
      magneticQuarkRepresentations.leftFlavor ∧
    RepresentationKind.ContractsToSinglet
      magneticMesonRepresentations.rightFlavor
      magneticAntiquarkRepresentations.rightFlavor

@[ext] structure OperatorContent where
  electricQuarks : Nat
  electricAntiquarks : Nat
  magneticQuarks : Nat
  magneticAntiquarks : Nat
  elementaryMagneticMesons : Nat
deriving DecidableEq, Repr

def electricMesonContent : OperatorContent :=
  { electricQuarks := 1
    electricAntiquarks := 1
    magneticQuarks := 0
    magneticAntiquarks := 0
    elementaryMagneticMesons := 0 }

def magneticMesonContent : OperatorContent :=
  { electricQuarks := 0
    electricAntiquarks := 0
    magneticQuarks := 0
    magneticAntiquarks := 0
    elementaryMagneticMesons := 1 }

def electricBaryonContent (colors : Nat) : OperatorContent :=
  { electricQuarks := colors
    electricAntiquarks := 0
    magneticQuarks := 0
    magneticAntiquarks := 0
    elementaryMagneticMesons := 0 }

def magneticBaryonContent (parameters : SQCDParameters) : OperatorContent :=
  { electricQuarks := 0
    electricAntiquarks := 0
    magneticQuarks := parameters.magneticColors
    magneticAntiquarks := 0
    elementaryMagneticMesons := 0 }

@[ext] structure ContinuousAnomalies where
  flavorCubed : Rat
  flavorSquaredR : Rat
  flavorSquaredBaryon : Rat
  rLinear : Rat
  rCubed : Rat
  baryonSquaredR : Rat
deriving DecidableEq, Repr

def electricAnomalies (colors flavors : Rat) : ContinuousAnomalies :=
  { flavorCubed := colors
    flavorSquaredR := -(colors ^ 2) / flavors
    flavorSquaredBaryon := colors
    rLinear := -(colors ^ 2) - 1
    rCubed := colors ^ 2 - 1 - 2 * colors ^ 4 / flavors ^ 2
    baryonSquaredR := -2 * colors ^ 2 }

def magneticAnomalies (colors flavors : Rat) : ContinuousAnomalies :=
  { flavorCubed :=
      -(flavors - colors) + flavors
    flavorSquaredR :=
      -(flavors - colors) ^ 2 / flavors +
        flavors * (flavors - 2 * colors) / flavors
    flavorSquaredBaryon :=
      (flavors - colors) * (colors / (flavors - colors))
    rLinear :=
      (flavors - colors) ^ 2 - 1 -
        2 * flavors * (flavors - colors) ^ 2 / flavors +
          flavors ^ 2 * (flavors - 2 * colors) / flavors
    rCubed :=
      (flavors - colors) ^ 2 - 1 +
        2 * flavors * (flavors - colors) *
          (colors / flavors - 1) ^ 3 +
        flavors ^ 2 *
          (2 * (flavors - colors) / flavors - 1) ^ 3
    baryonSquaredR :=
      2 * flavors * (flavors - colors) *
        (colors / (flavors - colors)) ^ 2 *
          (colors / flavors - 1) }

def paperAnomalies (colors flavors : Rat) : ContinuousAnomalies :=
  { flavorCubed := colors
    flavorSquaredR := -(colors ^ 2) / flavors
    flavorSquaredBaryon := colors
    rLinear := -(colors ^ 2) - 1
    rCubed := colors ^ 2 - 1 - 2 * colors ^ 4 / flavors ^ 2
    baryonSquaredR := -2 * colors ^ 2 }

theorem meson_operator_charges_match
    (colors flavors : Rat) :
    electricMesonCharges colors flavors =
      magneticMesonCharges colors flavors := by
  ext
  · simp [electricMesonCharges, magneticMesonCharges,
      electricQuarkCharges, electricAntiquarkCharges, AbelianCharges.add]
  · simp [electricMesonCharges, magneticMesonCharges,
      electricQuarkCharges, electricAntiquarkCharges, AbelianCharges.add]
    ring

theorem baryon_operator_charges_match
    (colors flavors : Rat)
    (magneticRankNonzero : flavors - colors ≠ 0) :
    electricBaryonCharges colors flavors =
      magneticBaryonCharges colors flavors := by
  ext <;>
    simp [electricBaryonCharges, magneticBaryonCharges,
      electricQuarkCharges, magneticQuarkCharges, AbelianCharges.scale]
  · field_simp
  · ring

theorem magnetic_superpotential_has_baryon_zero_and_r_charge_two
    (colors flavors : Rat)
    (flavorsNonzero : flavors ≠ 0) :
    (magneticSuperpotentialCharges colors flavors).baryon = 0 ∧
      (magneticSuperpotentialCharges colors flavors).rCharge = 2 := by
  constructor <;>
    simp [magneticSuperpotentialCharges, magneticMesonCharges,
      magneticQuarkCharges, magneticAntiquarkCharges,
      AbelianCharges.add]
  · ring
  · field_simp
    ring

theorem magnetic_superpotential_contracts_all_nonabelian_indices :
    MagneticSuperpotentialIndicesContract := by
  exact ⟨Or.inl ⟨rfl, rfl⟩,
    Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

theorem electric_anomalies_have_paper_values
    (colors flavors : Rat) :
    electricAnomalies colors flavors =
      paperAnomalies colors flavors := by
  rfl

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
  exact
    (electric_anomalies_have_paper_values colors flavors).trans
      (magnetic_anomalies_have_paper_values
        colors flavors flavorsNonzero magneticRankNonzero).symm

def mesonScalingDimension (colors flavors : Rat) : Rat :=
  3 * (flavors - colors) / flavors

theorem meson_unitarity_bound_implies_lower_conformal_window
    (colors flavors mesonDimension : Rat)
    (positiveFlavors : 0 < flavors)
    (dimensionCalculation :
      mesonDimension = mesonScalingDimension colors flavors)
    (scalarUnitarity : 1 ≤ mesonDimension) :
    3 * colors ≤ 2 * flavors := by
  rw [dimensionCalculation] at scalarUnitarity
  unfold mesonScalingDimension at scalarUnitarity
  rw [le_div_iff₀ positiveFlavors] at scalarUnitarity
  linarith

/--
Paper-local physical relations.  The structure stores no proofs of the
duality proposal, its consistency checks, fixed-point existence, or physical
grounding.
-/
structure Framework where
  parameters : SQCDParameters
  selectedExceptionalInstantonFormula : ExceptionalInstantonFormulaReadout
  exceptionalInstantonFormulaRepresentsAt :
    ExceptionalInstantonFormulaReadout → SQCDParameters → Prop
  descriptionValidAt : Description → SQCDParameters → Prop
  describesSameInfraredPhysics :
    Description → Description → SQCDParameters → Prop
  operatorDictionaryProposed :
    GaugeInvariantOperator → SQCDParameters → Prop
  magneticSuperpotentialPresent : SQCDParameters → Prop
  interactingFixedPointExists : SQCDParameters → Prop
  fixedPointClaimNotProved : SQCDParameters → Prop
  dualityProposalNotProved : SQCDParameters → Prop
  exceptionalBoundaryCaseRequiresInstanton : SQCDParameters → Prop
  massDeformationSupportsProposalAt :
    SQCDParameters -> MassFlowRegime -> Prop
  massDeformationProvesDualityAt :
    SQCDParameters -> MassFlowRegime -> Prop
  theoryUsesDescription :
    Theory → Description → SQCDParameters → Prop
  descriptionRepresentsWorld :
    Description → World → SQCDParameters → Prop

namespace Framework

variable (framework : Framework)

def colorsRat : Rat := framework.parameters.colors

def flavorsRat : Rat := framework.parameters.flavors

def magneticRankRat : Rat :=
  framework.flavorsRat - framework.colorsRat

def interpretationContext :
    InterpretationContext Description Description SQCDParameters where
  modelOf := id
  mathematicallyIsomorphic := fun left right =>
    left = right
  physicallyEquivalent := fun left right parameters =>
    framework.describesSameInfraredPhysics left right parameters

def SeibergDualityProposal : Prop :=
  framework.interpretationContext.physicallyEquivalent
    .electric .magnetic framework.parameters

theorem representation_equivalence_realizes_seiberg_duality_proposal
    (equivalence :
      framework.interpretationContext.physicallyEquivalent
        .electric .magnetic framework.parameters) :
    framework.SeibergDualityProposal :=
  equivalence

def DualDescriptionSetup : Prop :=
  0 < framework.parameters.colors ∧
    framework.parameters.HasMagneticDescription ∧
      framework.descriptionValidAt .electric framework.parameters ∧
        framework.descriptionValidAt .magnetic framework.parameters

theorem electric_and_magnetic_inputs_establish_dual_description_setup
    (electric :
      0 < framework.parameters.colors ∧
        framework.descriptionValidAt .electric framework.parameters)
    (magnetic :
      framework.parameters.HasMagneticDescription ∧
        framework.descriptionValidAt .magnetic framework.parameters) :
    framework.DualDescriptionSetup :=
  ⟨electric.1, magnetic.1, electric.2, magnetic.2⟩

def OperatorChargeCalculationAt : Prop :=
  framework.flavorsRat ≠ 0 ∧
    framework.magneticRankRat ≠ 0 ∧
      electricMesonCharges framework.colorsRat framework.flavorsRat =
        magneticMesonCharges framework.colorsRat framework.flavorsRat ∧
      electricBaryonCharges framework.colorsRat framework.flavorsRat =
        magneticBaryonCharges framework.colorsRat framework.flavorsRat

def RepresentationCalculationAt (_framework : Framework) : Prop :=
  electricMesonRepresentations = magneticMesonRepresentations ∧
    MagneticSuperpotentialIndicesContract

def SuperpotentialCalculationAt : Prop :=
  (magneticSuperpotentialCharges
      framework.colorsRat framework.flavorsRat).baryon = 0 ∧
    (magneticSuperpotentialCharges
      framework.colorsRat framework.flavorsRat).rCharge = 2

def OperatorDictionaryCalculation : Prop :=
  framework.flavorsRat ≠ 0 ∧
    framework.magneticRankRat ≠ 0 ∧
      electricMesonCharges framework.colorsRat framework.flavorsRat =
        magneticMesonCharges framework.colorsRat framework.flavorsRat ∧
      electricBaryonCharges framework.colorsRat framework.flavorsRat =
        magneticBaryonCharges framework.colorsRat framework.flavorsRat ∧
      electricMesonRepresentations = magneticMesonRepresentations ∧
      MagneticSuperpotentialIndicesContract ∧
      (magneticSuperpotentialCharges
          framework.colorsRat framework.flavorsRat).baryon = 0 ∧
      (magneticSuperpotentialCharges
          framework.colorsRat framework.flavorsRat).rCharge = 2

def DualDictionaryRouteApplicable : Prop :=
  framework.DualDescriptionSetup ∧
    (∀ operator,
      framework.operatorDictionaryProposed operator framework.parameters) ∧
    framework.magneticSuperpotentialPresent framework.parameters ∧
    framework.OperatorDictionaryCalculation

theorem selected_dictionary_inputs_make_route_applicable
    (setup : framework.DualDescriptionSetup)
    (dictionary :
      ∀ operator,
        framework.operatorDictionaryProposed operator framework.parameters)
    (superpotential :
      framework.magneticSuperpotentialPresent framework.parameters)
    (charges : framework.OperatorChargeCalculationAt)
    (representations : framework.RepresentationCalculationAt)
    (superpotentialCharges : framework.SuperpotentialCalculationAt) :
    framework.DualDictionaryRouteApplicable :=
  ⟨setup, dictionary, superpotential, charges.1, charges.2.1,
    charges.2.2.1, charges.2.2.2, representations.1,
    representations.2, superpotentialCharges.1,
    superpotentialCharges.2⟩

def EstablishedDualDictionary : Prop :=
  framework.DualDictionaryRouteApplicable ∧
    framework.operatorDictionaryProposed .meson framework.parameters ∧
      framework.operatorDictionaryProposed .baryon framework.parameters ∧
        framework.operatorDictionaryProposed .antibaryon
          framework.parameters ∧
          framework.magneticSuperpotentialPresent framework.parameters ∧
            framework.OperatorDictionaryCalculation

theorem paper_quantum_numbers_make_dual_dictionary_route_applicable
    (setup : framework.DualDescriptionSetup)
    (dictionary :
      ∀ operator,
        framework.operatorDictionaryProposed operator framework.parameters)
    (superpotential :
      framework.magneticSuperpotentialPresent framework.parameters)
    (flavorsNonzero : framework.flavorsRat ≠ 0)
    (magneticRankNonzero : framework.magneticRankRat ≠ 0) :
    framework.DualDictionaryRouteApplicable := by
  refine ⟨setup, dictionary, superpotential, flavorsNonzero,
    magneticRankNonzero, ?_, ?_, rfl, ?_, ?_⟩
  · exact meson_operator_charges_match _ _
  · exact baryon_operator_charges_match _ _ magneticRankNonzero
  · exact magnetic_superpotential_contracts_all_nonabelian_indices
  · exact
      (magnetic_superpotential_has_baryon_zero_and_r_charge_two
        framework.colorsRat framework.flavorsRat
          flavorsNonzero)

theorem applicable_dictionary_route_establishes_dual_dictionary
    (route : framework.DualDictionaryRouteApplicable) :
    framework.EstablishedDualDictionary :=
  ⟨route, route.2.1 .meson, route.2.1 .baryon,
    route.2.1 .antibaryon, route.2.2.1, route.2.2.2⟩

def AnomalyMatchingRouteApplicable : Prop :=
  framework.DualDescriptionSetup ∧
    framework.flavorsRat ≠ 0 ∧
      framework.magneticRankRat ≠ 0 ∧
        electricAnomalies framework.colorsRat framework.flavorsRat =
          paperAnomalies framework.colorsRat framework.flavorsRat ∧
        magneticAnomalies framework.colorsRat framework.flavorsRat =
          paperAnomalies framework.colorsRat framework.flavorsRat

def EstablishedAnomalyMatching : Prop :=
  framework.AnomalyMatchingRouteApplicable ∧
    electricAnomalies framework.colorsRat framework.flavorsRat =
      magneticAnomalies framework.colorsRat framework.flavorsRat

theorem anomaly_calculations_make_matching_route_applicable
    (setup : framework.DualDescriptionSetup)
    (flavorsNonzero : framework.flavorsRat ≠ 0)
    (magneticRankNonzero : framework.magneticRankRat ≠ 0) :
    framework.AnomalyMatchingRouteApplicable :=
  ⟨setup, flavorsNonzero, magneticRankNonzero,
    electric_anomalies_have_paper_values _ _,
    magnetic_anomalies_have_paper_values
      _ _ flavorsNonzero magneticRankNonzero⟩

theorem anomaly_route_establishes_all_six_matches
    (route : framework.AnomalyMatchingRouteApplicable) :
    framework.EstablishedAnomalyMatching :=
  ⟨route, route.2.2.2.1.trans route.2.2.2.2.symm⟩

theorem dictionary_and_anomaly_calculations_establish_matching
    (dictionary : framework.EstablishedDualDictionary)
    (electricCalculation :
      electricAnomalies framework.colorsRat framework.flavorsRat =
        paperAnomalies framework.colorsRat framework.flavorsRat)
    (magneticCalculation :
      magneticAnomalies framework.colorsRat framework.flavorsRat =
        paperAnomalies framework.colorsRat framework.flavorsRat) :
    framework.EstablishedAnomalyMatching :=
  ⟨⟨dictionary.1.1, dictionary.1.2.2.2.1,
      dictionary.1.2.2.2.2.1, electricCalculation,
      magneticCalculation⟩,
    electricCalculation.trans magneticCalculation.symm⟩

def PositiveFlavorCount : Prop :=
  0 < framework.flavorsRat

def ConformalWindowRouteApplicable
    (mesonDimension : Rat) : Prop :=
  0 < framework.flavorsRat ∧
    framework.interactingFixedPointExists framework.parameters ∧
      mesonDimension =
        mesonScalingDimension framework.colorsRat framework.flavorsRat ∧
        1 ≤ mesonDimension

def EstablishedConformalWindowConstraint
    (mesonDimension : Rat) : Prop :=
  framework.ConformalWindowRouteApplicable mesonDimension ∧
    3 * framework.colorsRat ≤ 2 * framework.flavorsRat

theorem conformal_inputs_establish_lower_window_constraint
    {mesonDimension : Rat}
    (route : framework.ConformalWindowRouteApplicable mesonDimension) :
    framework.EstablishedConformalWindowConstraint mesonDimension :=
  ⟨route,
    meson_unitarity_bound_implies_lower_conformal_window
      framework.colorsRat framework.flavorsRat mesonDimension
        route.1 route.2.2.1 route.2.2.2⟩

theorem fixed_point_dimension_and_unitarity_establish_lower_window
    {mesonDimension : Rat}
    (positiveFlavors : framework.PositiveFlavorCount)
    (fixedPoint :
      framework.interactingFixedPointExists framework.parameters)
    (dimension :
      mesonDimension =
        mesonScalingDimension framework.colorsRat framework.flavorsRat)
    (unitarity : 1 ≤ mesonDimension) :
    framework.EstablishedConformalWindowConstraint mesonDimension :=
  framework.conformal_inputs_establish_lower_window_constraint
    ⟨positiveFlavors, fixedPoint, dimension, unitarity⟩

def TheoryModelGrounding : Prop :=
  framework.theoryUsesDescription
      .n1SupersymmetricQCD .electric framework.parameters ∧
    framework.theoryUsesDescription
      .n1SupersymmetricQCD .magnetic framework.parameters ∧
    framework.descriptionRepresentsWorld
      .electric .selectedInfraredSector framework.parameters ∧
    framework.descriptionRepresentsWorld
      .magnetic .selectedInfraredSector framework.parameters

def ExceptionalBoundaryInstantonResult : Prop :=
  framework.exceptionalBoundaryCaseRequiresInstanton framework.parameters ∧
    framework.exceptionalInstantonFormulaRepresentsAt
      framework.selectedExceptionalInstantonFormula framework.parameters ∧
      framework.selectedExceptionalInstantonFormula.parameters =
        framework.parameters ∧
        framework.selectedExceptionalInstantonFormula.SourceFormulaAt

end Framework

structure DualOfDualData (FieldValue : Type u) where
  parameters : SQCDParameters
  electricCompositeMeson : FieldValue
  firstMagneticMeson : FieldValue
  secondMagneticMeson : FieldValue
  superpotentialValue : FieldValue

namespace DualOfDualData

variable {FieldValue : Type u} [Field FieldValue]

def HasPaperSuperpotential (data : DualOfDualData FieldValue) : Prop :=
  data.superpotentialValue =
    (data.firstMagneticMeson - data.electricCompositeMeson) *
      data.secondMagneticMeson

def SatisfiesMesonFTerms (data : DualOfDualData FieldValue) : Prop :=
  data.firstMagneticMeson - data.electricCompositeMeson = 0 ∧
    data.secondMagneticMeson = 0

def MesonsIntegrateOutToOriginal
    (data : DualOfDualData FieldValue) : Prop :=
  data.firstMagneticMeson = data.electricCompositeMeson ∧
    data.secondMagneticMeson = 0

def DualOfDualRouteApplicable (data : DualOfDualData FieldValue) : Prop :=
  data.parameters.colors ≤ data.parameters.flavors ∧
    data.HasPaperSuperpotential ∧
      data.SatisfiesMesonFTerms

def EstablishedDualOfDualConsistency
    (data : DualOfDualData FieldValue) : Prop :=
  data.DualOfDualRouteApplicable ∧
    data.parameters.flavors - data.parameters.magneticColors =
      data.parameters.colors ∧
    data.MesonsIntegrateOutToOriginal

theorem dual_of_dual_route_recovers_electric_description
    (data : DualOfDualData FieldValue)
    (route : data.DualOfDualRouteApplicable) :
    data.EstablishedDualOfDualConsistency := by
  refine ⟨route,
    data.parameters.dual_of_dual_recovers_electric_rank route.1,
    sub_eq_zero.mp route.2.2.1, route.2.2.2⟩

end DualOfDualData

namespace Framework

variable {FieldValue : Type u} [Field FieldValue]

def SecondDualLocalSetup
    (framework : Framework) (data : DualOfDualData FieldValue) : Prop :=
  data.parameters = framework.parameters ∧
    data.parameters.colors ≤ data.parameters.flavors

omit [Field FieldValue] in
theorem dictionary_and_second_dual_local_setup_establish_second_dual_setup
    (framework : Framework)
    (data : DualOfDualData FieldValue)
    (dictionary : framework.EstablishedDualDictionary)
    (localSetup : framework.SecondDualLocalSetup data) :
    framework.EstablishedDualDictionary ∧
      data.parameters = framework.parameters ∧
        data.parameters.colors ≤ data.parameters.flavors :=
  ⟨dictionary, localSetup.1, localSetup.2⟩

omit [Field FieldValue] in
theorem second_dual_setup_recovers_rank
    (framework : Framework)
    (data : DualOfDualData FieldValue)
    (setup :
      framework.EstablishedDualDictionary ∧
        data.parameters = framework.parameters ∧
          data.parameters.colors ≤ data.parameters.flavors) :
    data.parameters.flavors - data.parameters.magneticColors =
      data.parameters.colors :=
  data.parameters.dual_of_dual_recovers_electric_rank setup.2.2

theorem second_dual_fterms_reduce_mesons
    (data : DualOfDualData FieldValue)
    (fTerms : data.SatisfiesMesonFTerms) :
    data.MesonsIntegrateOutToOriginal :=
  ⟨sub_eq_zero.mp fTerms.1, fTerms.2⟩

theorem second_dual_inputs_and_calculations_establish_involution
    (framework : Framework)
    (data : DualOfDualData FieldValue)
    (setup :
      framework.EstablishedDualDictionary ∧
        data.parameters = framework.parameters ∧
          data.parameters.colors ≤ data.parameters.flavors)
    (superpotential : data.HasPaperSuperpotential)
    (fTerms : data.SatisfiesMesonFTerms)
    (rank :
      data.parameters.flavors - data.parameters.magneticColors =
        data.parameters.colors)
    (reducedMesons : data.MesonsIntegrateOutToOriginal) :
    data.parameters = framework.parameters ∧
      data.EstablishedDualOfDualConsistency :=
  ⟨setup.2.1, ⟨⟨setup.2.2, superpotential, fTerms⟩,
    rank, reducedMesons⟩⟩

end Framework

structure MassDeformationData (FieldValue : Type u) where
  parameters : SQCDParameters
  mass : FieldValue
  magneticLinearMesonDeformationSelectedAt :
    FieldValue -> SQCDParameters -> Prop
  magneticQuark : Nat → FieldValue
  magneticAntiquark : Nat → FieldValue
  magneticMeson : Nat → Nat → FieldValue
  lowEnergySuperpotentialValue : FieldValue
  higgsedMagneticRank : Nat
  lightFlavorCount : Nat

namespace MassDeformationData

variable {FieldValue : Type u} [Field FieldValue]

def lastFlavorIndex (data : MassDeformationData FieldValue) : Nat :=
  data.parameters.flavors - 1

def IsLightFlavor
    (data : MassDeformationData FieldValue) (flavor : Nat) : Prop :=
  flavor < data.lastFlavorIndex

def cubicSuperpotentialSum
    (data : MassDeformationData FieldValue)
    (flavorCount : Nat) : FieldValue :=
  (Finset.range flavorCount).sum fun i =>
    (Finset.range flavorCount).sum fun j =>
      data.magneticMeson i j *
        data.magneticQuark i *
        data.magneticAntiquark j

def HasNonzeroSingleFlavorMass
    (data : MassDeformationData FieldValue) : Prop :=
  data.mass ≠ 0

def SatisfiesMassDeformationFTerms
    (data : MassDeformationData FieldValue) : Prop :=
  data.magneticQuark data.lastFlavorIndex *
        data.magneticAntiquark data.lastFlavorIndex = -data.mass ∧
    (∀ flavor,
      data.IsLightFlavor flavor →
        data.magneticQuark flavor *
            data.magneticAntiquark data.lastFlavorIndex = 0) ∧
    (∀ flavor,
      data.IsLightFlavor flavor →
        data.magneticQuark data.lastFlavorIndex *
            data.magneticAntiquark flavor = 0)

def LastMagneticFlavorCondenses
    (data : MassDeformationData FieldValue) : Prop :=
  data.magneticQuark data.lastFlavorIndex ≠ 0 ∧
    data.magneticAntiquark data.lastFlavorIndex ≠ 0

def FundamentalCondensateHiggsesOneColor
    (data : MassDeformationData FieldValue) : Prop :=
  data.LastMagneticFlavorCondenses →
    data.higgsedMagneticRank = data.parameters.magneticColors - 1

def SatisfiesHeavyMesonFTerms
    (data : MassDeformationData FieldValue) : Prop :=
  data.magneticMeson data.lastFlavorIndex data.lastFlavorIndex = 0 ∧
    (∀ flavor,
      data.IsLightFlavor flavor →
        data.magneticMeson flavor data.lastFlavorIndex = 0) ∧
    (∀ flavor,
      data.IsLightFlavor flavor →
        data.magneticMeson data.lastFlavorIndex flavor = 0)

def LowEnergyFieldCalculation
    (data : MassDeformationData FieldValue) : Prop :=
  data.lightFlavorCount = data.parameters.flavors - 1 ∧
    data.lowEnergySuperpotentialValue =
      data.cubicSuperpotentialSum data.lightFlavorCount

def MassDeformationRouteApplicable
    (data : MassDeformationData FieldValue) : Prop :=
  data.parameters.colors + 1 ≤ data.parameters.flavors ∧
    data.HasNonzeroSingleFlavorMass ∧
      data.magneticLinearMesonDeformationSelectedAt
          data.mass data.parameters ∧
        data.SatisfiesMassDeformationFTerms ∧
          data.FundamentalCondensateHiggsesOneColor ∧
            data.SatisfiesHeavyMesonFTerms ∧
              data.LowEnergyFieldCalculation

def EstablishedMassDeformationConsistency
    (data : MassDeformationData FieldValue) : Prop :=
  data.MassDeformationRouteApplicable ∧
    data.LastMagneticFlavorCondenses ∧
      data.higgsedMagneticRank =
        data.parameters.AfterOneFlavorMass.magneticColors ∧
      data.lightFlavorCount =
        data.parameters.AfterOneFlavorMass.flavors ∧
      data.SatisfiesHeavyMesonFTerms ∧
      data.lowEnergySuperpotentialValue =
        data.cubicSuperpotentialSum data.lightFlavorCount

theorem nonzero_mass_fterm_forces_last_flavor_condensate
    (data : MassDeformationData FieldValue)
    (nonzeroMass : data.HasNonzeroSingleFlavorMass)
    (fTerms : data.SatisfiesMassDeformationFTerms) :
    data.LastMagneticFlavorCondenses := by
  unfold HasNonzeroSingleFlavorMass at nonzeroMass
  unfold SatisfiesMassDeformationFTerms at fTerms
  constructor
  · intro quarkZero
    rw [quarkZero, zero_mul] at fTerms
    exact nonzeroMass (neg_eq_zero.mp fTerms.1.symm)
  · intro antiquarkZero
    rw [antiquarkZero, mul_zero] at fTerms
    exact nonzeroMass (neg_eq_zero.mp fTerms.1.symm)

theorem one_flavor_mass_route_matches_dual_rank_rule
    (data : MassDeformationData FieldValue)
    (route : data.MassDeformationRouteApplicable) :
    data.EstablishedMassDeformationConsistency := by
  have condensate :=
    data.nonzero_mass_fterm_forces_last_flavor_condensate
      route.2.1 route.2.2.2.1
  have rankStep :=
    route.2.2.2.2.1 condensate
  have rankIdentity :=
    data.parameters.one_flavor_mass_reduces_magnetic_rank_by_one route.1
  exact
    ⟨route, condensate, rankStep.trans rankIdentity,
      by simpa [SQCDParameters.AfterOneFlavorMass] using
        route.2.2.2.2.2.2.1,
      route.2.2.2.2.2.1,
      route.2.2.2.2.2.2.2⟩

end MassDeformationData

namespace Framework

variable {FieldValue : Type u} [Field FieldValue]

def MassDeformationLocalSetup
    (framework : Framework) (data : MassDeformationData FieldValue) : Prop :=
  data.parameters = framework.parameters ∧
    data.parameters.colors + 1 ≤ data.parameters.flavors ∧
      data.HasNonzeroSingleFlavorMass ∧
        data.magneticLinearMesonDeformationSelectedAt
          data.mass data.parameters

theorem dictionary_and_mass_local_setup_establish_mass_setup
    (framework : Framework)
    (data : MassDeformationData FieldValue)
    (dictionary : framework.EstablishedDualDictionary)
    (localSetup : framework.MassDeformationLocalSetup data) :
    framework.EstablishedDualDictionary ∧
      data.parameters = framework.parameters ∧
        data.parameters.colors + 1 ≤ data.parameters.flavors ∧
          data.HasNonzeroSingleFlavorMass ∧
            data.magneticLinearMesonDeformationSelectedAt
              data.mass data.parameters :=
  ⟨dictionary, localSetup.1, localSetup.2.1,
    localSetup.2.2.1, localSetup.2.2.2⟩

theorem mass_setup_and_fterms_force_condensate
    (framework : Framework)
    (data : MassDeformationData FieldValue)
    (setup :
      framework.EstablishedDualDictionary ∧
        data.parameters = framework.parameters ∧
          data.parameters.colors + 1 ≤ data.parameters.flavors ∧
            data.HasNonzeroSingleFlavorMass ∧
              data.magneticLinearMesonDeformationSelectedAt
                data.mass data.parameters)
    (fTerms : data.SatisfiesMassDeformationFTerms) :
    data.LastMagneticFlavorCondenses :=
  data.nonzero_mass_fterm_forces_last_flavor_condensate
    setup.2.2.2.1 fTerms

theorem mass_inputs_and_calculations_establish_mass_flow
    (framework : Framework)
    (data : MassDeformationData FieldValue)
    (setup :
      framework.EstablishedDualDictionary ∧
        data.parameters = framework.parameters ∧
          data.parameters.colors + 1 ≤ data.parameters.flavors ∧
            data.HasNonzeroSingleFlavorMass ∧
              data.magneticLinearMesonDeformationSelectedAt
                data.mass data.parameters)
    (fTerms : data.SatisfiesMassDeformationFTerms)
    (condensate : data.LastMagneticFlavorCondenses)
    (higgsing : data.FundamentalCondensateHiggsesOneColor)
    (heavyMesons : data.SatisfiesHeavyMesonFTerms)
    (lowEnergyFields : data.LowEnergyFieldCalculation) :
    data.parameters = framework.parameters ∧
      data.EstablishedMassDeformationConsistency := by
  have route : data.MassDeformationRouteApplicable :=
    ⟨setup.2.2.1, setup.2.2.2.1, setup.2.2.2.2,
      fTerms, higgsing, heavyMesons, lowEnergyFields⟩
  have rankStep := higgsing condensate
  have rankIdentity :=
    data.parameters.one_flavor_mass_reduces_magnetic_rank_by_one
      setup.2.2.1
  exact
    ⟨setup.2.1, route, condensate, rankStep.trans rankIdentity,
      by simpa [SQCDParameters.AfterOneFlavorMass] using
        lowEnergyFields.1,
      heavyMesons, lowEnergyFields.2⟩

end Framework

structure MassFlowClaimInterpretation (FieldValue : Type u) where
  theoryClaim :
    Theory ->
      MagneticMassDeformationModel
        Description SQCDParameters FieldValue FieldValue MassFlowRegime ->
      MagneticMassDeformationClaim -> Prop
  physicalClaim :
    World ->
      MagneticMassDeformationModel
        Description SQCDParameters FieldValue FieldValue MassFlowRegime ->
      MagneticMassDeformationClaim -> Prop

namespace Framework

variable {FieldValue : Type u} [Field FieldValue]
variable (framework : Framework)

/-! ## Shared magnetic mass-deformation adapter -/

def sharedCondensate
    (_framework : Framework)
    (data : MassDeformationData FieldValue) : FieldValue :=
  data.magneticQuark data.lastFlavorIndex *
    data.magneticAntiquark data.lastFlavorIndex

def toMagneticMassDeformationContext
    (data : MassDeformationData FieldValue) :
    MagneticMassDeformationContext
      Description SQCDParameters FieldValue FieldValue MassFlowRegime where
  selectedElectricDescription := .electric
  selectedMagneticDescription := .magnetic
  selectedParameters := data.parameters
  selectedReducedParameters := data.parameters.AfterOneFlavorMass
  selectedMass := data.mass
  selectedCondensate := framework.sharedCondensate data
  selectedOriginalMagneticRank := data.parameters.magneticColors
  selectedRankDrop := 1
  selectedHiggsedMagneticRank := data.higgsedMagneticRank
  selectedRegime := .oneFlavorMagneticFlow
  validity :=
    { validAt := fun description regime =>
        regime = .oneFlavorMagneticFlow ∧
          framework.descriptionValidAt description data.parameters }
  proposedEquivalentAt :=
    fun electricDescription magneticDescription parameters regime =>
    electricDescription = .electric ∧
      magneticDescription = .magnetic ∧
        parameters = data.parameters ∧
          regime = .oneFlavorMagneticFlow ∧
            framework.describesSameInfraredPhysics
              electricDescription magneticDescription parameters
  oneFlavorMassSelectedAt := fun mass parameters regime =>
    mass = data.mass ∧
      parameters = data.parameters ∧
        regime = .oneFlavorMagneticFlow ∧
          data.HasNonzeroSingleFlavorMass
  magneticDeformationSelectedAt := fun mass parameters regime =>
    mass = data.mass ∧
      parameters = data.parameters ∧
        regime = .oneFlavorMagneticFlow ∧
          data.magneticLinearMesonDeformationSelectedAt
            data.mass data.parameters
  ftermResponseCalculatedAt :=
    fun mass condensate parameters regime =>
      mass = data.mass ∧
        condensate = framework.sharedCondensate data ∧
          parameters = data.parameters ∧
            regime = .oneFlavorMagneticFlow ∧
              data.SatisfiesMassDeformationFTerms
  nonzeroCondensateEstablishedAt := fun condensate parameters regime =>
    condensate = framework.sharedCondensate data ∧
      parameters = data.parameters ∧
        regime = .oneFlavorMagneticFlow ∧
          data.LastMagneticFlavorCondenses
  condensateHiggsesRankAt :=
    fun condensate originalRank rankDrop higgsedRank parameters regime =>
      condensate = framework.sharedCondensate data ∧
        originalRank = data.parameters.magneticColors ∧
          rankDrop = 1 ∧
            higgsedRank = data.higgsedMagneticRank ∧
              parameters = data.parameters ∧
                regime = .oneFlavorMagneticFlow ∧
                  data.FundamentalCondensateHiggsesOneColor
  reducedParametersCalculatedAt := fun parameters reduced regime =>
    parameters = data.parameters ∧
      reduced = data.parameters.AfterOneFlavorMass ∧
        regime = .oneFlavorMagneticFlow ∧
          data.LowEnergyFieldCalculation
  reducedRankMatchesDictionaryAt := fun reduced rank regime =>
    reduced = data.parameters.AfterOneFlavorMass ∧
      rank = data.higgsedMagneticRank ∧
        regime = .oneFlavorMagneticFlow ∧
          data.higgsedMagneticRank =
            data.parameters.AfterOneFlavorMass.magneticColors
  massFlowSupportsProposalAt :=
    fun parameters regime =>
      framework.massDeformationSupportsProposalAt parameters regime
  massFlowProvesDualityAt :=
    fun parameters regime =>
      framework.massDeformationProvesDualityAt parameters regime

def sharedMagneticMassDeformationModel
    (data : MassDeformationData FieldValue) :
    MagneticMassDeformationModel
      Description SQCDParameters FieldValue FieldValue MassFlowRegime :=
  framework.toMagneticMassDeformationContext data |>.selectedModel

theorem magnetic_mass_deformation_model_retains_paper_semantics
    (data : MassDeformationData FieldValue) :
    framework.toMagneticMassDeformationContext data
      |>.SelectedMassFlowSemanticsAt
        (framework.sharedMagneticMassDeformationModel data) :=
  rfl

def toMagneticMassDeformationInterpretation
    (claims : MassFlowClaimInterpretation FieldValue) :
    MagneticMassDeformationInterpretation
      Theory World Description SQCDParameters FieldValue FieldValue
        MassFlowRegime where
  theoryUsesMagneticMassDeformationModel := fun theory model =>
    framework.theoryUsesDescription
        theory model.electricDescription model.parameters ∧
      framework.theoryUsesDescription
        theory model.magneticDescription model.parameters
  magneticMassDeformationModelRepresentsWorld := fun model world =>
    framework.descriptionRepresentsWorld
        model.electricDescription world model.parameters ∧
      framework.descriptionRepresentsWorld
        model.magneticDescription world model.parameters
  theoryClaim := claims.theoryClaim
  physicalClaim := claims.physicalClaim

/--
Paper-local realization relation for the typed Seiberg mass-flow derivation.
It names the raw one-flavor F-term/Higgsing route and the explicit proposal,
dictionary, support, and nonproof hypotheses needed by the shared adapter.
-/
def seibergMagneticMassDeformationDerivationObtains
    (data : MassDeformationData FieldValue) :
    SeibergMagneticMassDeformationDerivation -> Prop
  | .magneticMesonFtermAndFundamentalOneColorHiggsing =>
      data.parameters = framework.parameters ∧
        framework.SeibergDualityProposal ∧
          framework.EstablishedDualDictionary ∧
            data.MassDeformationRouteApplicable ∧
              framework.massDeformationSupportsProposalAt
                  data.parameters .oneFlavorMagneticFlow ∧
                ¬framework.massDeformationProvesDualityAt
                  data.parameters .oneFlavorMagneticFlow

theorem one_flavor_mass_flow_makes_shared_route_applicable
    (data : MassDeformationData FieldValue)
    (coherence : data.parameters = framework.parameters)
    (proposal : framework.SeibergDualityProposal)
    (dictionary : framework.EstablishedDualDictionary)
    (flow : data.EstablishedMassDeformationConsistency)
    (support : framework.massDeformationSupportsProposalAt
      data.parameters .oneFlavorMagneticFlow)
    (notProof : ¬framework.massDeformationProvesDualityAt
      data.parameters .oneFlavorMagneticFlow) :
    framework.toMagneticMassDeformationContext data
      |>.MagneticMassDeformationRouteApplicableAt
        (framework.sharedMagneticMassDeformationModel data) := by
  have dualSetup := dictionary.1.1
  have electricValid :
      framework.descriptionValidAt .electric data.parameters := by
    simpa [coherence] using dualSetup.2.2.1
  have magneticValid :
      framework.descriptionValidAt .magnetic data.parameters := by
    simpa [coherence] using dualSetup.2.2.2
  have proposalAtData :
      framework.describesSameInfraredPhysics
        .electric .magnetic data.parameters := by
    change framework.describesSameInfraredPhysics
      .electric .magnetic framework.parameters at proposal
    simpa [coherence] using proposal
  rcases flow with
    ⟨route, condensate, rankMatch, lightFlavors, heavyMesons,
      lowEnergyCalculation⟩
  rcases route with
    ⟨enoughFlavors, nonzeroMass, magneticDeformation, fTerms, higgsing,
      heavyFterms, lowEnergyFields⟩
  apply framework.toMagneticMassDeformationContext data
    |>.setup_calculation_and_scope_make_route_applicable
  · exact framework.magnetic_mass_deformation_model_retains_paper_semantics
      data
  · exact
      ⟨⟨rfl, electricValid⟩, ⟨rfl, magneticValid⟩,
        ⟨rfl, rfl, rfl, rfl, proposalAtData⟩,
        ⟨rfl, rfl, rfl, nonzeroMass⟩,
        ⟨rfl, rfl, rfl, magneticDeformation⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _setup
      exact ⟨rfl, rfl, rfl, rfl, fTerms⟩
    · intro _setup _sharedFterms
      exact ⟨rfl, rfl, rfl, condensate⟩
    · intro _setup _sharedCondensate
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, higgsing⟩
    · intro _setup _sharedHiggsing
      exact ⟨rfl, rfl, rfl, lowEnergyFields⟩
    · intro _setup _sharedHiggsing _sharedReducedParameters
      exact ⟨rfl, rfl, rfl, rankMatch⟩
  · intro _
    exact ⟨support, notProof⟩

/--
The paper's raw one-flavor route supplies the shared route directly after its
F-term calculation derives the condensate and rank-match outputs. This helper
does not ask the caller for the packaged paper endpoint.
-/
theorem one_flavor_mass_source_inputs_make_shared_route_applicable
    (data : MassDeformationData FieldValue)
    (coherence : data.parameters = framework.parameters)
    (proposal : framework.SeibergDualityProposal)
    (dictionary : framework.EstablishedDualDictionary)
    (route : data.MassDeformationRouteApplicable)
    (support : framework.massDeformationSupportsProposalAt
      data.parameters .oneFlavorMagneticFlow)
    (notProof : ¬framework.massDeformationProvesDualityAt
      data.parameters .oneFlavorMagneticFlow) :
    framework.toMagneticMassDeformationContext data
      |>.MagneticMassDeformationRouteApplicableAt
        (framework.sharedMagneticMassDeformationModel data) :=
  framework.one_flavor_mass_flow_makes_shared_route_applicable
    data coherence proposal dictionary
      (data.one_flavor_mass_route_matches_dual_rank_rule route)
      support notProof

/--
The raw Seiberg one-flavor F-term/Higgsing inputs structurally explain the
selected shared consistency phenomenon without consuming the packaged
consistency endpoint.
-/
theorem
    one_flavor_mass_source_inputs_realize_structural_shared_consistency_explanation
    (data : MassDeformationData FieldValue)
    (coherence : data.parameters = framework.parameters)
    (proposal : framework.SeibergDualityProposal)
    (dictionary : framework.EstablishedDualDictionary)
    (route : data.MassDeformationRouteApplicable)
    (support : framework.massDeformationSupportsProposalAt
      data.parameters .oneFlavorMagneticFlow)
    (notProof : ¬framework.massDeformationProvesDualityAt
      data.parameters .oneFlavorMagneticFlow) :
    framework.toMagneticMassDeformationContext data
      |>.DirectStructuralMagneticMassDeformationConsistencyExplanationAt
        (framework.sharedMagneticMassDeformationModel data) :=
  framework.toMagneticMassDeformationContext data
    |>.applicable_route_realizes_structural_magnetic_mass_deformation_consistency_explanation
      (framework.one_flavor_mass_source_inputs_make_shared_route_applicable
        data coherence proposal dictionary route support notProof)

/--
The same raw inputs realize a source-sensitive shared explanation whose token
retains Seiberg's fundamental one-color Higgsing rather than treating it as an
anonymous rank drop.
-/
theorem
    one_flavor_mass_source_inputs_realize_source_structural_shared_consistency_explanation
    (data : MassDeformationData FieldValue)
    (coherence : data.parameters = framework.parameters)
    (proposal : framework.SeibergDualityProposal)
    (dictionary : framework.EstablishedDualDictionary)
    (route : data.MassDeformationRouteApplicable)
    (support : framework.massDeformationSupportsProposalAt
      data.parameters .oneFlavorMagneticFlow)
    (notProof : ¬framework.massDeformationProvesDualityAt
      data.parameters .oneFlavorMagneticFlow) :
    framework.toMagneticMassDeformationContext data
      |>.DirectSourceStructuralMagneticMassDeformationConsistencyExplanationAt
        (framework.sharedMagneticMassDeformationModel data)
          .magneticMesonFtermAndFundamentalOneColorHiggsing
            (framework.seibergMagneticMassDeformationDerivationObtains
              data) := by
  apply framework.toMagneticMassDeformationContext data
    |>.source_derivation_and_applicable_route_realize_source_structural_magnetic_mass_deformation_consistency_explanation
      (framework.sharedMagneticMassDeformationModel data)
        .magneticMesonFtermAndFundamentalOneColorHiggsing
          (framework.seibergMagneticMassDeformationDerivationObtains data)
  · exact ⟨coherence, proposal, dictionary, route, support, notProof⟩
  · exact
      framework.one_flavor_mass_source_inputs_make_shared_route_applicable
        data coherence proposal dictionary route support notProof

theorem one_flavor_mass_flow_realizes_shared_consistency
    (data : MassDeformationData FieldValue)
    (coherence : data.parameters = framework.parameters)
    (proposal : framework.SeibergDualityProposal)
    (dictionary : framework.EstablishedDualDictionary)
    (flow : data.EstablishedMassDeformationConsistency)
    (support : framework.massDeformationSupportsProposalAt
      data.parameters .oneFlavorMagneticFlow)
    (notProof : ¬framework.massDeformationProvesDualityAt
      data.parameters .oneFlavorMagneticFlow) :
    framework.toMagneticMassDeformationContext data
      |>.EstablishedMagneticMassDeformationConsistencyAt
        (framework.sharedMagneticMassDeformationModel data) :=
  framework.toMagneticMassDeformationContext data
    |>.applicable_route_establishes_mass_deformation_consistency
      (framework.one_flavor_mass_flow_makes_shared_route_applicable
        data coherence proposal dictionary flow support notProof)

theorem one_flavor_mass_flow_exhibits_nonvacuous_shared_consistency
    (data : MassDeformationData FieldValue)
    (coherence : data.parameters = framework.parameters)
    (proposal : framework.SeibergDualityProposal)
    (dictionary : framework.EstablishedDualDictionary)
    (flow : data.EstablishedMassDeformationConsistency)
    (support : framework.massDeformationSupportsProposalAt
      data.parameters .oneFlavorMagneticFlow)
    (notProof : ¬framework.massDeformationProvesDualityAt
      data.parameters .oneFlavorMagneticFlow) :
    (framework.sharedMagneticMassDeformationModel data)
      |>.NonvacuousMagneticMassDeformationConsistencyAt :=
  framework.toMagneticMassDeformationContext data
    |>.established_result_exhibits_nonvacuous_mass_deformation_consistency
      (framework.one_flavor_mass_flow_realizes_shared_consistency
        data coherence proposal dictionary flow support notProof)

theorem magnetic_mass_deformation_model_inputs_establish_grounding
    (data : MassDeformationData FieldValue)
    (claims : MassFlowClaimInterpretation FieldValue)
    (theoryElectric : framework.theoryUsesDescription
      .n1SupersymmetricQCD .electric data.parameters)
    (theoryMagnetic : framework.theoryUsesDescription
      .n1SupersymmetricQCD .magnetic data.parameters)
    (worldElectric : framework.descriptionRepresentsWorld
      .electric .selectedInfraredSector data.parameters)
    (worldMagnetic : framework.descriptionRepresentsWorld
      .magnetic .selectedInfraredSector data.parameters)
    (theoryTransfer :
      ∀ claim,
        (framework.toMagneticMassDeformationContext data
          |>.SharedClaimHoldsAt
            (framework.sharedMagneticMassDeformationModel data) claim) ->
          claims.theoryClaim .n1SupersymmetricQCD
            (framework.sharedMagneticMassDeformationModel data) claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMagneticMassDeformationContext data
          |>.SharedClaimHoldsAt
            (framework.sharedMagneticMassDeformationModel data) claim) ->
          claims.physicalClaim .selectedInfraredSector
            (framework.sharedMagneticMassDeformationModel data) claim) :
    framework.toMagneticMassDeformationContext data
      |>.TheoryModelGroundingAt
        (framework.toMagneticMassDeformationInterpretation claims)
          .n1SupersymmetricQCD .selectedInfraredSector
            (framework.sharedMagneticMassDeformationModel data) := by
  apply framework.toMagneticMassDeformationContext data
    |>.theory_model_inputs_establish_grounding
      (framework.toMagneticMassDeformationInterpretation claims)
  · exact framework.magnetic_mass_deformation_model_retains_paper_semantics
      data
  · exact ⟨theoryElectric, theoryMagnetic⟩
  · exact ⟨worldElectric, worldMagnetic⟩
  · exact theoryTransfer
  · exact worldTransfer

theorem mass_flow_establishes_grounded_shared_consistency
    (data : MassDeformationData FieldValue)
    (claims : MassFlowClaimInterpretation FieldValue)
    (coherence : data.parameters = framework.parameters)
    (proposal : framework.SeibergDualityProposal)
    (dictionary : framework.EstablishedDualDictionary)
    (flow : data.EstablishedMassDeformationConsistency)
    (support : framework.massDeformationSupportsProposalAt
      data.parameters .oneFlavorMagneticFlow)
    (notProof : ¬framework.massDeformationProvesDualityAt
      data.parameters .oneFlavorMagneticFlow)
    (theoryElectric : framework.theoryUsesDescription
      .n1SupersymmetricQCD .electric data.parameters)
    (theoryMagnetic : framework.theoryUsesDescription
      .n1SupersymmetricQCD .magnetic data.parameters)
    (worldElectric : framework.descriptionRepresentsWorld
      .electric .selectedInfraredSector data.parameters)
    (worldMagnetic : framework.descriptionRepresentsWorld
      .magnetic .selectedInfraredSector data.parameters)
    (theoryTransfer :
      ∀ claim,
        (framework.toMagneticMassDeformationContext data
          |>.SharedClaimHoldsAt
            (framework.sharedMagneticMassDeformationModel data) claim) ->
          claims.theoryClaim .n1SupersymmetricQCD
            (framework.sharedMagneticMassDeformationModel data) claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMagneticMassDeformationContext data
          |>.SharedClaimHoldsAt
            (framework.sharedMagneticMassDeformationModel data) claim) ->
          claims.physicalClaim .selectedInfraredSector
            (framework.sharedMagneticMassDeformationModel data) claim) :
    framework.toMagneticMassDeformationContext data
      |>.TheoryModelGroundedMagneticMassDeformationAt
        (framework.toMagneticMassDeformationInterpretation claims)
          .n1SupersymmetricQCD .selectedInfraredSector
            (framework.sharedMagneticMassDeformationModel data) := by
  apply framework.toMagneticMassDeformationContext data
    |>.established_result_and_grounding_establish_grounded_result
      (framework.toMagneticMassDeformationInterpretation claims)
  · exact framework.one_flavor_mass_flow_realizes_shared_consistency
      data coherence proposal dictionary flow support notProof
  · exact
      framework.magnetic_mass_deformation_model_inputs_establish_grounding
        data claims theoryElectric theoryMagnetic worldElectric worldMagnetic
          theoryTransfer worldTransfer

theorem grounded_mass_flow_transfers_every_shared_claim
    (data : MassDeformationData FieldValue)
    (claims : MassFlowClaimInterpretation FieldValue)
    (grounded :
      framework.toMagneticMassDeformationContext data
        |>.TheoryModelGroundedMagneticMassDeformationAt
          (framework.toMagneticMassDeformationInterpretation claims)
            .n1SupersymmetricQCD .selectedInfraredSector
              (framework.sharedMagneticMassDeformationModel data)) :
    ∀ claim,
      (framework.toMagneticMassDeformationContext data
        |>.toTheoryModelContext
          (framework.toMagneticMassDeformationInterpretation claims)
        |>.theoryEntails
          (MagneticMassDeformationContext.massDeformationTheoryAt
            Theory.n1SupersymmetricQCD
              (framework.sharedMagneticMassDeformationModel data))
          claim ()) ∧
        (framework.toMagneticMassDeformationContext data
          |>.toTheoryModelContext
            (framework.toMagneticMassDeformationInterpretation claims)
          |>.trueIn
            (MagneticMassDeformationContext.massDeformationWorldAt
              World.selectedInfraredSector
                (framework.sharedMagneticMassDeformationModel data))
            claim ()) :=
  framework.toMagneticMassDeformationContext data
    |>.grounded_result_transfers_all_claims_to_theory_and_world
      (framework.toMagneticMassDeformationInterpretation claims) grounded

def QualifiedDualityAssessment
    (mesonDimension : Rat)
    (dualOfDual : DualOfDualData FieldValue)
    (massDeformation : MassDeformationData FieldValue) : Prop :=
  framework.SeibergDualityProposal ∧
    framework.EstablishedDualDictionary ∧
      framework.EstablishedAnomalyMatching ∧
        framework.EstablishedConformalWindowConstraint mesonDimension ∧
          dualOfDual.parameters = framework.parameters ∧
            dualOfDual.EstablishedDualOfDualConsistency ∧
              massDeformation.parameters = framework.parameters ∧
                massDeformation.EstablishedMassDeformationConsistency ∧
                  framework.ExceptionalBoundaryInstantonResult ∧
                    framework.fixedPointClaimNotProved
                      framework.parameters ∧
                      framework.dualityProposalNotProved
                        framework.parameters

def TheoryModelGroundedQualifiedDualityAssessment
    (mesonDimension : Rat)
    (dualOfDual : DualOfDualData FieldValue)
    (massDeformation : MassDeformationData FieldValue) : Prop :=
  framework.QualifiedDualityAssessment
      mesonDimension dualOfDual massDeformation ∧
    framework.TheoryModelGrounding

theorem independent_checks_support_qualified_duality_assessment
    {mesonDimension : Rat}
    {dualOfDual : DualOfDualData FieldValue}
    {massDeformation : MassDeformationData FieldValue}
    (proposal :
      framework.interpretationContext.physicallyEquivalent
        .electric .magnetic framework.parameters)
    (dictionary : framework.EstablishedDualDictionary)
    (anomalies : framework.EstablishedAnomalyMatching)
    (window :
      framework.EstablishedConformalWindowConstraint mesonDimension)
    (dualParameters :
      dualOfDual.parameters = framework.parameters)
    (involution : dualOfDual.EstablishedDualOfDualConsistency)
    (massParameters :
      massDeformation.parameters = framework.parameters)
    (massFlow : massDeformation.EstablishedMassDeformationConsistency)
    (exceptionalBoundaryResult :
      framework.ExceptionalBoundaryInstantonResult)
    (fixedPointOpen :
      framework.fixedPointClaimNotProved framework.parameters)
    (dualityOpen :
      framework.dualityProposalNotProved framework.parameters) :
    framework.QualifiedDualityAssessment
      mesonDimension dualOfDual massDeformation := by
  have realizedProposal :=
    framework
      |>.representation_equivalence_realizes_seiberg_duality_proposal
        proposal
  exact
    ⟨realizedProposal, dictionary, anomalies, window,
      dualParameters, involution, massParameters, massFlow,
      exceptionalBoundaryResult, fixedPointOpen, dualityOpen⟩

theorem qualified_assessment_and_grounding_establish_grounded_assessment
    {mesonDimension : Rat}
    {dualOfDual : DualOfDualData FieldValue}
    {massDeformation : MassDeformationData FieldValue}
    (assessment :
      framework.QualifiedDualityAssessment
        mesonDimension dualOfDual massDeformation)
    (grounding : framework.TheoryModelGrounding) :
    framework.TheoryModelGroundedQualifiedDualityAssessment
      mesonDimension dualOfDual massDeformation :=
  ⟨assessment, grounding⟩

namespace Countermodels

/-
The original SU(N_c) argument keeps its proposed operator dictionary, six
continuous anomalies, conditional meson-unitarity bound, dual-of-dual
F-terms, fundamental one-color mass flow, separate broken-SU(2) instanton
route, duality proposal, and theory/world grounding logically distinct. The
readout makes those distinctions value-bearing rather than proposition names.
-/
structure ReducedSeibergDualityReadout where
  colorsValue : Nat
  flavorsValue : Nat
  magneticColorsValue : Nat
  secondDualColorsValue : Nat
  electricQuarkBaryonValue : Rat
  electricQuarkRValue : Rat
  magneticQuarkBaryonValue : Rat
  magneticQuarkRValue : Rat
  mesonBaryonValue : Rat
  mesonRValue : Rat
  baryonBaryonValue : Rat
  baryonRValue : Rat
  superpotentialBaryonValue : Rat
  superpotentialRValue : Rat
  operatorDictionaryResidualValue : Rat
  electricFlavorCubedAnomalyValue : Rat
  magneticFlavorCubedAnomalyValue : Rat
  electricFlavorSquaredRAnomalyValue : Rat
  magneticFlavorSquaredRAnomalyValue : Rat
  electricFlavorSquaredBaryonAnomalyValue : Rat
  magneticFlavorSquaredBaryonAnomalyValue : Rat
  electricRLinearAnomalyValue : Rat
  magneticRLinearAnomalyValue : Rat
  electricRCubedAnomalyValue : Rat
  magneticRCubedAnomalyValue : Rat
  electricBaryonSquaredRAnomalyValue : Rat
  magneticBaryonSquaredRAnomalyValue : Rat
  anomalyMatchingResidualValue : Rat
  mesonDimensionValue : Rat
  fixedPointInputCountValue : Nat
  fixedPointEstablishmentResidualValue : Rat
  electricCompositeMesonValue : Rat
  firstMagneticMesonValue : Rat
  secondMagneticMesonValue : Rat
  secondDualSuperpotentialValue : Rat
  dualRankInvolutionResidualValue : Rat
  oneFlavorMassValue : Rat
  lastFlavorCondensateValue : Rat
  lightLastFTermValue : Rat
  lastLightFTermValue : Rat
  heavyLastMesonValue : Rat
  heavyLightLastMesonValue : Rat
  heavyLastLightMesonValue : Rat
  higgsedColorDropValue : Nat
  reducedFlavorCountValue : Nat
  higgsedMagneticRankValue : Nat
  lowEnergySuperpotentialValue : Rat
  massFlowResidualValue : Rat
  exceptionalInstantonReadout : ExceptionalInstantonFormulaReadout
  exceptionalFormulaResidualValue : Rat
  electricDescriptionValidCountValue : Nat
  magneticDescriptionValidCountValue : Nat
  physicalEquivalenceResidualValue : Rat
  dualityProofResidualValue : Rat
  electricTheoryUseCountValue : Nat
  magneticTheoryUseCountValue : Nat
  electricWorldRepresentationResidualValue : Rat
  magneticWorldRepresentationResidualValue : Rat

def HasOperatorDictionaryAt
    (readout : ReducedSeibergDualityReadout) : Prop :=
  0 < readout.colorsValue ∧
    readout.colorsValue + 2 ≤ readout.flavorsValue ∧
      readout.magneticColorsValue =
        readout.flavorsValue - readout.colorsValue ∧
        readout.electricQuarkBaryonValue = 1 ∧
          readout.electricQuarkRValue =
            ((readout.flavorsValue : Rat) - readout.colorsValue) /
              readout.flavorsValue ∧
            readout.magneticQuarkBaryonValue =
              (readout.colorsValue : Rat) /
                ((readout.flavorsValue : Rat) - readout.colorsValue) ∧
              readout.magneticQuarkRValue =
                (readout.colorsValue : Rat) / readout.flavorsValue ∧
                readout.mesonBaryonValue = 0 ∧
                  readout.mesonRValue =
                    2 * ((readout.flavorsValue : Rat) -
                      readout.colorsValue) / readout.flavorsValue ∧
                    readout.baryonBaryonValue = readout.colorsValue ∧
                      readout.baryonRValue =
                        (readout.colorsValue : Rat) *
                          ((readout.flavorsValue : Rat) -
                            readout.colorsValue) / readout.flavorsValue ∧
                        readout.superpotentialBaryonValue = 0 ∧
                          readout.superpotentialRValue = 2 ∧
                            readout.operatorDictionaryResidualValue = 0

def HasAnomalyMatchingAt
    (readout : ReducedSeibergDualityReadout) : Prop :=
  0 < readout.flavorsValue ∧
    readout.electricFlavorCubedAnomalyValue = readout.colorsValue ∧
      readout.electricFlavorSquaredRAnomalyValue =
        -(readout.colorsValue : Rat) ^ 2 / readout.flavorsValue ∧
        readout.electricFlavorSquaredBaryonAnomalyValue =
          readout.colorsValue ∧
          readout.electricRLinearAnomalyValue =
            -(readout.colorsValue : Rat) ^ 2 - 1 ∧
            readout.electricRCubedAnomalyValue =
              (readout.colorsValue : Rat) ^ 2 - 1 -
                2 * (readout.colorsValue : Rat) ^ 4 /
                  (readout.flavorsValue : Rat) ^ 2 ∧
              readout.electricBaryonSquaredRAnomalyValue =
                -2 * (readout.colorsValue : Rat) ^ 2 ∧
                readout.magneticFlavorCubedAnomalyValue =
                  readout.electricFlavorCubedAnomalyValue ∧
                  readout.magneticFlavorSquaredRAnomalyValue =
                    readout.electricFlavorSquaredRAnomalyValue ∧
                    readout.magneticFlavorSquaredBaryonAnomalyValue =
                      readout.electricFlavorSquaredBaryonAnomalyValue ∧
                      readout.magneticRLinearAnomalyValue =
                        readout.electricRLinearAnomalyValue ∧
                        readout.magneticRCubedAnomalyValue =
                          readout.electricRCubedAnomalyValue ∧
                          readout.magneticBaryonSquaredRAnomalyValue =
                            readout.electricBaryonSquaredRAnomalyValue ∧
                            readout.anomalyMatchingResidualValue = 0

def HasUnitarityCompatibilityAt
    (readout : ReducedSeibergDualityReadout) : Prop :=
  0 < readout.flavorsValue ∧
    readout.mesonDimensionValue =
      3 * ((readout.flavorsValue : Rat) - readout.colorsValue) /
        readout.flavorsValue ∧
      1 ≤ readout.mesonDimensionValue ∧
        3 * readout.colorsValue ≤ 2 * readout.flavorsValue ∧
          readout.fixedPointInputCountValue = 1

def HasEstablishedFixedPointAt
    (readout : ReducedSeibergDualityReadout) : Prop :=
  readout.fixedPointEstablishmentResidualValue = 0

def HasDualRankInvolutionAt
    (readout : ReducedSeibergDualityReadout) : Prop :=
  readout.magneticColorsValue =
      readout.flavorsValue - readout.colorsValue ∧
    readout.secondDualColorsValue =
      readout.flavorsValue - readout.magneticColorsValue ∧
      readout.secondDualColorsValue = readout.colorsValue ∧
        readout.firstMagneticMesonValue =
          readout.electricCompositeMesonValue ∧
          readout.secondMagneticMesonValue = 0 ∧
            readout.secondDualSuperpotentialValue =
              (readout.firstMagneticMesonValue -
                readout.electricCompositeMesonValue) *
                  readout.secondMagneticMesonValue ∧
              readout.dualRankInvolutionResidualValue = 0

def HasMassDeformationConsistencyAt
    (readout : ReducedSeibergDualityReadout) : Prop :=
  HasOperatorDictionaryAt readout ∧
    readout.oneFlavorMassValue ≠ 0 ∧
      readout.lastFlavorCondensateValue = -readout.oneFlavorMassValue ∧
        readout.lightLastFTermValue = 0 ∧
          readout.lastLightFTermValue = 0 ∧
            readout.heavyLastMesonValue = 0 ∧
              readout.heavyLightLastMesonValue = 0 ∧
                readout.heavyLastLightMesonValue = 0 ∧
                  readout.higgsedColorDropValue = 1 ∧
                    readout.reducedFlavorCountValue =
                      readout.flavorsValue - 1 ∧
                      readout.higgsedMagneticRankValue =
                        readout.magneticColorsValue -
                          readout.higgsedColorDropValue ∧
                        readout.higgsedMagneticRankValue =
                          readout.reducedFlavorCountValue -
                            readout.colorsValue ∧
                          readout.massFlowResidualValue = 0

def HasExceptionalInstantonResultAt
    (readout : ReducedSeibergDualityReadout) : Prop :=
  readout.exceptionalInstantonReadout.SourceFormulaAt ∧
    readout.exceptionalFormulaResidualValue = 0

def HasDualityProposalAt
    (readout : ReducedSeibergDualityReadout) : Prop :=
  readout.electricDescriptionValidCountValue = 1 ∧
    readout.magneticDescriptionValidCountValue = 1 ∧
      readout.physicalEquivalenceResidualValue = 0

def HasProvedDualityAt
    (readout : ReducedSeibergDualityReadout) : Prop :=
  readout.physicalEquivalenceResidualValue = 0 ∧
    readout.dualityProofResidualValue = 0

def HasCompletedAssessmentAt
    (readout : ReducedSeibergDualityReadout) : Prop :=
  HasDualityProposalAt readout ∧
    HasOperatorDictionaryAt readout ∧
      HasAnomalyMatchingAt readout ∧
        HasUnitarityCompatibilityAt readout ∧
          HasDualRankInvolutionAt readout ∧
            HasMassDeformationConsistencyAt readout ∧
              HasExceptionalInstantonResultAt readout

def HasTheoryModelGroundingAt
    (readout : ReducedSeibergDualityReadout) : Prop :=
  0 < readout.electricTheoryUseCountValue ∧
    0 < readout.magneticTheoryUseCountValue ∧
      readout.electricWorldRepresentationResidualValue = 0 ∧
        readout.magneticWorldRepresentationResidualValue = 0

def completeReducedSeibergDualityReadout : ReducedSeibergDualityReadout where
  colorsValue := 3
  flavorsValue := 6
  magneticColorsValue := 3
  secondDualColorsValue := 3
  electricQuarkBaryonValue := 1
  electricQuarkRValue := 1 / 2
  magneticQuarkBaryonValue := 1
  magneticQuarkRValue := 1 / 2
  mesonBaryonValue := 0
  mesonRValue := 1
  baryonBaryonValue := 3
  baryonRValue := 3 / 2
  superpotentialBaryonValue := 0
  superpotentialRValue := 2
  operatorDictionaryResidualValue := 0
  electricFlavorCubedAnomalyValue := 3
  magneticFlavorCubedAnomalyValue := 3
  electricFlavorSquaredRAnomalyValue := -(3 / 2)
  magneticFlavorSquaredRAnomalyValue := -(3 / 2)
  electricFlavorSquaredBaryonAnomalyValue := 3
  magneticFlavorSquaredBaryonAnomalyValue := 3
  electricRLinearAnomalyValue := -10
  magneticRLinearAnomalyValue := -10
  electricRCubedAnomalyValue := 7 / 2
  magneticRCubedAnomalyValue := 7 / 2
  electricBaryonSquaredRAnomalyValue := -18
  magneticBaryonSquaredRAnomalyValue := -18
  anomalyMatchingResidualValue := 0
  mesonDimensionValue := 3 / 2
  fixedPointInputCountValue := 1
  fixedPointEstablishmentResidualValue := 1
  electricCompositeMesonValue := 4
  firstMagneticMesonValue := 4
  secondMagneticMesonValue := 0
  secondDualSuperpotentialValue := 0
  dualRankInvolutionResidualValue := 0
  oneFlavorMassValue := 1
  lastFlavorCondensateValue := -1
  lightLastFTermValue := 0
  lastLightFTermValue := 0
  heavyLastMesonValue := 0
  heavyLightLastMesonValue := 0
  heavyLastLightMesonValue := 0
  higgsedColorDropValue := 1
  reducedFlavorCountValue := 5
  higgsedMagneticRankValue := 2
  lowEnergySuperpotentialValue := 0
  massFlowResidualValue := 0
  exceptionalInstantonReadout :=
    { parameters := { colors := 3, flavors := 5 }
      magneticRankBeforeHiggsing := 2
      magneticRankAfterHiggsing := 0
      massValue := 1
      ultravioletScaleValue := 1
      generatedDeterminantCoefficientValue := -1
      lowEnergyScalePowerValue := 1
      matchedDeterminantCoefficientValue := -1 }
  exceptionalFormulaResidualValue := 0
  electricDescriptionValidCountValue := 1
  magneticDescriptionValidCountValue := 1
  physicalEquivalenceResidualValue := 0
  dualityProofResidualValue := 1
  electricTheoryUseCountValue := 1
  magneticTheoryUseCountValue := 1
  electricWorldRepresentationResidualValue := 0
  magneticWorldRepresentationResidualValue := 1

theorem complete_reduced_seiberg_duality_readout_realizes_source_boundaries :
    HasOperatorDictionaryAt completeReducedSeibergDualityReadout ∧
      HasAnomalyMatchingAt completeReducedSeibergDualityReadout ∧
        HasUnitarityCompatibilityAt completeReducedSeibergDualityReadout ∧
          HasDualRankInvolutionAt completeReducedSeibergDualityReadout ∧
            HasMassDeformationConsistencyAt
                completeReducedSeibergDualityReadout ∧
              HasExceptionalInstantonResultAt
                  completeReducedSeibergDualityReadout ∧
                HasDualityProposalAt completeReducedSeibergDualityReadout ∧
                  HasCompletedAssessmentAt
                    completeReducedSeibergDualityReadout := by
  norm_num [HasOperatorDictionaryAt, HasAnomalyMatchingAt,
    HasUnitarityCompatibilityAt, HasDualRankInvolutionAt,
    HasMassDeformationConsistencyAt, HasExceptionalInstantonResultAt,
    ExceptionalInstantonFormulaReadout.SourceFormulaAt,
    SQCDParameters.magneticColors, HasDualityProposalAt,
    HasCompletedAssessmentAt, completeReducedSeibergDualityReadout]

theorem anomaly_matching_does_not_prove_duality :
    HasAnomalyMatchingAt completeReducedSeibergDualityReadout ∧
      ¬HasProvedDualityAt completeReducedSeibergDualityReadout := by
  norm_num [HasAnomalyMatchingAt, HasProvedDualityAt,
    completeReducedSeibergDualityReadout]

def involutionWithoutOperatorDictionary : ReducedSeibergDualityReadout :=
  { completeReducedSeibergDualityReadout with
      operatorDictionaryResidualValue := 1 }

theorem dual_rank_involution_does_not_supply_operator_dictionary :
    HasDualRankInvolutionAt involutionWithoutOperatorDictionary ∧
      ¬HasOperatorDictionaryAt involutionWithoutOperatorDictionary := by
  norm_num [HasDualRankInvolutionAt, HasOperatorDictionaryAt,
    involutionWithoutOperatorDictionary,
    completeReducedSeibergDualityReadout]

theorem mass_deformation_consistency_does_not_prove_exact_duality :
    HasMassDeformationConsistencyAt
        completeReducedSeibergDualityReadout ∧
      ¬HasProvedDualityAt completeReducedSeibergDualityReadout := by
  norm_num [HasMassDeformationConsistencyAt, HasOperatorDictionaryAt,
    HasProvedDualityAt, completeReducedSeibergDualityReadout]

theorem unitarity_compatibility_does_not_establish_fixed_point :
    HasUnitarityCompatibilityAt completeReducedSeibergDualityReadout ∧
      ¬HasEstablishedFixedPointAt
          completeReducedSeibergDualityReadout := by
  norm_num [HasUnitarityCompatibilityAt, HasEstablishedFixedPointAt,
    completeReducedSeibergDualityReadout]

def proposalWithoutAnomalyCalculation : ReducedSeibergDualityReadout :=
  { completeReducedSeibergDualityReadout with
      magneticRCubedAnomalyValue := 0
      anomalyMatchingResidualValue := 1 }

theorem duality_proposal_does_not_perform_consistency_calculations :
    HasDualityProposalAt proposalWithoutAnomalyCalculation ∧
      ¬HasAnomalyMatchingAt proposalWithoutAnomalyCalculation := by
  norm_num [HasDualityProposalAt, HasAnomalyMatchingAt,
    proposalWithoutAnomalyCalculation,
    completeReducedSeibergDualityReadout]

theorem completed_assessment_does_not_supply_theory_model_grounding :
    HasCompletedAssessmentAt completeReducedSeibergDualityReadout ∧
      ¬HasTheoryModelGroundingAt
          completeReducedSeibergDualityReadout := by
  norm_num [HasCompletedAssessmentAt, HasDualityProposalAt,
    HasOperatorDictionaryAt, HasAnomalyMatchingAt,
    HasUnitarityCompatibilityAt, HasDualRankInvolutionAt,
    HasMassDeformationConsistencyAt, HasExceptionalInstantonResultAt,
    ExceptionalInstantonFormulaReadout.SourceFormulaAt,
    SQCDParameters.magneticColors, HasTheoryModelGroundingAt,
    completeReducedSeibergDualityReadout]

def genericMassFlowWithoutExceptionalInstanton :
    ReducedSeibergDualityReadout :=
  { completeReducedSeibergDualityReadout with
      exceptionalFormulaResidualValue := 1 }

theorem one_flavor_mass_test_does_not_cover_exceptional_boundary_case :
    HasMassDeformationConsistencyAt
        genericMassFlowWithoutExceptionalInstanton ∧
      ¬HasExceptionalInstantonResultAt
          genericMassFlowWithoutExceptionalInstanton := by
  norm_num [HasMassDeformationConsistencyAt, HasOperatorDictionaryAt,
    HasExceptionalInstantonResultAt,
    ExceptionalInstantonFormulaReadout.SourceFormulaAt,
    SQCDParameters.magneticColors,
    genericMassFlowWithoutExceptionalInstanton,
    completeReducedSeibergDualityReadout]

end Countermodels

end Framework

end PhysicsLogic.Papers.SeibergDuality1994
