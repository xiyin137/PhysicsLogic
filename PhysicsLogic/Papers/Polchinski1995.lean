import PhysicsLogic.Framework.Charge
import PhysicsLogic.Framework.QuantizedBraneRRFluxCharge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Polchinski's D-Brane Charge Paper

This module parses Joseph Polchinski's *Dirichlet-Branes and Ramond-Ramond
Charges*, arXiv:hep-th/9510017v3 and Physical Review Letters 75 (1995),
4724-4727.

World-sheet spectrum calculations, boundary-state calculations, annulus
factorization, form-field exchange, and duality normalizations remain explicit
proposition-valued inputs. Lean checks the deductions from mixed boundary
conditions to dynamical BPS branes, Ramond-Ramond source couplings, minimal
Dirac pairing, qualified intrinsic-source evidence, orientifold charge
cancellation, and the top-form cosmological contribution.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.Polchinski1995

open PhysicsLogic.Framework

inductive TypeIITheory where
  | iia
  | iib
deriving DecidableEq, Repr

structure DBraneCarrier where
  theory : TypeIITheory
  spatialDimension : Int
deriving DecidableEq, Repr

structure RRChargeData where
  potentialRank : Int
  sourceStrength : Real
  kineticNormalization : Real

/-- The electric-magnetic brane pair used in the Dirac argument. -/
structure RRDiracSourcePair where
  electricSource : DBraneCarrier
  magneticDualSource : DBraneCarrier
deriving DecidableEq, Repr

/-- Degree of the RR field strength sourced by the electric brane. -/
structure RRFieldStrengthSelection where
  degree : Int
deriving DecidableEq, Repr

/-- Dimension of the sphere linking the electric brane source. -/
structure RRLinkingSphereSelection where
  dimension : Int
deriving DecidableEq, Repr

/--
Author TeX lines 255-299, equations (14)-(15), for the generalized
Ramond-Ramond Dirac argument. The sphere integrals are selected physical
values rather than hidden proofs of differential-form integration. Equation
(14) retains both the source-flux normalization and the equality between the
linking-sphere flux and the small-sphere potential holonomy. Equation (15)
retains the separate invisibility condition for the magnetic brane.
-/
structure DiracFluxFormulaReadout where
  electricSourceStrengthValue : Real
  magneticSourceStrengthValue : Real
  kineticNormalizationValue : Real
  linkingFluxValue : Real
  dualFieldLinkingSphereIntegralValue : Real
  dualPotentialDiracStringSphereIntegralValue : Real
  diracQuantumValue : Int

namespace DiracFluxFormulaReadout

def FormulaDomainAt (readout : DiracFluxFormulaReadout) : Prop :=
  0 < readout.kineticNormalizationValue

/--
Author TeX lines 279-288, equation (14):
`Phi = mu_p / alpha_p = integral_(S_(8-p)) *F_(p+2)
  = integral_(S_(7-p)) A_(7-p)`.
-/
def EquationFourteenFluxAt (readout : DiracFluxFormulaReadout) : Prop :=
  readout.linkingFluxValue =
      readout.electricSourceStrengthValue /
        readout.kineticNormalizationValue ∧
    readout.linkingFluxValue =
        readout.dualFieldLinkingSphereIntegralValue ∧
      readout.dualFieldLinkingSphereIntegralValue =
        readout.dualPotentialDiracStringSphereIntegralValue

/--
Author TeX lines 289-290, the Dirac-string invisibility condition used
immediately before equation (15):
`mu_(6-p) Phi = 2 pi n`.
-/
def DiracStringInvisibilityRelationAt
    (readout : DiracFluxFormulaReadout) : Prop :=
  readout.magneticSourceStrengthValue * readout.linkingFluxValue =
    2 * Real.pi * (readout.diracQuantumValue : Real)

/--
Equation (15) after using equation (14):
`mu_p mu_(6-p) / alpha_p = 2 pi n`.
-/
def EquationFifteenDiracPairingAt
    (readout : DiracFluxFormulaReadout) : Prop :=
  readout.electricSourceStrengthValue *
        readout.magneticSourceStrengthValue /
      readout.kineticNormalizationValue =
    2 * Real.pi * (readout.diracQuantumValue : Real)

def SourceFormulaAt (readout : DiracFluxFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationFourteenFluxAt ∧
      readout.DiracStringInvisibilityRelationAt

theorem equation_fourteen_and_invisibility_imply_equation_fifteen
    (readout : DiracFluxFormulaReadout)
    (equationFourteen : readout.EquationFourteenFluxAt)
    (invisibility : readout.DiracStringInvisibilityRelationAt) :
    readout.EquationFifteenDiracPairingAt := by
  calc
    readout.electricSourceStrengthValue *
          readout.magneticSourceStrengthValue /
        readout.kineticNormalizationValue =
        readout.magneticSourceStrengthValue *
          (readout.electricSourceStrengthValue /
            readout.kineticNormalizationValue) := by ring
    _ = readout.magneticSourceStrengthValue * readout.linkingFluxValue := by
      rw [← equationFourteen.1]
    _ = 2 * Real.pi * (readout.diracQuantumValue : Real) :=
      invisibility

theorem equation_fifteen_with_minimal_quantum_has_one_dirac_unit
    (readout : DiracFluxFormulaReadout)
    (pairing : readout.EquationFifteenDiracPairingAt)
    (minimum : readout.diracQuantumValue = 1) :
    readout.electricSourceStrengthValue *
          readout.magneticSourceStrengthValue /
        readout.kineticNormalizationValue =
      2 * Real.pi := by
  calc
    readout.electricSourceStrengthValue *
          readout.magneticSourceStrengthValue /
        readout.kineticNormalizationValue =
        2 * Real.pi * (readout.diracQuantumValue : Real) :=
      pairing
    _ = 2 * Real.pi := by rw [minimum]; norm_num

namespace Countermodels

def NamedDiracPairingCalculationAt
    (readout : DiracFluxFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedDiracPairingCalculation : DiracFluxFormulaReadout where
  electricSourceStrengthValue := 1
  magneticSourceStrengthValue := 1
  kineticNormalizationValue := 1
  linkingFluxValue := 0
  dualFieldLinkingSphereIntegralValue := 0
  dualPotentialDiracStringSphereIntegralValue := 0
  diracQuantumValue := 1

theorem named_dirac_pairing_calculation_does_not_supply_flux_source_formula :
    NamedDiracPairingCalculationAt wrongNamedDiracPairingCalculation ∧
      ¬wrongNamedDiracPairingCalculation.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedDiracPairingCalculationAt, FormulaDomainAt,
      wrongNamedDiracPairingCalculation]
  intro source
  have fluxSource := source.2.1.1
  norm_num [wrongNamedDiracPairingCalculation] at fluxSource

end Countermodels

end DiracFluxFormulaReadout

/--
Author TeX lines 387-414, equations (19)-(20), after factoring out the common
Euclidean `i integral A_10`. The readout keeps the D9 and crosscap
source coefficients as values before the zero-source field equation fixes the
brane count.
-/
structure D9TadpoleFormulaReadout where
  d9BraneCountValue : Int
  d9SourceUnitValue : Real
  unorientifoldedTenFormSourceCoefficientValue : Real
  orientifoldedTenFormSourceCoefficientValue : Real

namespace D9TadpoleFormulaReadout

/-- The D9 source unit is nonzero in the selected charge convention. -/
def FormulaDomainAt (readout : D9TadpoleFormulaReadout) : Prop :=
  readout.d9SourceUnitValue ≠ 0

/--
Author TeX lines 397-400, equation (19), after factoring out `i integral A_10`:
the D9 stack contributes `n mu_9`.
-/
def EquationNineteenD9SourceAt
    (readout : D9TadpoleFormulaReadout) : Prop :=
  readout.unorientifoldedTenFormSourceCoefficientValue =
    (readout.d9BraneCountValue : Real) * readout.d9SourceUnitValue

/--
Author TeX lines 405-409, equation (20), after factoring out
`i integral A_10`: the crosscap shifts the source to
`(n - 32) mu_9`.
-/
def EquationTwentyCrosscapSourceAt
    (readout : D9TadpoleFormulaReadout) : Prop :=
  readout.orientifoldedTenFormSourceCoefficientValue =
    ((readout.d9BraneCountValue - 32 : Int) : Real) *
      readout.d9SourceUnitValue

/-- The ten-form field equation requires the selected net source to vanish. -/
def ZeroNetSourceAt (readout : D9TadpoleFormulaReadout) : Prop :=
  readout.orientifoldedTenFormSourceCoefficientValue = 0

def SourceFormulaAt (readout : D9TadpoleFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationNineteenD9SourceAt /\
      readout.EquationTwentyCrosscapSourceAt /\
        readout.ZeroNetSourceAt

/--
The printed crosscap source and the zero-source field equation force the
selected D9 count to be 32 when the source unit is nonzero.
-/
theorem zero_orientifolded_source_forces_thirty_two_d9_branes
    (readout : D9TadpoleFormulaReadout)
    (source : readout.SourceFormulaAt) :
    readout.d9BraneCountValue = 32 := by
  rcases source with
    ⟨sourceUnitNonzero, _equationNineteen, equationTwenty, zeroSource⟩
  have productZero :
      ((readout.d9BraneCountValue - 32 : Int) : Real) *
          readout.d9SourceUnitValue =
        0 := by
    rw [← equationTwenty]
    exact zeroSource
  rcases mul_eq_zero.mp productZero with countZero | sourceUnitZero
  · have countZeroInt : readout.d9BraneCountValue - 32 = 0 := by
      exact_mod_cast countZero
    exact sub_eq_zero.mp countZeroInt
  · exact (sourceUnitNonzero sourceUnitZero).elim

namespace Countermodels

def NamedD9TadpoleCalculationAt
    (readout : D9TadpoleFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedD9TadpoleCalculation : D9TadpoleFormulaReadout where
  d9BraneCountValue := 31
  d9SourceUnitValue := 1
  unorientifoldedTenFormSourceCoefficientValue := 31
  orientifoldedTenFormSourceCoefficientValue := -1

/--
A named D9 tadpole calculation can keep a nonzero source unit while failing
the required zero net source; the label does not supply equations (19)-(20).
-/
theorem named_d9_tadpole_calculation_does_not_supply_equations_nineteen_and_twenty :
    NamedD9TadpoleCalculationAt wrongNamedD9TadpoleCalculation /\
      wrongNamedD9TadpoleCalculation.FormulaDomainAt /\
        Not wrongNamedD9TadpoleCalculation.SourceFormulaAt := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [NamedD9TadpoleCalculationAt, FormulaDomainAt,
      wrongNamedD9TadpoleCalculation]
  · norm_num [FormulaDomainAt, wrongNamedD9TadpoleCalculation]
  · intro source
    have zeroSource := source.2.2.2
    norm_num [ZeroNetSourceAt, wrongNamedD9TadpoleCalculation] at zeroSource

end Countermodels

end D9TadpoleFormulaReadout

/--
Author TeX lines 416-426: the IIA nine-form route retains the ten-form
kinetic action, `d *F_10 = 0`, and the positive squared-field
cosmological contribution without importing a later massive-IIA theory.
-/
structure IIATopFormFormulaReadout where
  tenFormKineticActionValue : Real
  squaredTenFormIntegralValue : Real
  dualTenFormDerivativeValue : Real
  dualTenFormValue : Real
  positiveCosmologicalCoefficientValue : Real
  cosmologicalContributionValue : Real

namespace IIATopFormFormulaReadout

def FormulaDomainAt (readout : IIATopFormFormulaReadout) : Prop :=
  0 < readout.positiveCosmologicalCoefficientValue /\
    readout.dualTenFormValue ≠ 0

/-- Author TeX line 417: the selected kinetic action is the `F_10 *F_10` integral. -/
def TenFormKineticActionAt (readout : IIATopFormFormulaReadout) : Prop :=
  readout.tenFormKineticActionValue = readout.squaredTenFormIntegralValue

/-- Author TeX lines 417-418: `d *F_10 = 0`. -/
def TenFormFieldEquationAt (readout : IIATopFormFormulaReadout) : Prop :=
  readout.dualTenFormDerivativeValue = 0

/--
Author TeX lines 420-426: the selected cosmological contribution is positive
and proportional to the square of the constant dual ten-form value.
-/
def SquaredFieldCosmologicalContributionAt
    (readout : IIATopFormFormulaReadout) : Prop :=
  readout.cosmologicalContributionValue =
    readout.positiveCosmologicalCoefficientValue *
      readout.dualTenFormValue ^ 2

def SourceFormulaAt (readout : IIATopFormFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.TenFormKineticActionAt /\
      readout.TenFormFieldEquationAt /\
        readout.SquaredFieldCosmologicalContributionAt

/--
The selected nonzero constant dual field and positive proportionality factor
make the retained squared-field cosmological contribution positive.
-/
theorem source_formula_gives_positive_cosmological_contribution
    (readout : IIATopFormFormulaReadout)
    (source : readout.SourceFormulaAt) :
    0 < readout.cosmologicalContributionValue := by
  rcases source with
    ⟨domain, _kineticAction, _fieldEquation, contribution⟩
  rw [contribution]
  exact mul_pos domain.1 (sq_pos_of_ne_zero domain.2)

namespace Countermodels

def NamedIIATopFormCalculationAt
    (readout : IIATopFormFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedIIATopFormCalculation : IIATopFormFormulaReadout where
  tenFormKineticActionValue := 0
  squaredTenFormIntegralValue := 0
  dualTenFormDerivativeValue := 0
  dualTenFormValue := 1
  positiveCosmologicalCoefficientValue := 1
  cosmologicalContributionValue := 0

/--
A named constant top-form calculation can satisfy the nonzero-field domain
while failing the squared-field contribution formula.
-/
theorem named_iia_top_form_calculation_does_not_supply_squared_field_formula :
    NamedIIATopFormCalculationAt wrongNamedIIATopFormCalculation /\
      wrongNamedIIATopFormCalculation.FormulaDomainAt /\
        Not wrongNamedIIATopFormCalculation.SourceFormulaAt := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [NamedIIATopFormCalculationAt, FormulaDomainAt,
      wrongNamedIIATopFormCalculation]
  · norm_num [FormulaDomainAt, wrongNamedIIATopFormCalculation]
  · intro source
    have contribution := source.2.2.2
    norm_num [SquaredFieldCosmologicalContributionAt,
      wrongNamedIIATopFormCalculation] at contribution

end Countermodels

end IIATopFormFormulaReadout

/-- Polchinski's boundary-state, annulus, and minimal-Dirac-unit route. -/
inductive PolchinskiQuantizedRRFluxDerivation where
  | boundaryStateAnnulusFactorizationAndMinimalDiracPairing
deriving DecidableEq, Repr

inductive StringTheoryDescription where
  | perturbativeTypeII
  | nonperturbativeTypeII
deriving DecidableEq, Repr

inductive PhysicalWorld where
  | selectedDbraneSystem
deriving DecidableEq, Repr

/--
Paper-local physical vocabulary. Numerical quantities are data. Boundary
conditions, string calculations, duality requirements, source
interpretations, and unresolved questions are proposition-valued relations.
-/
structure PaperFramework where
  selectedBrane : DBraneCarrier
  magneticDualBrane : DBraneCarrier
  alphaPrime : Real
  stringCoupling : Real
  rrChargeAt : DBraneCarrier → RRChargeData
  diracQuantumAt : DBraneCarrier → DBraneCarrier → Int
  d9BraneCount : Int
  topFormMagnitude : Real
  linkingSphereFluxValueAt : DBraneCarrier → Real
  dualFieldLinkingSphereIntegralValueAt : DBraneCarrier → Real
  dualPotentialDiracStringSphereIntegralValueAt : DBraneCarrier → Real
  selectedDiracFluxFormulaReadout : DiracFluxFormulaReadout
  selectedD9TadpoleFormulaReadout : D9TadpoleFormulaReadout
  selectedIIATopFormFormulaReadout : IIATopFormFormulaReadout
  d9TadpoleFormulaRepresentsAt :
    D9TadpoleFormulaReadout → Int → TypeIITheory → Prop
  iiaTopFormFormulaRepresentsAt :
    IIATopFormFormulaReadout → TypeIITheory → Real → Prop

  selectedTypeIIBackground : TypeIITheory → Prop
  admissibleDbrane : DBraneCarrier → Prop
  mixedNeumannDirichletBoundaryConditions : DBraneCarrier → Prop
  endpointsConfinedToWorldvolume : DBraneCarrier → Prop
  onlyClosedStringsPropagateInBulk : DBraneCarrier → Prop
  openClosedProjectionConsistent : DBraneCarrier → Prop
  tDualOriginSupportsConsistency : DBraneCarrier → Prop
  parityAllowed : DBraneCarrier → Prop

  masslessOpenModesAreTransverseCollectiveCoordinates :
    DBraneCarrier → Prop
  diskTensionScalesAsInverseStringCoupling : DBraneCarrier → Prop
  boundaryReflectsRightSuperchargeToLeft : DBraneCarrier → Prop
  preservesHalfBulkSupersymmetry : DBraneCarrier → Prop
  isBPSState : DBraneCarrier → Prop

  boundaryStateSatisfiesMixedFermionGluing : DBraneCarrier → Prop
  boundaryStateGroundComponentCalculated : DBraneCarrier → Prop
  couplesToRRPotentialOfRank : DBraneCarrier → Int → Prop
  carriesRRCharge : DBraneCarrier → RRChargeData → Prop

  parallelSeparatedPairSelected :
    DBraneCarrier → DBraneCarrier → Prop
  stretchedStringMassShiftCalculated :
    DBraneCarrier → DBraneCarrier → Prop
  annulusOscillatorSumCalculated :
    DBraneCarrier → DBraneCarrier → Prop
  openClosedCylinderFactorizationValid :
    DBraneCarrier → DBraneCarrier → Prop
  supersymmetricOscillatorSumVanishes :
    DBraneCarrier → DBraneCarrier → Prop
  noNetForceBetweenParallelBPSBranes :
    DBraneCarrier → DBraneCarrier → Prop
  nsnsAndRRExchangeSeparated :
    DBraneCarrier → DBraneCarrier → Prop
  rrExchangeNormalizationCalculated : DBraneCarrier → Prop

  hodgeDualFieldStrengths :
    DBraneCarrier → DBraneCarrier → Prop
  dualKineticNormalizationsEqual :
    DBraneCarrier → DBraneCarrier → Prop
  diracStringInvisibleToDualBrane :
    DBraneCarrier → DBraneCarrier → Prop
  diracQuantizationCalculated :
    DBraneCarrier → DBraneCarrier → Prop
  minimalDiracQuantumEstablished :
    DBraneCarrier → DBraneCarrier → Prop

  dualityPredictsIndividualCharge : DBraneCarrier → Prop
  oneIndividualNormalizationComparisonAgrees : DBraneCarrier → Prop
  anotherIndividualNormalizationComparisonDisagrees : DBraneCarrier → Prop
  individualNormalizationDiscrepancyReconciled : DBraneCarrier → Prop
  expectedIndividualChargeMatchesDuality : DBraneCarrier → Prop

  strongEvidenceForIntrinsicRRSource : DBraneCarrier → Prop
  intrinsicRRSourceConjectured : DBraneCarrier → Prop
  intrinsicRRSourceEstablished : DBraneCarrier → Prop
  alternateBlackBraneRepresentationConjectured : DBraneCarrier → Prop

  rrSourceDimensionRequired : TypeIITheory → Int → Prop
  dbraneDimensionAvailable : TypeIITheory → Int → Prop
  electricOrMagneticRRSourceAt :
    TypeIITheory → Int → DBraneCarrier → Prop
  completeElectricMagneticRRSourceSet : TypeIITheory → Prop

  compactOrientifoldSelected : TypeIITheory → Prop
  orientifoldFixedPointsCarryRRSource : TypeIITheory → Prop
  uncanceledCompactRRSourceInconsistent : TypeIITheory → Prop
  sixteenDbranesScreenOrientifoldCharge : TypeIITheory → Prop
  smallRadiusLimitIsTypeI : TypeIITheory → Prop

  d9BranesCoupleToTenForm : Int → Prop
  orientifoldCrosscapCarriesMinusThirtyTwoUnits : TypeIITheory → Prop
  tenFormEquationRequiresZeroNetSource : TypeIITheory → Prop
  d9ChanPatonGaugeGroupIsSO32 : Int → Prop

  iiaNineFormPotentialPresent : TypeIITheory → Prop
  tenFormFieldEquationHolds : TypeIITheory → Prop
  dualTenFormFieldIsSpacetimeConstant : TypeIITheory → Prop
  tenFormHasNoNonzeroMomentumModes : TypeIITheory → Prop
  topFormGivesPositiveCosmologicalContribution :
    TypeIITheory → Real → Prop
  topFormMagnitudeUndetermined : TypeIITheory → Real → Prop
  topFormQuantizationEstablishedInStringUnits : TypeIITheory → Real → Prop
  fourDimensionalRRBackgroundPhysicsResolved :
    TypeIITheory → Real → Prop

namespace PaperFramework

variable (framework : PaperFramework)

def DbraneConstructionSetup : Prop :=
  framework.selectedTypeIIBackground framework.selectedBrane.theory ∧
    framework.mixedNeumannDirichletBoundaryConditions
        framework.selectedBrane ∧
      framework.endpointsConfinedToWorldvolume framework.selectedBrane ∧
        framework.onlyClosedStringsPropagateInBulk framework.selectedBrane ∧
          framework.openClosedProjectionConsistent framework.selectedBrane ∧
            framework.tDualOriginSupportsConsistency framework.selectedBrane ∧
              framework.parityAllowed framework.selectedBrane

/--
The mixed boundary conditions and their open/closed consistency identify an
admissible D-brane before either the BPS argument or the Ramond boundary-state
calculation is used.
-/
def DbraneConstructionCalculation : Prop :=
  framework.DbraneConstructionSetup →
    framework.admissibleDbrane framework.selectedBrane

def EstablishedDbraneConstruction : Prop :=
  framework.DbraneConstructionSetup ∧
    framework.admissibleDbrane framework.selectedBrane

theorem mixed_boundary_conditions_establish_admissible_dbrane
    (setup : framework.DbraneConstructionSetup)
    (calculation : framework.DbraneConstructionCalculation) :
    framework.EstablishedDbraneConstruction :=
  ⟨setup, calculation setup⟩

def DynamicalBPSCalculation : Prop :=
  framework.EstablishedDbraneConstruction →
    framework.masslessOpenModesAreTransverseCollectiveCoordinates
        framework.selectedBrane ∧
      framework.diskTensionScalesAsInverseStringCoupling
          framework.selectedBrane ∧
          framework.boundaryReflectsRightSuperchargeToLeft
            framework.selectedBrane ∧
          framework.preservesHalfBulkSupersymmetry framework.selectedBrane ∧
            framework.isBPSState framework.selectedBrane

def EstablishedDynamicalBPSBrane : Prop :=
  framework.EstablishedDbraneConstruction ∧
    framework.masslessOpenModesAreTransverseCollectiveCoordinates
        framework.selectedBrane ∧
      framework.diskTensionScalesAsInverseStringCoupling
          framework.selectedBrane ∧
          framework.boundaryReflectsRightSuperchargeToLeft
            framework.selectedBrane ∧
          framework.preservesHalfBulkSupersymmetry framework.selectedBrane ∧
            framework.isBPSState framework.selectedBrane

theorem mixed_boundary_conditions_and_spectrum_establish_dynamical_bps_brane
    (construction : framework.EstablishedDbraneConstruction)
    (calculation : framework.DynamicalBPSCalculation) :
    framework.EstablishedDynamicalBPSBrane := by
  have result := calculation construction
  exact
    ⟨construction, result.1, result.2.1, result.2.2.1,
      result.2.2.2.1, result.2.2.2.2⟩

theorem dynamical_bps_brane_retains_reflected_supercharge_route
    (brane : framework.EstablishedDynamicalBPSBrane) :
    framework.boundaryReflectsRightSuperchargeToLeft framework.selectedBrane ∧
      framework.preservesHalfBulkSupersymmetry framework.selectedBrane ∧
        framework.isBPSState framework.selectedBrane := by
  rcases brane with
    ⟨_construction, _modes, _tension, reflected, preserved, bps⟩
  exact ⟨reflected, preserved, bps⟩

private theorem established_dbrane_construction_is_admissible
    (construction : framework.EstablishedDbraneConstruction) :
    framework.admissibleDbrane framework.selectedBrane :=
  construction.2

def BoundaryStateSetup : Prop :=
  framework.boundaryStateSatisfiesMixedFermionGluing
    framework.selectedBrane

def BoundaryStateRRCalculation : Prop :=
  framework.EstablishedDbraneConstruction →
    framework.BoundaryStateSetup →
      framework.boundaryStateGroundComponentCalculated
          framework.selectedBrane ∧
        framework.couplesToRRPotentialOfRank framework.selectedBrane
          (framework.selectedBrane.spatialDimension + 1) ∧
          (framework.rrChargeAt framework.selectedBrane).potentialRank =
            framework.selectedBrane.spatialDimension + 1 ∧
            framework.carriesRRCharge framework.selectedBrane
              (framework.rrChargeAt framework.selectedBrane)

def EstablishedBoundaryStateRRSource : Prop :=
  framework.EstablishedDbraneConstruction ∧
    framework.BoundaryStateSetup ∧
      framework.boundaryStateGroundComponentCalculated
        framework.selectedBrane ∧
        framework.couplesToRRPotentialOfRank framework.selectedBrane
          (framework.selectedBrane.spatialDimension + 1) ∧
          (framework.rrChargeAt framework.selectedBrane).potentialRank =
            framework.selectedBrane.spatialDimension + 1 ∧
            framework.carriesRRCharge framework.selectedBrane
              (framework.rrChargeAt framework.selectedBrane)

theorem mixed_boundary_state_establishes_rr_source_coupling
    (construction : framework.EstablishedDbraneConstruction)
    (setup : framework.BoundaryStateSetup)
    (calculation : framework.BoundaryStateRRCalculation) :
    framework.EstablishedBoundaryStateRRSource := by
  have result := calculation construction setup
  exact
    ⟨construction, setup, result.1, result.2.1, result.2.2.1,
      result.2.2.2⟩

def rrChargeContext :
    ChargeAssignmentContext DBraneCarrier RRChargeData Unit :=
  ChargeAssignmentContext.ofFunction
    (fun carrier _ => framework.admissibleDbrane carrier)
    (fun carrier _ => framework.rrChargeAt carrier)
    framework.selectedBrane ()

def rrChargeInterpretation :
    ChargeInterpretation
      StringTheoryDescription PhysicalWorld
        DBraneCarrier RRChargeData Unit where
  theoryUsesChargeModel := fun theory model =>
    theory = .nonperturbativeTypeII ∧
      model.carrier = framework.selectedBrane ∧
        ∀ carrier,
          model.chargeAt carrier () = framework.rrChargeAt carrier
  chargeModelRepresentsWorld := fun model world _ =>
    world = .selectedDbraneSystem ∧
      model.carrier = framework.selectedBrane
  theoryCarriesCharge := fun theory model charge _ =>
    theory = .nonperturbativeTypeII ∧
      model.carrier = framework.selectedBrane ∧
        framework.admissibleDbrane model.carrier ∧
          model.chargeAt model.carrier () = charge ∧
            framework.carriesRRCharge model.carrier charge
  physicalCarriesCharge := fun world model charge _ =>
    world = .selectedDbraneSystem ∧
      model.carrier = framework.selectedBrane ∧
        framework.admissibleDbrane model.carrier ∧
          model.chargeAt model.carrier () = charge ∧
            framework.carriesRRCharge model.carrier charge
  theoryAssignmentClaim := fun theory model claim _regime =>
    theory = .nonperturbativeTypeII ∧
      model.carrier = framework.selectedBrane ∧
        framework.rrChargeContext.ClaimHoldsAt model claim
  physicalAssignmentClaim := fun world model claim _regime =>
    world = .selectedDbraneSystem ∧
      model.carrier = framework.selectedBrane ∧
        framework.rrChargeContext.ClaimHoldsAt model claim

/-- Exact proof-free RR charge model for the selected D-brane source. -/
def rrChargeModel : ChargeModel DBraneCarrier RRChargeData Unit :=
  framework.rrChargeContext.selectedModel

theorem rr_charge_model_retains_paper_semantics :
    framework.rrChargeContext.SelectedChargeSemanticsAt
      framework.rrChargeModel :=
  rfl

theorem rr_charge_context_is_functionally_realized :
    framework.rrChargeContext.FunctionallyRealized := by
  exact
    ChargeAssignmentContext.ofFunction_is_functionally_realized
      (fun carrier : DBraneCarrier => fun (_ : Unit) =>
        framework.admissibleDbrane carrier)
      (fun carrier : DBraneCarrier => fun (_ : Unit) =>
        framework.rrChargeAt carrier)
      framework.selectedBrane ()

theorem rr_charge_context_is_realized_by_paper_charge_map :
    framework.rrChargeContext.FunctionallyRealizedBy
      (fun carrier _ => framework.rrChargeAt carrier) :=
  ChargeAssignmentContext.ofFunction_is_functionally_realized_by
    (fun carrier : DBraneCarrier => fun (_ : Unit) =>
      framework.admissibleDbrane carrier)
    (fun carrier : DBraneCarrier => fun (_ : Unit) =>
      framework.rrChargeAt carrier)
    framework.selectedBrane ()

theorem selected_rr_source_makes_shared_charge_route_applicable
    (source : framework.EstablishedBoundaryStateRRSource) :
    framework.rrChargeContext.FunctionalAssignmentRouteApplicableAt
      framework.rrChargeModel := by
  exact
    ChargeAssignmentContext.functional_realization_by_and_admissibility_make_route_applicable
      framework.rrChargeContext
      framework.rr_charge_context_is_realized_by_paper_charge_map
      (framework.established_dbrane_construction_is_admissible source.1)

/--
The raw admissible RR-source route explains the selected D-brane charge before
the established shared assignment is consumed.
-/
theorem selected_rr_source_realizes_structural_functional_charge_assignment_explanation
    (source : framework.EstablishedBoundaryStateRRSource) :
    framework.rrChargeContext
      |>.DirectStructuralFunctionalChargeAssignmentExplanationAt
        framework.rrChargeModel :=
  framework.rrChargeContext
    |>.applicable_route_realizes_structural_functional_charge_assignment_explanation
      (framework.selected_rr_source_makes_shared_charge_route_applicable
        source)

theorem selected_rr_source_establishes_shared_charge_assignment
    (source : framework.EstablishedBoundaryStateRRSource) :
    framework.rrChargeContext.EstablishedFunctionalChargeAssignmentAt
      framework.rrChargeModel := by
  have functional : framework.rrChargeModel.FunctionallyRealized := by
    intro carrier charge regime
    rfl
  have admissible : framework.rrChargeModel.SelectedCarrierAdmissible := by
    change framework.admissibleDbrane framework.selectedBrane
    exact framework.established_dbrane_construction_is_admissible source.1
  have carries :
      framework.rrChargeModel.carriesCharge
        framework.rrChargeModel.carrier
        (framework.rrChargeModel.chargeAt
          framework.rrChargeModel.carrier framework.rrChargeModel.regime)
        framework.rrChargeModel.regime :=
    (functional
      framework.rrChargeModel.carrier
      (framework.rrChargeModel.chargeAt
        framework.rrChargeModel.carrier framework.rrChargeModel.regime)
      framework.rrChargeModel.regime).mpr
        ⟨admissible, rfl⟩
  have unique : framework.rrChargeModel.SelectedChargeUnique := by
    intro left right leftCharge rightCharge
    have leftData :=
      (functional framework.rrChargeModel.carrier left
        framework.rrChargeModel.regime).mp leftCharge
    have rightData :=
      (functional framework.rrChargeModel.carrier right
        framework.rrChargeModel.regime).mp rightCharge
    exact leftData.2.symm.trans rightData.2
  exact
    ⟨rfl, functional,
      ⟨admissible, carries⟩,
      ⟨admissible,
        ⟨framework.rrChargeModel.chargeAt
          framework.rrChargeModel.carrier framework.rrChargeModel.regime,
          carries⟩,
        unique⟩⟩

/--
Original source: pp. 4724-4726, from the Ramond boundary-state coupling
through the annulus normalization and generalized Dirac pairing. The selected
D-brane is an actual admissible carrier of the paper-local RR charge data;
intrinsic-source and completeness interpretations remain separate.
-/
theorem selected_rr_source_exhibits_nonvacuous_shared_charge_assignment
    (source : framework.EstablishedBoundaryStateRRSource) :
    framework.rrChargeModel.NonvacuousFunctionalChargeAssignmentAt :=
  framework.rrChargeContext
    |>.established_assignment_exhibits_nonvacuous_functional_route
      (framework.selected_rr_source_establishes_shared_charge_assignment
        source)

theorem established_rr_charge_assignment_realizes_every_shared_claim
    (established :
      framework.rrChargeContext.EstablishedFunctionalChargeAssignmentAt
        framework.rrChargeModel) :
    ∀ claim,
      framework.rrChargeContext.ClaimHoldsAt
        framework.rrChargeModel claim :=
  framework.rrChargeContext
    |>.established_assignment_realizes_every_shared_claim
      established

theorem rr_charge_model_inputs_establish_theory_model_grounding
    (selectedAdmissible :
      framework.admissibleDbrane framework.selectedBrane)
    (selectedCarriesCharge :
      framework.carriesRRCharge framework.selectedBrane
        (framework.rrChargeAt framework.selectedBrane)) :
    framework.rrChargeContext.TheoryModelGroundingAt
      framework.rrChargeInterpretation
        .nonperturbativeTypeII .selectedDbraneSystem
          framework.rrChargeModel := by
  apply
    framework.rrChargeContext
      |>.theory_model_inputs_establish_grounding
        framework.rrChargeInterpretation
        .nonperturbativeTypeII .selectedDbraneSystem
        framework.rrChargeModel
        ⟨framework.rr_charge_model_retains_paper_semantics,
          by
            change framework.admissibleDbrane framework.selectedBrane
            exact selectedAdmissible⟩
        ⟨rfl, rfl, fun _ => rfl⟩
        ⟨rfl, rfl⟩
  · intro charge modelConclusion
    have carries :
        framework.carriesRRCharge framework.selectedBrane charge := by
      rw [← modelConclusion.2]
      exact selectedCarriesCharge
    exact
      ⟨rfl, rfl, modelConclusion.1, modelConclusion.2, carries⟩
  · intro charge modelConclusion
    have carries :
        framework.carriesRRCharge framework.selectedBrane charge := by
      rw [← modelConclusion.2]
      exact selectedCarriesCharge
    exact
      ⟨rfl, rfl, modelConclusion.1, modelConclusion.2, carries⟩
  · intro _ modelConclusion
    exact ⟨rfl, rfl, modelConclusion⟩
  · intro _ modelConclusion
    exact ⟨rfl, rfl, modelConclusion⟩

theorem selected_rr_source_establishes_grounded_shared_charge_assignment
    (source : framework.EstablishedBoundaryStateRRSource) :
    framework.rrChargeContext
      |>.TheoryModelGroundedFunctionalChargeAssignmentAt
        framework.rrChargeInterpretation
          .nonperturbativeTypeII .selectedDbraneSystem
            framework.rrChargeModel := by
  exact
    framework.rrChargeContext
      |>.established_assignment_and_grounding_establish_theory_model_grounded_assignment
        framework.rrChargeInterpretation
        (framework.selected_rr_source_establishes_shared_charge_assignment
          source)
            (framework.rr_charge_model_inputs_establish_theory_model_grounding
              (framework.established_dbrane_construction_is_admissible
                source.1)
              source.2.2.2.2.2)

/--
The grounded Ramond-Ramond charge map faithfully represents the selected
D-brane's physical RR charge quantity. Intrinsic-source and charge-completeness
claims remain outside this representation result.
-/
theorem selected_rr_source_realizes_faithful_physical_charge_representation
    (source : framework.EstablishedBoundaryStateRRSource) :
    (framework.rrChargeContext.toQuantityRepresentationContext
        framework.rrChargeInterpretation
          .selectedDbraneSystem framework.rrChargeModel)
      |>.FaithfullyRepresentsAt
        framework.rrChargeModel.selectedMathematicalChargeQuantity
          framework.rrChargeModel.selectedPhysicalChargeQuantity
            framework.selectedBrane () :=
  framework.rrChargeContext
    |>.grounded_assignment_realizes_faithful_charge_representation
      (framework.selected_rr_source_establishes_grounded_shared_charge_assignment
        source)

theorem grounded_rr_charge_assignment_transfers_every_shared_claim
    (source : framework.EstablishedBoundaryStateRRSource) :
    ∀ claim,
      (framework.rrChargeContext.toAssignmentTheoryModelContext
          framework.rrChargeInterpretation
        |>.theoryEntails
          (ChargeAssignmentContext.chargeTheoryAt
            StringTheoryDescription.nonperturbativeTypeII
            framework.rrChargeModel)
          claim ()) ∧
        (framework.rrChargeContext.toAssignmentTheoryModelContext
            framework.rrChargeInterpretation
          |>.trueIn
            (ChargeAssignmentContext.chargeWorldAt
              PhysicalWorld.selectedDbraneSystem
              framework.rrChargeModel)
            claim ()) := by
  have grounded :=
    framework.selected_rr_source_establishes_grounded_shared_charge_assignment
      source
  exact
    framework.rrChargeContext
      |>.grounded_assignment_transfers_every_shared_claim
        grounded

def AnnulusSetup : Prop :=
  framework.parallelSeparatedPairSelected
    framework.selectedBrane framework.selectedBrane ∧
    0 < framework.alphaPrime

def AnnulusRRNormalizationValue : Prop :=
  (framework.rrChargeAt framework.selectedBrane).sourceStrength ^ 2 /
      (framework.rrChargeAt framework.selectedBrane).kineticNormalization =
    2 * Real.pi *
      Real.rpow
        (4 * Real.pi ^ 2 * framework.alphaPrime)
        (3 - (framework.selectedBrane.spatialDimension : Real))

def AnnulusOpenChannelCalculation : Prop :=
  framework.AnnulusSetup →
    framework.stretchedStringMassShiftCalculated
        framework.selectedBrane framework.selectedBrane ∧
      framework.annulusOscillatorSumCalculated
          framework.selectedBrane framework.selectedBrane ∧
        framework.supersymmetricOscillatorSumVanishes
            framework.selectedBrane framework.selectedBrane

def AnnulusClosedChannelCalculation : Prop :=
  framework.EstablishedBoundaryStateRRSource →
    framework.AnnulusSetup →
      framework.openClosedCylinderFactorizationValid
          framework.selectedBrane framework.selectedBrane →
        framework.nsnsAndRRExchangeSeparated
            framework.selectedBrane framework.selectedBrane ∧
            framework.noNetForceBetweenParallelBPSBranes
              framework.selectedBrane framework.selectedBrane ∧
            framework.rrExchangeNormalizationCalculated
                framework.selectedBrane ∧
              framework.AnnulusRRNormalizationValue

def EstablishedAnnulusRRNormalization : Prop :=
  framework.EstablishedBoundaryStateRRSource ∧
    framework.AnnulusSetup ∧
      framework.stretchedStringMassShiftCalculated
          framework.selectedBrane framework.selectedBrane ∧
        framework.annulusOscillatorSumCalculated
            framework.selectedBrane framework.selectedBrane ∧
          framework.supersymmetricOscillatorSumVanishes
              framework.selectedBrane framework.selectedBrane ∧
            framework.openClosedCylinderFactorizationValid
                framework.selectedBrane framework.selectedBrane ∧
              framework.nsnsAndRRExchangeSeparated
                  framework.selectedBrane framework.selectedBrane ∧
                framework.noNetForceBetweenParallelBPSBranes
                    framework.selectedBrane framework.selectedBrane ∧
                  framework.rrExchangeNormalizationCalculated
                      framework.selectedBrane ∧
                    framework.AnnulusRRNormalizationValue

theorem annulus_factorization_establishes_rr_exchange_normalization
    (source : framework.EstablishedBoundaryStateRRSource)
    (setup : framework.AnnulusSetup)
    (openCalculation : framework.AnnulusOpenChannelCalculation)
    (factorization :
      framework.openClosedCylinderFactorizationValid
        framework.selectedBrane framework.selectedBrane)
    (closedCalculation : framework.AnnulusClosedChannelCalculation) :
    framework.EstablishedAnnulusRRNormalization := by
  have openResult := openCalculation setup
  have closedResult := closedCalculation source setup factorization
  exact
    ⟨source, setup, openResult.1, openResult.2.1, openResult.2.2,
      factorization, closedResult.1, closedResult.2.1,
      closedResult.2.2.1, closedResult.2.2.2⟩

theorem annulus_normalization_retains_open_and_closed_channel_calculations
    (annulus : framework.EstablishedAnnulusRRNormalization) :
    framework.annulusOscillatorSumCalculated
        framework.selectedBrane framework.selectedBrane ∧
      framework.openClosedCylinderFactorizationValid
          framework.selectedBrane framework.selectedBrane ∧
        framework.nsnsAndRRExchangeSeparated
            framework.selectedBrane framework.selectedBrane ∧
          framework.noNetForceBetweenParallelBPSBranes
            framework.selectedBrane framework.selectedBrane := by
  rcases annulus with
    ⟨_source, _setup, _massShift, oscillatorSum, _vanishing, factorization,
      exchanges, noForce, _normalization, _value⟩
  exact ⟨oscillatorSum, factorization, exchanges, noForce⟩

theorem annulus_normalization_retains_rr_charge_value
    (annulus : framework.EstablishedAnnulusRRNormalization) :
    framework.AnnulusRRNormalizationValue :=
  annulus.2.2.2.2.2.2.2.2.2

def DiracPairSetup : Prop :=
  framework.admissibleDbrane framework.magneticDualBrane ∧
    framework.selectedBrane.spatialDimension +
        framework.magneticDualBrane.spatialDimension = 6 ∧
      framework.hodgeDualFieldStrengths
          framework.selectedBrane framework.magneticDualBrane ∧
        framework.dualKineticNormalizationsEqual
            framework.selectedBrane framework.magneticDualBrane ∧
          framework.diracStringInvisibleToDualBrane
            framework.selectedBrane framework.magneticDualBrane

/--
Author TeX lines 279-295, equations (14)-(15), tied to the selected electric
and magnetic D-branes. The readout retains the linking-sphere flux, the
Dirac-string holonomy, and the integer quantum before the paper uses the
minimum-quantum calculation.
-/
def DiracFluxSourceFormulaAt : Prop :=
  framework.selectedDiracFluxFormulaReadout.electricSourceStrengthValue =
      (framework.rrChargeAt framework.selectedBrane).sourceStrength ∧
    framework.selectedDiracFluxFormulaReadout.magneticSourceStrengthValue =
        (framework.rrChargeAt framework.magneticDualBrane).sourceStrength ∧
      framework.selectedDiracFluxFormulaReadout.kineticNormalizationValue =
          (framework.rrChargeAt framework.selectedBrane).kineticNormalization ∧
        framework.selectedDiracFluxFormulaReadout.linkingFluxValue =
            framework.linkingSphereFluxValueAt framework.selectedBrane ∧
          framework.selectedDiracFluxFormulaReadout.dualFieldLinkingSphereIntegralValue =
              framework.dualFieldLinkingSphereIntegralValueAt
                framework.selectedBrane ∧
            framework.selectedDiracFluxFormulaReadout.dualPotentialDiracStringSphereIntegralValue =
                framework.dualPotentialDiracStringSphereIntegralValueAt
                  framework.selectedBrane ∧
              framework.selectedDiracFluxFormulaReadout.diracQuantumValue =
                  framework.diracQuantumAt
                    framework.selectedBrane framework.magneticDualBrane ∧
                framework.selectedDiracFluxFormulaReadout.SourceFormulaAt

def DiracPairingValue : Prop :=
  (framework.rrChargeAt framework.selectedBrane).sourceStrength *
        (framework.rrChargeAt framework.magneticDualBrane).sourceStrength /
      (framework.rrChargeAt framework.selectedBrane).kineticNormalization =
    2 * Real.pi *
      (framework.diracQuantumAt
        framework.selectedBrane framework.magneticDualBrane : Real)

theorem dirac_flux_source_formula_retains_pairing_value
    (formula : framework.DiracFluxSourceFormulaAt) :
    framework.DiracPairingValue := by
  rcases formula with
    ⟨electric, magnetic, kinetic, _flux, _dualField, _holonomy,
      quantum, source⟩
  rcases source with ⟨_domain, equationFourteen, invisibility⟩
  have pairing :=
    DiracFluxFormulaReadout.equation_fourteen_and_invisibility_imply_equation_fifteen
      framework.selectedDiracFluxFormulaReadout equationFourteen
        invisibility
  simpa [DiracPairingValue,
    DiracFluxFormulaReadout.EquationFifteenDiracPairingAt,
    electric, magnetic, kinetic, quantum] using pairing

def DiracPairingCalculation : Prop :=
  framework.DiracFluxSourceFormulaAt ∧
    (framework.AnnulusRRNormalizationValue →
      framework.DiracPairSetup →
        framework.diracQuantizationCalculated
          framework.selectedBrane framework.magneticDualBrane)

def MinimalQuantumCalculation : Prop :=
  framework.AnnulusRRNormalizationValue →
    framework.DiracPairSetup →
      framework.diracQuantizationCalculated
          framework.selectedBrane framework.magneticDualBrane →
        framework.diracQuantumAt
            framework.selectedBrane framework.magneticDualBrane = 1 ∧
          framework.minimalDiracQuantumEstablished
            framework.selectedBrane framework.magneticDualBrane

def EstablishedMinimalDiracPairing : Prop :=
  framework.EstablishedAnnulusRRNormalization ∧
    framework.DiracPairSetup ∧
      framework.diracQuantizationCalculated
          framework.selectedBrane framework.magneticDualBrane ∧
        framework.diracQuantumAt
            framework.selectedBrane framework.magneticDualBrane = 1 ∧
          (framework.rrChargeAt framework.selectedBrane).sourceStrength *
                (framework.rrChargeAt framework.magneticDualBrane).sourceStrength /
              (framework.rrChargeAt framework.selectedBrane).kineticNormalization =
            2 * Real.pi ∧
            framework.minimalDiracQuantumEstablished
              framework.selectedBrane framework.magneticDualBrane ∧
              framework.DiracFluxSourceFormulaAt

theorem annulus_charges_saturate_one_dirac_unit
    (annulus : framework.EstablishedAnnulusRRNormalization)
    (setup : framework.DiracPairSetup)
    (pairing : framework.DiracPairingCalculation)
    (minimal : framework.MinimalQuantumCalculation) :
    framework.EstablishedMinimalDiracPairing := by
  have normalization :=
    framework.annulus_normalization_retains_rr_charge_value annulus
  have pairingResult := pairing.2 normalization setup
  have pairingValue :=
    framework.dirac_flux_source_formula_retains_pairing_value pairing.1
  have minimum := minimal normalization setup pairingResult
  unfold DiracPairingValue at pairingValue
  rw [minimum.1] at pairingValue
  norm_num at pairingValue
  exact
    ⟨annulus, setup, pairingResult, minimum.1,
      pairingValue, minimum.2, pairing.1⟩

theorem dirac_pairing_calculation_retains_flux_source_formula
    (pairing : framework.DiracPairingCalculation) :
    framework.DiracFluxSourceFormulaAt :=
  pairing.1

theorem minimal_dirac_pairing_retains_flux_source_formula
    (pairing : framework.EstablishedMinimalDiracPairing) :
    framework.DiracFluxSourceFormulaAt :=
  pairing.2.2.2.2.2.2

/-! ## Shared quantized brane RR-flux charge route -/

def selectedRRDiracSourcePair : RRDiracSourcePair where
  electricSource := framework.selectedBrane
  magneticDualSource := framework.magneticDualBrane

def selectedRRFieldStrength : RRFieldStrengthSelection where
  degree := framework.selectedBrane.spatialDimension + 2

def selectedRRLinkingSphere : RRLinkingSphereSelection where
  dimension := 8 - framework.selectedBrane.spatialDimension

/--
The common brane/flux interface. The charge carrier is the electric-magnetic
pair because Polchinski computes the integer Dirac pairing, not an isolated
integer normalization for either individual brane.
-/
def quantizedRRFluxChargeContext :
    QuantizedBraneRRFluxChargeContext
      RRDiracSourcePair RRFieldStrengthSelection
        RRLinkingSphereSelection Unit where
  selectedSource := framework.selectedRRDiracSourcePair
  selectedFieldStrength := framework.selectedRRFieldStrength
  selectedLinkingCycle := framework.selectedRRLinkingSphere
  selectedChargeUnits := 1
  selectedRegime := ()
  chargeAssignment :=
    ChargeAssignmentContext.ofFunction
      (fun pair _ =>
        pair.electricSource = framework.selectedBrane ∧
          pair.magneticDualSource = framework.magneticDualBrane ∧
            framework.admissibleDbrane pair.electricSource ∧
              framework.admissibleDbrane pair.magneticDualSource ∧
                pair.electricSource.spatialDimension +
                    pair.magneticDualSource.spatialDimension = 6)
      (fun pair _ =>
        framework.diracQuantumAt
          pair.electricSource pair.magneticDualSource)
      framework.selectedRRDiracSourcePair ()
  chargeAt := fun pair _ =>
    framework.diracQuantumAt
      pair.electricSource pair.magneticDualSource
  rrFieldStrengthSourcedBy := fun field pair _ =>
    framework.couplesToRRPotentialOfRank
        pair.electricSource (field.degree - 1) ∧
      (framework.rrChargeAt pair.electricSource).potentialRank + 1 =
          field.degree ∧
        framework.carriesRRCharge
          pair.electricSource (framework.rrChargeAt pair.electricSource)
  linkingCycleFor := fun cycle pair _ =>
    cycle.dimension = 8 - pair.electricSource.spatialDimension
  rrFluxQuantizedOn := fun field cycle units _ =>
    field.degree = framework.selectedBrane.spatialDimension + 2 ∧
      cycle.dimension = 8 - framework.selectedBrane.spatialDimension ∧
        units = 1 ∧
          framework.diracQuantizationCalculated
              framework.selectedBrane framework.magneticDualBrane ∧
            framework.minimalDiracQuantumEstablished
              framework.selectedBrane framework.magneticDualBrane

def quantizedRRFluxChargeModel :
    QuantizedBraneRRFluxChargeModel
      RRDiracSourcePair RRFieldStrengthSelection
        RRLinkingSphereSelection Unit :=
  framework.quantizedRRFluxChargeContext.calculationModel

theorem quantized_rr_flux_charge_model_retains_paper_semantics :
    framework.quantizedRRFluxChargeContext
      |>.SelectedQuantizedBraneRRFluxSemanticsAt
        framework.quantizedRRFluxChargeModel :=
  rfl

/--
Raw source relation for the original argument. It retains each calculation
used to construct the boundary source, annulus normalization, and minimal
Dirac pairing without accepting any shared charge endpoint as an input.
-/
def polchinskiQuantizedRRFluxDerivationObtains :
    PolchinskiQuantizedRRFluxDerivation -> Prop
  | .boundaryStateAnnulusFactorizationAndMinimalDiracPairing =>
      framework.DbraneConstructionSetup ∧
        framework.DbraneConstructionCalculation ∧
          framework.BoundaryStateSetup ∧
            framework.BoundaryStateRRCalculation ∧
              framework.AnnulusSetup ∧
                framework.AnnulusOpenChannelCalculation ∧
                  framework.openClosedCylinderFactorizationValid
                    framework.selectedBrane framework.selectedBrane ∧
                    framework.AnnulusClosedChannelCalculation ∧
                      framework.DiracPairSetup ∧
                        framework.DiracPairingCalculation ∧
                          framework.MinimalQuantumCalculation

theorem polchinski_source_derivation_makes_shared_charge_route_applicable
    (source : framework.polchinskiQuantizedRRFluxDerivationObtains
      .boundaryStateAnnulusFactorizationAndMinimalDiracPairing) :
    framework.rrChargeContext.FunctionalAssignmentRouteApplicableAt
      framework.rrChargeModel := by
  have construction :=
    framework.mixed_boundary_conditions_establish_admissible_dbrane
      source.1 source.2.1
  have rrSource :=
    framework.mixed_boundary_state_establishes_rr_source_coupling
      construction source.2.2.1 source.2.2.2.1
  exact framework.selected_rr_source_makes_shared_charge_route_applicable
    rrSource

/--
Polchinski's boundary-state, annulus, and Dirac-pairing source relation
realizes the source-sensitive base charge explanation without consuming the
quantized-RR-flux endpoint.
-/
theorem boundary_state_annulus_dirac_pairing_realizes_source_structural_functional_charge_assignment_explanation
    (source : framework.polchinskiQuantizedRRFluxDerivationObtains
      .boundaryStateAnnulusFactorizationAndMinimalDiracPairing) :
    framework.rrChargeContext
      |>.DirectSourceStructuralFunctionalChargeAssignmentExplanationAt
        framework.rrChargeModel
          .boundaryStateAnnulusFactorizationAndMinimalDiracPairing
            framework.polchinskiQuantizedRRFluxDerivationObtains :=
  framework.rrChargeContext
    |>.source_derivation_and_applicable_route_realize_source_structural_functional_charge_assignment_explanation
      .boundaryStateAnnulusFactorizationAndMinimalDiracPairing
        framework.polchinskiQuantizedRRFluxDerivationObtains source
          (framework
            |>.polchinski_source_derivation_makes_shared_charge_route_applicable
              source)

theorem polchinski_source_derivation_builds_minimal_dirac_pairing
    (source : framework.polchinskiQuantizedRRFluxDerivationObtains
      .boundaryStateAnnulusFactorizationAndMinimalDiracPairing) :
    framework.EstablishedMinimalDiracPairing := by
  rcases source with
    ⟨constructionSetup, constructionCalculation, boundarySetup,
      boundaryCalculation, annulusSetup, openCalculation, factorization,
      closedCalculation, diracSetup, pairingCalculation,
      minimalCalculation⟩
  have construction :=
    framework.mixed_boundary_conditions_establish_admissible_dbrane
      constructionSetup constructionCalculation
  have rrSource :=
    framework.mixed_boundary_state_establishes_rr_source_coupling
      construction boundarySetup boundaryCalculation
  have annulus :=
    framework.annulus_factorization_establishes_rr_exchange_normalization
      rrSource annulusSetup openCalculation factorization closedCalculation
  exact
    framework.annulus_charges_saturate_one_dirac_unit
      annulus diracSetup pairingCalculation minimalCalculation

theorem polchinski_source_derivation_realizes_shared_quantized_rr_flux_route
    (source : framework.polchinskiQuantizedRRFluxDerivationObtains
      .boundaryStateAnnulusFactorizationAndMinimalDiracPairing) :
    framework.quantizedRRFluxChargeContext
      |>.QuantizedBraneRRFluxChargeRouteApplicableAt
        framework.quantizedRRFluxChargeModel := by
  rcases source with
    ⟨constructionSetup, constructionCalculation, boundarySetup,
      boundaryCalculation, annulusSetup, openCalculation, factorization,
      closedCalculation, diracSetup, pairingCalculation,
      minimalCalculation⟩
  have construction :=
    framework.mixed_boundary_conditions_establish_admissible_dbrane
      constructionSetup constructionCalculation
  have rrSource :=
    framework.mixed_boundary_state_establishes_rr_source_coupling
      construction boundarySetup boundaryCalculation
  have annulus :=
    framework.annulus_factorization_establishes_rr_exchange_normalization
      rrSource annulusSetup openCalculation factorization closedCalculation
  have minimum :=
    framework.annulus_charges_saturate_one_dirac_unit
      annulus diracSetup pairingCalculation minimalCalculation
  have sharedSetup :
      framework.quantizedRRFluxChargeContext.BraneRRFluxSetupAt
        framework.quantizedRRFluxChargeModel := by
    refine ⟨?_, ?_, rfl⟩
    · exact
        ⟨rfl, rfl, construction.2, diracSetup.1, diracSetup.2.1⟩
    · change
        framework.couplesToRRPotentialOfRank framework.selectedBrane
            (framework.selectedBrane.spatialDimension + 2 - 1) ∧
          (framework.rrChargeAt framework.selectedBrane).potentialRank + 1 =
              framework.selectedBrane.spatialDimension + 2 ∧
            framework.carriesRRCharge framework.selectedBrane
              (framework.rrChargeAt framework.selectedBrane)
      refine ⟨?_, ?_, rrSource.2.2.2.2.2⟩
      · convert rrSource.2.2.2.1 using 1
        omega
      · rw [rrSource.2.2.2.2.1]
        omega
  have nestedRoute :
      framework.quantizedRRFluxChargeModel.chargeAssignment
        |>.FunctionalAssignmentRouteApplicableAt
          framework.quantizedRRFluxChargeModel.selectedChargeModel := by
    refine ⟨rfl, ?_, sharedSetup.1⟩
    intro carrier charge regime
    rfl
  have assignment :=
    framework.quantizedRRFluxChargeModel.chargeAssignment
      |>.applicable_route_establishes_functional_charge_assignment
        nestedRoute
  refine
    ⟨framework.quantized_rr_flux_charge_model_retains_paper_semantics,
      sharedSetup, assignment, ?_⟩
  intro _setup
  exact
    ⟨⟨rfl, rfl, rfl, minimum.2.2.1, minimum.2.2.2.2.2.1⟩,
      minimum.2.2.2.1⟩

theorem polchinski_source_derivation_establishes_shared_quantized_rr_flux_charge
    (source : framework.polchinskiQuantizedRRFluxDerivationObtains
      .boundaryStateAnnulusFactorizationAndMinimalDiracPairing) :
    framework.quantizedRRFluxChargeContext
      |>.EstablishedQuantizedBraneRRFluxChargeAt
        framework.quantizedRRFluxChargeModel :=
  framework.quantizedRRFluxChargeContext
    |>.applicable_route_establishes_quantized_brane_rr_flux_charge
      (framework
        |>.polchinski_source_derivation_realizes_shared_quantized_rr_flux_route
          source)

theorem polchinski_source_derivation_exhibits_nonvacuous_quantized_rr_flux_charge
    (source : framework.polchinskiQuantizedRRFluxDerivationObtains
      .boundaryStateAnnulusFactorizationAndMinimalDiracPairing) :
    framework.quantizedRRFluxChargeContext
      |>.NonvacuousQuantizedBraneRRFluxChargeAt
        framework.quantizedRRFluxChargeModel :=
  framework.quantizedRRFluxChargeContext
    |>.established_quantized_charge_exhibits_nonvacuous_route
      (framework
        |>.polchinski_source_derivation_establishes_shared_quantized_rr_flux_charge
          source)

theorem polchinski_inputs_realize_structural_quantized_rr_flux_charge_explanation
    (source : framework.polchinskiQuantizedRRFluxDerivationObtains
      .boundaryStateAnnulusFactorizationAndMinimalDiracPairing) :
    framework.quantizedRRFluxChargeContext
      |>.DirectStructuralQuantizedBraneRRFluxChargeExplanationAt
        framework.quantizedRRFluxChargeModel :=
  framework.quantizedRRFluxChargeContext
    |>.applicable_route_realizes_structural_quantized_brane_rr_flux_charge_explanation
      (framework
        |>.polchinski_source_derivation_realizes_shared_quantized_rr_flux_route
          source)

theorem polchinski_inputs_realize_source_structural_quantized_rr_flux_charge_explanation
    (source : framework.polchinskiQuantizedRRFluxDerivationObtains
      .boundaryStateAnnulusFactorizationAndMinimalDiracPairing) :
    framework.quantizedRRFluxChargeContext
      |>.DirectSourceStructuralQuantizedBraneRRFluxChargeExplanationAt
        framework.quantizedRRFluxChargeModel
          .boundaryStateAnnulusFactorizationAndMinimalDiracPairing
            framework.polchinskiQuantizedRRFluxDerivationObtains :=
  framework.quantizedRRFluxChargeContext
    |>.source_derivation_and_applicable_route_realize_source_structural_quantized_brane_rr_flux_charge_explanation
      .boundaryStateAnnulusFactorizationAndMinimalDiracPairing
      framework.polchinskiQuantizedRRFluxDerivationObtains source
      (framework
        |>.polchinski_source_derivation_realizes_shared_quantized_rr_flux_route
          source)

def quantizedRRFluxChargeInterpretation :
    QuantizedBraneRRFluxChargeInterpretation
      PaperFramework RRDiracSourcePair RRDiracSourcePair
        RRFieldStrengthSelection RRLinkingSphereSelection Unit where
  theoryUsesQuantizedBraneRRFluxModel := fun theory model =>
    theory = framework ∧ model = framework.quantizedRRFluxChargeModel
  quantizedBraneRRFluxModelRepresentsWorld := fun model world =>
    model = framework.quantizedRRFluxChargeModel ∧ world = model.source
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.quantizedRRFluxChargeContext.ClaimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = model.source ∧
      framework.quantizedRRFluxChargeContext.ClaimHoldsAt model claim

theorem polchinski_quantized_rr_flux_inputs_establish_theory_model_grounding
    (source : framework.polchinskiQuantizedRRFluxDerivationObtains
      .boundaryStateAnnulusFactorizationAndMinimalDiracPairing) :
    framework.quantizedRRFluxChargeContext.TheoryModelGroundingAt
      framework.quantizedRRFluxChargeInterpretation
      framework framework.selectedRRDiracSourcePair
        framework.quantizedRRFluxChargeModel := by
  have route :=
    framework.polchinski_source_derivation_realizes_shared_quantized_rr_flux_route
      source
  exact
    framework.quantizedRRFluxChargeContext
      |>.theory_model_inputs_establish_grounding
        framework.quantizedRRFluxChargeInterpretation
        framework framework.selectedRRDiracSourcePair
        framework.quantizedRRFluxChargeModel
        ⟨route.1, route.2.1⟩
        ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        (fun _claim claim => ⟨rfl, claim⟩)
        (fun _claim claim => ⟨rfl, claim⟩)

theorem polchinski_source_derivation_establishes_grounded_quantized_rr_flux_charge
    (source : framework.polchinskiQuantizedRRFluxDerivationObtains
      .boundaryStateAnnulusFactorizationAndMinimalDiracPairing) :
    framework.quantizedRRFluxChargeContext
      |>.TheoryModelGroundedQuantizedBraneRRFluxChargeAt
        framework.quantizedRRFluxChargeInterpretation
        framework framework.selectedRRDiracSourcePair
          framework.quantizedRRFluxChargeModel :=
  ⟨framework
      |>.polchinski_source_derivation_establishes_shared_quantized_rr_flux_charge
        source,
    framework
      |>.polchinski_quantized_rr_flux_inputs_establish_theory_model_grounding
        source⟩

theorem grounded_polchinski_quantized_rr_flux_charge_transfers_every_claim
    (source : framework.polchinskiQuantizedRRFluxDerivationObtains
      .boundaryStateAnnulusFactorizationAndMinimalDiracPairing) :
    ∀ claim,
      (framework.quantizedRRFluxChargeContext.toTheoryModelContext
          framework.quantizedRRFluxChargeInterpretation).theoryEntails
        (QuantizedBraneRRFluxChargeContext.theoryAt
          framework framework.quantizedRRFluxChargeModel) claim () ∧
      (framework.quantizedRRFluxChargeContext.toTheoryModelContext
          framework.quantizedRRFluxChargeInterpretation).trueIn
        (QuantizedBraneRRFluxChargeContext.worldAt
          framework.selectedRRDiracSourcePair
            framework.quantizedRRFluxChargeModel) claim () :=
  framework.quantizedRRFluxChargeContext
    |>.grounded_charge_transfers_every_claim
      (framework
        |>.polchinski_source_derivation_establishes_grounded_quantized_rr_flux_charge
          source)

def IndividualNormalizationConflict : Prop :=
  framework.dualityPredictsIndividualCharge framework.selectedBrane ∧
    framework.oneIndividualNormalizationComparisonAgrees
        framework.selectedBrane ∧
      framework.anotherIndividualNormalizationComparisonDisagrees
          framework.selectedBrane ∧
        ¬framework.individualNormalizationDiscrepancyReconciled
          framework.selectedBrane

def ExpectedIndividualNormalization : Prop :=
  framework.expectedIndividualChargeMatchesDuality framework.selectedBrane

def IndividualNormalizationAssessment : Prop :=
  framework.IndividualNormalizationConflict ∧
    framework.ExpectedIndividualNormalization

def IntrinsicSourceEvidence : Prop :=
  framework.strongEvidenceForIntrinsicRRSource framework.selectedBrane

def IntrinsicSourceConjecture : Prop :=
  framework.intrinsicRRSourceConjectured framework.selectedBrane ∧
    framework.alternateBlackBraneRepresentationConjectured
        framework.selectedBrane ∧
      ¬framework.intrinsicRRSourceEstablished framework.selectedBrane

def IntrinsicSourceInterpretation : Prop :=
  framework.EstablishedDynamicalBPSBrane →
    framework.EstablishedBoundaryStateRRSource →
      framework.EstablishedMinimalDiracPairing →
        framework.IndividualNormalizationAssessment →
          framework.IntrinsicSourceEvidence ∧
            framework.IntrinsicSourceConjecture

def EstablishedQualifiedIntrinsicSourceConclusion : Prop :=
  framework.IndividualNormalizationAssessment ∧
    framework.IntrinsicSourceEvidence ∧
      framework.IntrinsicSourceConjecture

theorem combined_evidence_supports_qualified_intrinsic_source_conjecture
    (brane : framework.EstablishedDynamicalBPSBrane)
    (source : framework.EstablishedBoundaryStateRRSource)
    (pairing : framework.EstablishedMinimalDiracPairing)
    (normalization : framework.IndividualNormalizationAssessment)
    (interpretation : framework.IntrinsicSourceInterpretation) :
    framework.EstablishedQualifiedIntrinsicSourceConclusion := by
  have result := interpretation brane source pairing normalization
  exact ⟨normalization, result.1, result.2⟩

def RRSpectrumSetup : Prop :=
  framework.selectedTypeIIBackground .iia ∧
    framework.selectedTypeIIBackground .iib

def RRSpectrumCalculation : Prop :=
  framework.RRSpectrumSetup →
    (∀ p,
      framework.rrSourceDimensionRequired .iia p →
        framework.dbraneDimensionAvailable .iia p ∧
          ∃ carrier,
            carrier.theory = .iia ∧
              carrier.spatialDimension = p ∧
                framework.electricOrMagneticRRSourceAt .iia p carrier) ∧
      (∀ p,
        framework.rrSourceDimensionRequired .iib p →
          framework.dbraneDimensionAvailable .iib p ∧
            ∃ carrier,
              carrier.theory = .iib ∧
                carrier.spatialDimension = p ∧
                  framework.electricOrMagneticRRSourceAt .iib p carrier)

def EstablishedCompleteRRSpectrum : Prop :=
  framework.RRSpectrumSetup ∧
    framework.completeElectricMagneticRRSourceSet .iia ∧
      framework.completeElectricMagneticRRSourceSet .iib

def CompletenessInterpretation : Prop :=
  (∀ p,
      framework.rrSourceDimensionRequired .iia p →
        framework.dbraneDimensionAvailable .iia p ∧
          ∃ carrier,
            carrier.theory = .iia ∧
              carrier.spatialDimension = p ∧
                framework.electricOrMagneticRRSourceAt .iia p carrier) →
    (∀ p,
      framework.rrSourceDimensionRequired .iib p →
        framework.dbraneDimensionAvailable .iib p ∧
          ∃ carrier,
            carrier.theory = .iib ∧
              carrier.spatialDimension = p ∧
                framework.electricOrMagneticRRSourceAt .iib p carrier) →
      framework.completeElectricMagneticRRSourceSet .iia ∧
        framework.completeElectricMagneticRRSourceSet .iib

theorem dimension_form_dictionary_establishes_complete_rr_source_spectrum
    (setup : framework.RRSpectrumSetup)
    (calculation : framework.RRSpectrumCalculation)
    (interpretation : framework.CompletenessInterpretation) :
    framework.EstablishedCompleteRRSpectrum := by
  have result := calculation setup
  have complete := interpretation result.1 result.2
  exact ⟨setup, complete.1, complete.2⟩

def OrientifoldConsistencySetup : Prop :=
  framework.compactOrientifoldSelected framework.selectedBrane.theory ∧
    framework.orientifoldFixedPointsCarryRRSource
      framework.selectedBrane.theory ∧
      framework.uncanceledCompactRRSourceInconsistent
        framework.selectedBrane.theory

def OrientifoldCancellationCalculation : Prop :=
  framework.OrientifoldConsistencySetup →
    framework.sixteenDbranesScreenOrientifoldCharge
        framework.selectedBrane.theory ∧
      framework.smallRadiusLimitIsTypeI framework.selectedBrane.theory

def SelectedD9TadpoleFormulaAt : Prop :=
  framework.d9TadpoleFormulaRepresentsAt
      framework.selectedD9TadpoleFormulaReadout framework.d9BraneCount
        framework.selectedBrane.theory ∧
    framework.selectedD9TadpoleFormulaReadout.d9BraneCountValue =
      framework.d9BraneCount ∧
      framework.selectedD9TadpoleFormulaReadout.SourceFormulaAt

def D9TadpoleCalculation : Prop :=
  framework.d9BranesCoupleToTenForm framework.d9BraneCount →
    framework.orientifoldCrosscapCarriesMinusThirtyTwoUnits
        framework.selectedBrane.theory →
      framework.tenFormEquationRequiresZeroNetSource
          framework.selectedBrane.theory →
        framework.SelectedD9TadpoleFormulaAt ∧
          framework.d9ChanPatonGaugeGroupIsSO32 framework.d9BraneCount

def EstablishedOrientifoldAndD9Consistency : Prop :=
  framework.OrientifoldConsistencySetup ∧
    framework.sixteenDbranesScreenOrientifoldCharge
        framework.selectedBrane.theory ∧
      framework.smallRadiusLimitIsTypeI framework.selectedBrane.theory ∧
        framework.SelectedD9TadpoleFormulaAt ∧
          framework.d9BraneCount = 32 ∧
            framework.d9ChanPatonGaugeGroupIsSO32 framework.d9BraneCount

theorem rr_charge_cancellation_yields_type_i_and_so32_requirements
    (setup : framework.OrientifoldConsistencySetup)
    (compactCalculation : framework.OrientifoldCancellationCalculation)
    (d9Coupling : framework.d9BranesCoupleToTenForm framework.d9BraneCount)
    (crosscap :
      framework.orientifoldCrosscapCarriesMinusThirtyTwoUnits
        framework.selectedBrane.theory)
    (fieldEquation :
      framework.tenFormEquationRequiresZeroNetSource
        framework.selectedBrane.theory)
    (d9Calculation : framework.D9TadpoleCalculation) :
    framework.EstablishedOrientifoldAndD9Consistency := by
  have compactResult := compactCalculation setup
  have d9Result := d9Calculation d9Coupling crosscap fieldEquation
  have selectedFormula := d9Result.1
  rcases selectedFormula with
    ⟨_represents, countBinding, sourceFormula⟩
  have readoutCount :
      framework.selectedD9TadpoleFormulaReadout.d9BraneCountValue = 32 :=
    D9TadpoleFormulaReadout.zero_orientifolded_source_forces_thirty_two_d9_branes
      framework.selectedD9TadpoleFormulaReadout sourceFormula
  have count : framework.d9BraneCount = 32 := by
    calc
      framework.d9BraneCount =
          framework.selectedD9TadpoleFormulaReadout.d9BraneCountValue :=
        countBinding.symm
      _ = 32 := readoutCount
  exact
    ⟨setup, compactResult.1, compactResult.2,
      d9Result.1, count, d9Result.2⟩

theorem orientifold_result_retains_selected_d9_tadpole_formula
    (result : framework.EstablishedOrientifoldAndD9Consistency) :
    framework.SelectedD9TadpoleFormulaAt := by
  rcases result with
    ⟨_setup, _screening, _typeI, formula, _count, _gaugeGroup⟩
  exact formula

def SelectedIIATopFormFormulaAt : Prop :=
  framework.iiaTopFormFormulaRepresentsAt
      framework.selectedIIATopFormFormulaReadout .iia
        framework.topFormMagnitude ∧
    framework.selectedIIATopFormFormulaReadout.cosmologicalContributionValue =
      framework.topFormMagnitude ∧
      framework.selectedIIATopFormFormulaReadout.SourceFormulaAt

def TopFormSetup : Prop :=
  framework.iiaNineFormPotentialPresent .iia ∧
    framework.tenFormFieldEquationHolds .iia

def TopFormCalculation : Prop :=
  framework.TopFormSetup →
    framework.dualTenFormFieldIsSpacetimeConstant .iia ∧
      framework.tenFormHasNoNonzeroMomentumModes .iia ∧
        framework.topFormGivesPositiveCosmologicalContribution
          .iia framework.topFormMagnitude ∧
          framework.SelectedIIATopFormFormulaAt

def TopFormScopeAssessment : Prop :=
  framework.topFormMagnitudeUndetermined .iia framework.topFormMagnitude ∧
    ¬framework.topFormQuantizationEstablishedInStringUnits .iia
        framework.topFormMagnitude ∧
      ¬framework.fourDimensionalRRBackgroundPhysicsResolved .iia
        framework.topFormMagnitude

def EstablishedTopFormCosmologicalResult : Prop :=
  framework.TopFormSetup ∧
    framework.dualTenFormFieldIsSpacetimeConstant .iia ∧
      framework.tenFormHasNoNonzeroMomentumModes .iia ∧
        framework.topFormGivesPositiveCosmologicalContribution
            .iia framework.topFormMagnitude ∧
          framework.SelectedIIATopFormFormulaAt ∧
            framework.TopFormScopeAssessment

theorem iia_top_form_yields_constant_positive_but_unfixed_contribution
    (setup : framework.TopFormSetup)
    (calculation : framework.TopFormCalculation)
    (scope : framework.TopFormScopeAssessment) :
    framework.EstablishedTopFormCosmologicalResult := by
  have result := calculation setup
  exact
    ⟨setup, result.1, result.2.1, result.2.2.1, result.2.2.2,
      scope⟩

theorem top_form_result_retains_selected_iia_formula
    (result : framework.EstablishedTopFormCosmologicalResult) :
    framework.SelectedIIATopFormFormulaAt := by
  rcases result with
    ⟨_setup, _constant, _noModes, _positive, formula, _scope⟩
  exact formula

def CompleteScopedResult : Prop :=
  framework.EstablishedDynamicalBPSBrane ∧
    framework.EstablishedBoundaryStateRRSource ∧
      framework.EstablishedAnnulusRRNormalization ∧
        framework.EstablishedMinimalDiracPairing ∧
          framework.EstablishedQualifiedIntrinsicSourceConclusion ∧
            framework.EstablishedCompleteRRSpectrum ∧
              framework.EstablishedOrientifoldAndD9Consistency ∧
                framework.EstablishedTopFormCosmologicalResult

theorem independent_routes_establish_complete_scoped_result
    (brane : framework.EstablishedDynamicalBPSBrane)
    (source : framework.EstablishedBoundaryStateRRSource)
    (annulus : framework.EstablishedAnnulusRRNormalization)
    (pairing : framework.EstablishedMinimalDiracPairing)
    (intrinsic : framework.EstablishedQualifiedIntrinsicSourceConclusion)
    (spectrum : framework.EstablishedCompleteRRSpectrum)
    (orientifold : framework.EstablishedOrientifoldAndD9Consistency)
    (topForm : framework.EstablishedTopFormCosmologicalResult) :
    framework.CompleteScopedResult :=
  ⟨brane, source, annulus, pairing, intrinsic,
    spectrum, orientifold, topForm⟩

namespace Countermodels

/-
The author-TeX argument distinguishes the mixed-boundary and BPS routes from
the direct Ramond boundary source, then separates the vanishing open-channel
sum, nonzero NSNS/RR exchanges, charge normalization, minimal Dirac pairing,
the unreconciled two-brane convention, and the open top-form question. These
finite readouts keep those distinctions physical even if all declaration
names are changed.
-/
structure ReducedDbraneChargeReadout where
  spatialDimension : Int
  magneticDualDimension : Int
  neumannDirectionCount : Int
  dirichletDirectionCount : Int
  rrPotentialRank : Int
  rrFieldStrengthRank : Int
  bulkSuperchargeCount : Int
  preservedSuperchargeCount : Int
  transverseCollectiveModeCount : Int
  stringCoupling : Real
  diskTension : Real
  bpsCalculationResidual : Real
  boundarySourceStrength : Real
  boundarySourceResidual : Real
  rSectorContribution : Real
  nsSectorContribution : Real
  nsParityContribution : Real
  oscillatorSum : Real
  closedChannelFactorizationResidual : Real
  nsnsExchange : Real
  rrExchange : Real
  netForce : Real
  kineticNormalization : Real
  annulusSourceStrength : Real
  alphaPrime : Real
  rrNormalizationValue : Real
  linkingFlux : Real
  magneticSourceStrength : Real
  diracQuantum : Int
  functionalAssignmentResidual : Real
  intrinsicConjectureCount : Nat
  intrinsicEstablishmentResidual : Real
  normalizationAlphaPrime : Real
  expectedTwoBraneCharge : Real
  inferredTwoBraneKineticNormalization : Real
  conflictingTwoBraneKineticNormalization : Real
  normalizationExpectationCount : Nat
  normalizationEstablishmentResidual : Real
  topFormDerivative : Real
  topFormValue : Real
  topFormCoefficient : Real
  topFormContribution : Real
  quantizationQuestionCount : Nat
  quantizationEstablishmentResidual : Real
  fourDimensionalResolutionResidual : Real

def HasMixedBoundaryConstructionAt
    (readout : ReducedDbraneChargeReadout) : Prop :=
  readout.neumannDirectionCount = readout.spatialDimension + 1 ∧
    readout.dirichletDirectionCount = 9 - readout.spatialDimension ∧
      readout.neumannDirectionCount + readout.dirichletDirectionCount = 10 ∧
        readout.rrPotentialRank = readout.spatialDimension + 1 ∧
          readout.rrFieldStrengthRank = readout.rrPotentialRank + 1 ∧
            readout.spatialDimension + readout.magneticDualDimension = 6

def HasBPSEvidenceAt (readout : ReducedDbraneChargeReadout) : Prop :=
  HasMixedBoundaryConstructionAt readout ∧
    readout.bulkSuperchargeCount = 2 ∧
      readout.preservedSuperchargeCount = 1 ∧
        readout.transverseCollectiveModeCount =
          readout.dirichletDirectionCount ∧
          0 < readout.stringCoupling ∧
            readout.diskTension * readout.stringCoupling = 1 ∧
              readout.bpsCalculationResidual = 0

def HasDirectBoundarySourceAt
    (readout : ReducedDbraneChargeReadout) : Prop :=
  HasMixedBoundaryConstructionAt readout ∧
    readout.boundarySourceStrength ≠ 0 ∧
      readout.boundarySourceResidual = 0

def HasOpenChannelCancellationAt
    (readout : ReducedDbraneChargeReadout) : Prop :=
  readout.rSectorContribution + readout.nsSectorContribution +
      readout.nsParityContribution = readout.oscillatorSum ∧
    readout.oscillatorSum = 0

def HasClosedChannelFactorizationAt
    (readout : ReducedDbraneChargeReadout) : Prop :=
  readout.closedChannelFactorizationResidual = 0 ∧
    readout.nsnsExchange + readout.rrExchange = readout.netForce ∧
      readout.netForce = 0 ∧
        readout.nsnsExchange ≠ 0 ∧ readout.rrExchange ≠ 0

def HasRRNormalizationAt (readout : ReducedDbraneChargeReadout) : Prop :=
  HasClosedChannelFactorizationAt readout ∧
    0 < readout.alphaPrime ∧
      0 < readout.kineticNormalization ∧
        readout.annulusSourceStrength ^ 2 /
            readout.kineticNormalization = readout.rrNormalizationValue ∧
          readout.rrNormalizationValue =
            2 * Real.pi *
              (4 * Real.pi ^ 2 * readout.alphaPrime) ^
                (3 - readout.spatialDimension)

def HasMinimalDiracPairingAt
    (readout : ReducedDbraneChargeReadout) : Prop :=
  HasMixedBoundaryConstructionAt readout ∧
    0 < readout.kineticNormalization ∧
      readout.linkingFlux =
        readout.annulusSourceStrength / readout.kineticNormalization ∧
        readout.magneticSourceStrength * readout.linkingFlux =
          2 * Real.pi * (readout.diracQuantum : Real) ∧
          readout.diracQuantum = 1

def HasFunctionalChargeAssignmentAt
    (readout : ReducedDbraneChargeReadout) : Prop :=
  HasDirectBoundarySourceAt readout ∧
    readout.functionalAssignmentResidual = 0

def HasEstablishedIntrinsicSourceAt
    (readout : ReducedDbraneChargeReadout) : Prop :=
  readout.intrinsicEstablishmentResidual = 0

def HasExpectedIndividualNormalizationAt
    (readout : ReducedDbraneChargeReadout) : Prop :=
  0 < readout.normalizationAlphaPrime ∧
    readout.expectedTwoBraneCharge * readout.normalizationAlphaPrime =
      2 * Real.pi ∧
      readout.inferredTwoBraneKineticNormalization *
          (2 * Real.pi * readout.normalizationAlphaPrime ^ 3) = 1 ∧
        2 * readout.conflictingTwoBraneKineticNormalization =
          readout.inferredTwoBraneKineticNormalization ∧
          readout.normalizationExpectationCount = 1

def HasEstablishedIndividualNormalizationAt
    (readout : ReducedDbraneChargeReadout) : Prop :=
  readout.normalizationEstablishmentResidual = 0

def HasConstantPositiveTopFormAt
    (readout : ReducedDbraneChargeReadout) : Prop :=
  readout.topFormDerivative = 0 ∧
    readout.topFormValue ≠ 0 ∧
      0 < readout.topFormCoefficient ∧
        readout.topFormContribution =
          readout.topFormCoefficient * readout.topFormValue ^ 2 ∧
          readout.quantizationQuestionCount = 1 ∧
            readout.fourDimensionalResolutionResidual ≠ 0

def HasEstablishedFluxQuantizationAt
    (readout : ReducedDbraneChargeReadout) : Prop :=
  readout.quantizationEstablishmentResidual = 0

def completeReducedDbraneChargeReadout : ReducedDbraneChargeReadout where
  spatialDimension := 3
  magneticDualDimension := 3
  neumannDirectionCount := 4
  dirichletDirectionCount := 6
  rrPotentialRank := 4
  rrFieldStrengthRank := 5
  bulkSuperchargeCount := 2
  preservedSuperchargeCount := 1
  transverseCollectiveModeCount := 6
  stringCoupling := 1
  diskTension := 1
  bpsCalculationResidual := 0
  boundarySourceStrength := 2 * Real.pi
  boundarySourceResidual := 0
  rSectorContribution := -2
  nsSectorContribution := 1
  nsParityContribution := 1
  oscillatorSum := 0
  closedChannelFactorizationResidual := 0
  nsnsExchange := 1
  rrExchange := -1
  netForce := 0
  kineticNormalization := 2 * Real.pi
  annulusSourceStrength := 2 * Real.pi
  alphaPrime := 1
  rrNormalizationValue := 2 * Real.pi
  linkingFlux := 1
  magneticSourceStrength := 2 * Real.pi
  diracQuantum := 1
  functionalAssignmentResidual := 0
  intrinsicConjectureCount := 1
  intrinsicEstablishmentResidual := 1
  normalizationAlphaPrime := 1
  expectedTwoBraneCharge := 2 * Real.pi
  inferredTwoBraneKineticNormalization := 1 / (2 * Real.pi)
  conflictingTwoBraneKineticNormalization := 1 / (4 * Real.pi)
  normalizationExpectationCount := 1
  normalizationEstablishmentResidual := 1
  topFormDerivative := 0
  topFormValue := 1
  topFormCoefficient := 1
  topFormContribution := 1
  quantizationQuestionCount := 1
  quantizationEstablishmentResidual := 1
  fourDimensionalResolutionResidual := 1

theorem complete_reduced_dbrane_charge_readout_realizes_source_boundaries :
    HasBPSEvidenceAt completeReducedDbraneChargeReadout ∧
      HasDirectBoundarySourceAt completeReducedDbraneChargeReadout ∧
        HasOpenChannelCancellationAt completeReducedDbraneChargeReadout ∧
          HasClosedChannelFactorizationAt completeReducedDbraneChargeReadout ∧
            HasRRNormalizationAt completeReducedDbraneChargeReadout ∧
              HasMinimalDiracPairingAt completeReducedDbraneChargeReadout ∧
                HasFunctionalChargeAssignmentAt
                    completeReducedDbraneChargeReadout ∧
                  HasExpectedIndividualNormalizationAt
                    completeReducedDbraneChargeReadout ∧
                    HasConstantPositiveTopFormAt
                      completeReducedDbraneChargeReadout := by
  norm_num [HasBPSEvidenceAt, HasMixedBoundaryConstructionAt,
    HasDirectBoundarySourceAt, HasOpenChannelCancellationAt,
    HasClosedChannelFactorizationAt, HasRRNormalizationAt,
    HasMinimalDiracPairingAt, HasFunctionalChargeAssignmentAt,
    HasExpectedIndividualNormalizationAt, HasConstantPositiveTopFormAt,
    completeReducedDbraneChargeReadout, Real.pi_ne_zero, Real.pi_pos]
  all_goals field_simp
  all_goals norm_num

def bpsWithoutBoundarySource : ReducedDbraneChargeReadout :=
  { completeReducedDbraneChargeReadout with
      boundarySourceStrength := 0
      boundarySourceResidual := 1 }

theorem bps_scaling_evidence_does_not_by_itself_establish_rr_source :
    HasBPSEvidenceAt bpsWithoutBoundarySource ∧
      ¬HasDirectBoundarySourceAt bpsWithoutBoundarySource := by
  norm_num [HasBPSEvidenceAt, HasMixedBoundaryConstructionAt,
    HasDirectBoundarySourceAt, bpsWithoutBoundarySource,
    completeReducedDbraneChargeReadout]

def directBoundaryWithoutBPS : ReducedDbraneChargeReadout :=
  { completeReducedDbraneChargeReadout with
      preservedSuperchargeCount := 0
      bpsCalculationResidual := 1 }

theorem direct_boundary_source_does_not_require_bps_evidence :
    HasDirectBoundarySourceAt directBoundaryWithoutBPS ∧
      ¬HasBPSEvidenceAt directBoundaryWithoutBPS := by
  norm_num [HasBPSEvidenceAt, HasMixedBoundaryConstructionAt,
    HasDirectBoundarySourceAt, directBoundaryWithoutBPS,
    completeReducedDbraneChargeReadout, Real.pi_ne_zero]

theorem vanishing_net_force_does_not_make_each_exchange_zero :
    HasClosedChannelFactorizationAt completeReducedDbraneChargeReadout ∧
      completeReducedDbraneChargeReadout.nsnsExchange ≠ 0 ∧
        completeReducedDbraneChargeReadout.rrExchange ≠ 0 := by
  norm_num [HasClosedChannelFactorizationAt,
    completeReducedDbraneChargeReadout]

def openCancellationWithoutClosedFactorization :
    ReducedDbraneChargeReadout :=
  { completeReducedDbraneChargeReadout with
      closedChannelFactorizationResidual := 1
      nsnsExchange := 0
      rrExchange := 0 }

theorem open_channel_vanishing_does_not_supply_closed_channel_factorization :
    HasOpenChannelCancellationAt openCancellationWithoutClosedFactorization ∧
      ¬HasClosedChannelFactorizationAt
          openCancellationWithoutClosedFactorization ∧
        ¬HasRRNormalizationAt openCancellationWithoutClosedFactorization := by
  norm_num [HasOpenChannelCancellationAt, HasClosedChannelFactorizationAt,
    HasRRNormalizationAt, openCancellationWithoutClosedFactorization,
    completeReducedDbraneChargeReadout]

def distinctIndividualChargeReadout : ReducedDbraneChargeReadout :=
  { completeReducedDbraneChargeReadout with
      annulusSourceStrength := 4 * Real.pi
      linkingFlux := 2
      magneticSourceStrength := Real.pi }

theorem fixed_charge_product_does_not_determine_individual_charges :
    HasMinimalDiracPairingAt completeReducedDbraneChargeReadout ∧
      HasMinimalDiracPairingAt distinctIndividualChargeReadout ∧
        completeReducedDbraneChargeReadout.annulusSourceStrength *
              completeReducedDbraneChargeReadout.magneticSourceStrength /
            completeReducedDbraneChargeReadout.kineticNormalization =
          distinctIndividualChargeReadout.annulusSourceStrength *
              distinctIndividualChargeReadout.magneticSourceStrength /
            distinctIndividualChargeReadout.kineticNormalization ∧
          completeReducedDbraneChargeReadout.annulusSourceStrength ≠
            distinctIndividualChargeReadout.annulusSourceStrength := by
  norm_num [HasMinimalDiracPairingAt, HasMixedBoundaryConstructionAt,
    distinctIndividualChargeReadout, completeReducedDbraneChargeReadout,
    Real.pi_ne_zero, Real.pi_pos]
  all_goals field_simp
  all_goals norm_num

theorem functional_charge_assignment_does_not_establish_intrinsic_identity :
    HasFunctionalChargeAssignmentAt completeReducedDbraneChargeReadout ∧
      completeReducedDbraneChargeReadout.intrinsicConjectureCount = 1 ∧
        ¬HasEstablishedIntrinsicSourceAt
            completeReducedDbraneChargeReadout := by
  norm_num [HasFunctionalChargeAssignmentAt, HasDirectBoundarySourceAt,
    HasMixedBoundaryConstructionAt, HasEstablishedIntrinsicSourceAt,
    completeReducedDbraneChargeReadout, Real.pi_ne_zero]

theorem expected_individual_normalization_is_not_established_normalization :
    HasExpectedIndividualNormalizationAt
        completeReducedDbraneChargeReadout ∧
      ¬HasEstablishedIndividualNormalizationAt
          completeReducedDbraneChargeReadout := by
  norm_num [HasExpectedIndividualNormalizationAt,
    HasEstablishedIndividualNormalizationAt,
    completeReducedDbraneChargeReadout, Real.pi_ne_zero]
  all_goals field_simp
  all_goals norm_num

theorem constant_top_form_does_not_establish_flux_quantization :
    HasConstantPositiveTopFormAt completeReducedDbraneChargeReadout ∧
      ¬HasEstablishedFluxQuantizationAt
          completeReducedDbraneChargeReadout := by
  norm_num [HasConstantPositiveTopFormAt, HasEstablishedFluxQuantizationAt,
    completeReducedDbraneChargeReadout]

end Countermodels

end PaperFramework

end PhysicsLogic.Papers.Polchinski1995
