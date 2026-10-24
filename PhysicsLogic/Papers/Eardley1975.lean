import PhysicsLogic.Paradigm.EquivalencePrinciples
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Framework.BodyDependentSelfGravityResponse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Eardley's 1975 Binary-Pulsar Letter

This module parses Douglas Eardley's original calculation of two
Dicke-Brans-Jordan effects in a compact binary: sensitivity-dependent dipole
gravitational radiation and a true orbital variation of a pulsar clock.

The generalized EIH action, field equations, weak-orbit expansion,
Tolman-Oppenheimer-Volkoff scaling, neutron-star model values, black-hole
thermodynamic argument, radiation formula, and pulsar-timing estimates remain
explicit proposition-valued hypotheses.  Lean checks how those outputs support
the paper's qualified observational conclusions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Eardley1975

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm

universe u

structure BinaryPulsarTypes where
  Body : Type u
  Theory : Type u
  ScalarField : Type u
  GravitationalConstant : Type u
  MassFunction : Type u
  Action : Type u
  EquationSet : Type u
  Sensitivity : Type u
  Binary : Type u
  Orbit : Type u
  Radiation : Type u
  Clock : Type u
  Period : Type u
  Effect : Type u
  Regime : Type u
  CouplingParameter : Type u
  Observation : Type u
  StructureQuantity : Type u

inductive EardleySelfGravityTheory where
  | dickeBransJordanCompactBinary
deriving DecidableEq, Repr

inductive EardleySelfGravityWorld where
  | psr1913LikeCompactBinary
deriving DecidableEq, Repr

/-- Eardley's paper-local source of body-dependent gravitational response. -/
inductive EardleySelfGravityDerivation where
  | fieldDependentMassCompactSensitivityAndScalarDipoleRadiation
deriving DecidableEq, Repr

/--
Original journal p. L60, equations (8)-(9), as a selected real-valued
readout of Eardley's compact-body sensitivity. The logarithmic derivatives
and fixed-baryon-number TOV scaling remain imported mathematics; this readout
keeps their printed relation from collapsing into a named sensitivity.
-/
structure SensitivityFormulaReadout where
  sensitivityValue : Real
  logarithmicMassDerivativeWithScalarValue : Real
  logarithmicMassDerivativeWithGValue : Real
  scalarFieldValue : Real
  gravitationalConstantValue : Real
  baryonNumberValue : Real
  massValue : Real
  fixedGMassDerivativeWithBaryonNumberValue : Real

namespace SensitivityFormulaReadout

/--
The logarithmic derivatives in equation (8) and the ratio `N / M` in
equation (9) are attached to positive physical values. The derivative
readouts themselves remain unrestricted real outputs of the imported compact
star calculation.
-/
def FormulaDomainAt
    (readout : SensitivityFormulaReadout) : Prop :=
  0 < readout.scalarFieldValue /\
    0 < readout.gravitationalConstantValue /\
      0 < readout.baryonNumberValue /\
        0 < readout.massValue

/--
Journal p. L60, equation (8):
`s_A = 2 d ln M_A / d ln phi = -2 d ln M_A / d ln G`.
-/
def EquationEightAt
    (readout : SensitivityFormulaReadout) : Prop :=
  readout.sensitivityValue =
      2 * readout.logarithmicMassDerivativeWithScalarValue /\
    readout.sensitivityValue =
      -2 * readout.logarithmicMassDerivativeWithGValue

/--
Journal p. L60, equation (9):
`s = 3 [1 - (N / M) (dM / dN)_G]`.
-/
def EquationNineAt
    (readout : SensitivityFormulaReadout) : Prop :=
  readout.sensitivityValue =
    3 * (1 - readout.baryonNumberValue / readout.massValue *
      readout.fixedGMassDerivativeWithBaryonNumberValue)

def SourceFormulaAt
    (readout : SensitivityFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationEightAt /\
      readout.EquationNineAt

/--
Equations (8)-(9) retain both logarithmic-response descriptions of the same
sensitivity and the fixed-baryon-number stellar-structure expression.
-/
theorem equations_eight_and_nine_retain_mass_response_bridge
    (readout : SensitivityFormulaReadout)
    (formulas : readout.SourceFormulaAt) :
    2 * readout.logarithmicMassDerivativeWithScalarValue =
        -2 * readout.logarithmicMassDerivativeWithGValue /\
      readout.sensitivityValue =
        3 * (1 - readout.baryonNumberValue / readout.massValue *
          readout.fixedGMassDerivativeWithBaryonNumberValue) := by
  rcases formulas with ⟨_domain, equationEight, equationNine⟩
  exact ⟨equationEight.1.symm.trans equationEight.2, equationNine⟩

namespace Countermodels

def NamedNeutronStarSensitivityAt
    (readout : SensitivityFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationEightAt /\
      0 < readout.sensitivityValue /\
        readout.sensitivityValue < 1

noncomputable def wrongNamedNeutronStarSensitivity : SensitivityFormulaReadout where
  sensitivityValue := 1 / 2
  logarithmicMassDerivativeWithScalarValue := 1 / 4
  logarithmicMassDerivativeWithGValue := -1 / 4
  scalarFieldValue := 1
  gravitationalConstantValue := 1
  baryonNumberValue := 1
  massValue := 1
  fixedGMassDerivativeWithBaryonNumberValue := 0

/--
A sensitivity relation with the right name can satisfy equation (8) while
failing equation (9): the selected sensitivity is one half but the fixed-baryon
TOV expression is three.
-/
theorem
    named_neutron_star_sensitivity_does_not_supply_equations_eight_and_nine :
    NamedNeutronStarSensitivityAt wrongNamedNeutronStarSensitivity /\
      wrongNamedNeutronStarSensitivity.EquationEightAt /\
        ¬wrongNamedNeutronStarSensitivity.SourceFormulaAt := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [NamedNeutronStarSensitivityAt, FormulaDomainAt,
      EquationEightAt, wrongNamedNeutronStarSensitivity]
  · norm_num [EquationEightAt, wrongNamedNeutronStarSensitivity]
  intro formulas
  have equationNine := formulas.2.2
  norm_num [EquationNineAt, wrongNamedNeutronStarSensitivity]
    at equationNine

end Countermodels

end SensitivityFormulaReadout

/-- The seven original neutron-star rows on journal p. L60, Table 1. -/
inductive NeutronStarTableRow where
  | mass0132
  | mass0167
  | mass0244
  | mass0424
  | mass0516
  | mass125
  | maximumMass141
deriving DecidableEq, Repr

namespace NeutronStarTableRow

noncomputable def massSolarValue : NeutronStarTableRow → Real
  | .mass0132 => 132 / 1000
  | .mass0167 => 167 / 1000
  | .mass0244 => 244 / 1000
  | .mass0424 => 424 / 1000
  | .mass0516 => 516 / 1000
  | .mass125 => 125 / 100
  | .maximumMass141 => 141 / 100

noncomputable def sensitivityValue : NeutronStarTableRow → Real
  | .mass0132 => 1 / 100
  | .mass0167 => 2 / 100
  | .mass0244 => 5 / 100
  | .mass0424 => 10 / 100
  | .mass0516 => 13 / 100
  | .mass125 => 49 / 100
  | .maximumMass141 => 78 / 100

theorem every_printed_neutron_star_has_positive_subunit_sensitivity
    (row : NeutronStarTableRow) :
    0 < row.massSolarValue /\
      0 < row.sensitivityValue /\
        row.sensitivityValue < 1 := by
  cases row <;> norm_num [massSolarValue, sensitivityValue]

theorem source_table_retains_selected_and_maximum_mass_rows :
    massSolarValue .mass125 = 125 / 100 /\
      sensitivityValue .mass125 = 49 / 100 /\
        massSolarValue .maximumMass141 = 141 / 100 /\
          sensitivityValue .maximumMass141 = 78 / 100 := by
  norm_num [massSolarValue, sensitivityValue]

end NeutronStarTableRow

/--
Journal pp. L60-L61: equation (7), the scalar mass printed immediately
before equation (10), the center-of-mass dipole, the reduced mass, and the
complete eccentric-orbit fractional period-decay formula (10).
-/
structure ScalarDipoleFormulaReadout where
  couplingOmegaValue : Real
  firstInertialMassSolarValue : Real
  secondInertialMassSolarValue : Real
  firstSensitivityValue : Real
  secondSensitivityValue : Real
  firstScalarMassSolarValue : Real
  secondScalarMassSolarValue : Real
  modifiedForceFactorValue : Real
  firstCenterOfMassPositionValue : Real
  secondCenterOfMassPositionValue : Real
  scalarDipoleMomentValue : Real
  reducedMassSolarValue : Real
  orbitalPeriodHoursValue : Real
  orbitalEccentricityValue : Real
  fractionalOrbitalDecayPerYearValue : Real

namespace ScalarDipoleFormulaReadout

def FormulaDomainAt
    (readout : ScalarDipoleFormulaReadout) : Prop :=
  0 < 2 * readout.couplingOmegaValue + 4 /\
    0 < readout.firstInertialMassSolarValue /\
      0 < readout.secondInertialMassSolarValue /\
        0 < readout.orbitalPeriodHoursValue /\
          0 ≤ readout.orbitalEccentricityValue /\
            readout.orbitalEccentricityValue < 1 /\
              readout.firstCenterOfMassPositionValue ≠
                readout.secondCenterOfMassPositionValue

/-- Original equation (7), including the indispensable s_A*s_B term. -/
def EquationSevenPairForceFactorAt
    (readout : ScalarDipoleFormulaReadout) : Prop :=
  readout.modifiedForceFactorValue =
    1 -
      (readout.firstSensitivityValue + readout.secondSensitivityValue -
        readout.firstSensitivityValue * readout.secondSensitivityValue) /
        (2 * readout.couplingOmegaValue + 4)

/-- Source scalar mass: M_s = (1 - s) M / (2 omega + 4). -/
def ScalarMassFormulaAt
    (readout : ScalarDipoleFormulaReadout) : Prop :=
  readout.firstScalarMassSolarValue =
      (1 - readout.firstSensitivityValue) *
        readout.firstInertialMassSolarValue /
          (2 * readout.couplingOmegaValue + 4) /\
    readout.secondScalarMassSolarValue =
      (1 - readout.secondSensitivityValue) *
        readout.secondInertialMassSolarValue /
          (2 * readout.couplingOmegaValue + 4)

def CenterOfInertialMassFrameAt
    (readout : ScalarDipoleFormulaReadout) : Prop :=
  readout.firstInertialMassSolarValue *
        readout.firstCenterOfMassPositionValue +
      readout.secondInertialMassSolarValue *
        readout.secondCenterOfMassPositionValue = 0

def ScalarDipoleMomentFormulaAt
    (readout : ScalarDipoleFormulaReadout) : Prop :=
  readout.scalarDipoleMomentValue =
    readout.firstScalarMassSolarValue *
        readout.firstCenterOfMassPositionValue +
      readout.secondScalarMassSolarValue *
        readout.secondCenterOfMassPositionValue

def ReducedMassFormulaAt
    (readout : ScalarDipoleFormulaReadout) : Prop :=
  readout.reducedMassSolarValue =
    readout.firstInertialMassSolarValue *
        readout.secondInertialMassSolarValue /
      (readout.firstInertialMassSolarValue +
        readout.secondInertialMassSolarValue)

noncomputable def eccentricityEnhancementValue
    (readout : ScalarDipoleFormulaReadout) : Real :=
  (1 + readout.orbitalEccentricityValue ^ 2 / 2) /
    ((1 - readout.orbitalEccentricityValue ^ 2) ^ 2 *
      Real.sqrt (1 - readout.orbitalEccentricityValue ^ 2))

/--
Original equation (10), with period in hours, reduced mass in solar masses,
and the reported inverse-year normalization.
-/
noncomputable def EquationTenOrbitalDecayAt
    (readout : ScalarDipoleFormulaReadout) : Prop :=
  readout.fractionalOrbitalDecayPerYearValue =
    -((readout.firstSensitivityValue -
          readout.secondSensitivityValue) ^ 2 / 34000 *
        (16 / (2 * readout.couplingOmegaValue + 4)) *
          readout.reducedMassSolarValue *
            (1 / readout.orbitalPeriodHoursValue ^ 2) *
              readout.eccentricityEnhancementValue)

noncomputable def SourceFormulaAt
    (readout : ScalarDipoleFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationSevenPairForceFactorAt /\
      readout.ScalarMassFormulaAt /\
        readout.CenterOfInertialMassFrameAt /\
          readout.ScalarDipoleMomentFormulaAt /\
            readout.ReducedMassFormulaAt /\
              readout.EquationTenOrbitalDecayAt

theorem coupling_six_normalizes_scalar_radiation_factor
    (readout : ScalarDipoleFormulaReadout)
    (coupling : readout.couplingOmegaValue = 6) :
    16 / (2 * readout.couplingOmegaValue + 4) = (1 : Real) := by
  rw [coupling]
  norm_num

theorem equal_sensitivities_cancel_center_of_mass_scalar_dipole
    (readout : ScalarDipoleFormulaReadout)
    (formulas : readout.SourceFormulaAt)
    (equal : readout.firstSensitivityValue =
      readout.secondSensitivityValue) :
    readout.scalarDipoleMomentValue = 0 := by
  obtain ⟨_, _, scalar, center, dipole, _, _⟩ := formulas
  unfold ScalarMassFormulaAt at scalar
  unfold CenterOfInertialMassFrameAt at center
  unfold ScalarDipoleMomentFormulaAt at dipole
  rw [scalar.1, scalar.2, equal] at dipole
  calc
    readout.scalarDipoleMomentValue =
        (1 - readout.secondSensitivityValue) /
            (2 * readout.couplingOmegaValue + 4) *
          (readout.firstInertialMassSolarValue *
              readout.firstCenterOfMassPositionValue +
            readout.secondInertialMassSolarValue *
              readout.secondCenterOfMassPositionValue) := by
                rw [dipole]
                ring
    _ = 0 := by rw [center]; ring

theorem unequal_sensitivities_give_nonzero_center_of_mass_scalar_dipole
    (readout : ScalarDipoleFormulaReadout)
    (formulas : readout.SourceFormulaAt)
    (different : readout.firstSensitivityValue ≠
      readout.secondSensitivityValue) :
    readout.scalarDipoleMomentValue ≠ 0 := by
  obtain ⟨domain, _, scalar, center, dipole, _, _⟩ := formulas
  obtain ⟨coupling, firstMass, secondMass, _, _, _, separated⟩ := domain
  unfold ScalarMassFormulaAt at scalar
  unfold CenterOfInertialMassFrameAt at center
  unfold ScalarDipoleMomentFormulaAt at dipole
  have secondContribution :
      readout.secondInertialMassSolarValue *
          readout.secondCenterOfMassPositionValue =
        -(readout.firstInertialMassSolarValue *
          readout.firstCenterOfMassPositionValue) := by
    linarith [center]
  have sourceIdentity :
      readout.scalarDipoleMomentValue =
        (readout.secondSensitivityValue - readout.firstSensitivityValue) *
            readout.firstInertialMassSolarValue *
              readout.firstCenterOfMassPositionValue /
                (2 * readout.couplingOmegaValue + 4) := by
    rw [scalar.1, scalar.2] at dipole
    calc
      readout.scalarDipoleMomentValue =
          ((1 - readout.firstSensitivityValue) *
              (readout.firstInertialMassSolarValue *
                readout.firstCenterOfMassPositionValue) +
            (1 - readout.secondSensitivityValue) *
              (readout.secondInertialMassSolarValue *
                readout.secondCenterOfMassPositionValue)) /
            (2 * readout.couplingOmegaValue + 4) := by
              rw [dipole]
              ring
      _ = _ := by
        rw [secondContribution]
        ring
  intro vanishing
  rw [sourceIdentity] at vanishing
  have nonzeroCoupling : 2 * readout.couplingOmegaValue + 4 ≠ 0 :=
    ne_of_gt coupling
  field_simp [nonzeroCoupling] at vanishing
  have nonzeroSensitivity :
      readout.secondSensitivityValue - readout.firstSensitivityValue ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm different)
  have numeratorVanishing :
      (readout.secondSensitivityValue - readout.firstSensitivityValue) *
          readout.firstInertialMassSolarValue *
            readout.firstCenterOfMassPositionValue = 0 := by
    simpa using vanishing
  have firstPositionZero : readout.firstCenterOfMassPositionValue = 0 := by
    rcases mul_eq_zero.mp numeratorVanishing with firstFactor | position
    · rcases mul_eq_zero.mp firstFactor with sensitivity | mass
      · exact (nonzeroSensitivity sensitivity).elim
      · exact ((ne_of_gt firstMass) mass).elim
    · exact position
  have secondContributionZero :
      readout.secondInertialMassSolarValue *
        readout.secondCenterOfMassPositionValue = 0 := by
    simpa [firstPositionZero] using center
  have secondPositionZero : readout.secondCenterOfMassPositionValue = 0 :=
    (mul_eq_zero.mp secondContributionZero).resolve_left (ne_of_gt secondMass)
  exact separated (firstPositionZero.trans secondPositionZero.symm)

theorem equal_sensitivities_cancel_scalar_dipole_period_decay
    (readout : ScalarDipoleFormulaReadout)
    (formulas : readout.SourceFormulaAt)
    (equal : readout.firstSensitivityValue =
      readout.secondSensitivityValue) :
    readout.fractionalOrbitalDecayPerYearValue = 0 := by
  have decay := formulas.2.2.2.2.2.2
  unfold EquationTenOrbitalDecayAt at decay
  rw [equal] at decay
  norm_num at decay
  exact decay

theorem unequal_sensitivities_make_scalar_dipole_period_decay_negative
    (readout : ScalarDipoleFormulaReadout)
    (formulas : readout.SourceFormulaAt)
    (different : readout.firstSensitivityValue ≠
      readout.secondSensitivityValue) :
    readout.fractionalOrbitalDecayPerYearValue < 0 := by
  obtain ⟨domain, _, _, _, _, reduced, decay⟩ := formulas
  obtain ⟨coupling, firstMass, secondMass, period, eccentricityNonnegative,
    eccentricityBelowOne, _separated⟩ := domain
  have positiveSquaredDifference :
      0 < (readout.firstSensitivityValue -
        readout.secondSensitivityValue) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr different)
  unfold ReducedMassFormulaAt at reduced
  have positiveReducedMass : 0 < readout.reducedMassSolarValue := by
    rw [reduced]
    positivity
  have positiveEccentricityBase :
      0 < 1 - readout.orbitalEccentricityValue ^ 2 := by
    have positiveSum : 0 < 1 + readout.orbitalEccentricityValue := by
      linarith
    have product :=
      mul_pos (sub_pos.mpr eccentricityBelowOne) positiveSum
    nlinarith
  have positiveEnhancement : 0 < readout.eccentricityEnhancementValue := by
    unfold eccentricityEnhancementValue
    apply div_pos
    · positivity
    · exact
        mul_pos (sq_pos_of_pos positiveEccentricityBase)
          (Real.sqrt_pos.2 positiveEccentricityBase)
  unfold EquationTenOrbitalDecayAt at decay
  rw [decay]
  exact neg_lt_zero.mpr (by positivity)

theorem unit_sensitivity_gives_zero_scalar_mass
    (readout : ScalarDipoleFormulaReadout)
    (formulas : readout.SourceFormulaAt)
    (blackHole : readout.secondSensitivityValue = 1) :
    readout.secondScalarMassSolarValue = 0 := by
  simpa [blackHole] using formulas.2.2.1.2

end ScalarDipoleFormulaReadout

/--
The original, separately rounded PSR 1913+16 estimate on journal p. L61,
including the observed period, mass function, and eccentricity.
-/
structure PsrDipoleEstimateFormulaReadout where
  firstSensitivityValue : Real
  secondSensitivityValue : Real
  couplingOmegaValue : Real
  reducedMassSolarValue : Real
  observedOrbitalPeriodHoursValue : Real
  observedMassFunctionSolarValue : Real
  observedOrbitalEccentricityValue : Real
  fractionalOrbitalDecayPerYearValue : Real

namespace PsrDipoleEstimateFormulaReadout

def FormulaDomainAt
    (readout : PsrDipoleEstimateFormulaReadout) : Prop :=
  0 < 2 * readout.couplingOmegaValue + 4 /\
    0 < readout.reducedMassSolarValue

def ReportedObservationAt
    (readout : PsrDipoleEstimateFormulaReadout) : Prop :=
  readout.observedOrbitalPeriodHoursValue = 31 / 4 /\
    readout.observedMassFunctionSolarValue = 13 / 100 /\
      readout.observedOrbitalEccentricityValue = 123 / 200

/--
Equation (11) is the independently rounded 5.2*10^5 year PSR estimate,
not an exact algebraic identity with the unrounded equation-(10) coefficient.
-/
def EquationElevenPsrDecayAt
    (readout : PsrDipoleEstimateFormulaReadout) : Prop :=
  readout.fractionalOrbitalDecayPerYearValue =
    -((readout.firstSensitivityValue -
          readout.secondSensitivityValue) ^ 2 / 520000 *
        (16 / (2 * readout.couplingOmegaValue + 4)) *
          readout.reducedMassSolarValue)

def SourceFormulaAt
    (readout : PsrDipoleEstimateFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.ReportedObservationAt /\
      readout.EquationElevenPsrDecayAt

theorem identical_psr_sensitivities_cancel_reported_dipole_decay
    (readout : PsrDipoleEstimateFormulaReadout)
    (source : readout.SourceFormulaAt)
    (equal : readout.firstSensitivityValue =
      readout.secondSensitivityValue) :
    readout.fractionalOrbitalDecayPerYearValue = 0 := by
  have decay := source.2.2
  unfold EquationElevenPsrDecayAt at decay
  rw [equal] at decay
  norm_num at decay
  exact decay

theorem distinct_psr_sensitivities_give_negative_reported_decay
    (readout : PsrDipoleEstimateFormulaReadout)
    (source : readout.SourceFormulaAt)
    (different : readout.firstSensitivityValue ≠
      readout.secondSensitivityValue) :
    readout.fractionalOrbitalDecayPerYearValue < 0 := by
  obtain ⟨⟨positiveCoupling, positiveMass⟩, _, decay⟩ := source
  have positiveSquaredDifference :
      0 < (readout.firstSensitivityValue -
        readout.secondSensitivityValue) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr different)
  unfold EquationElevenPsrDecayAt at decay
  rw [decay]
  exact neg_lt_zero.mpr (by positivity)

end PsrDipoleEstimateFormulaReadout

/--
The actual local-gravity and intrinsic pulsar-clock equations (12)-(14).
The selected positive cube root and inclination sine are imported physical
readouts rather than locally reconstructed stellar mathematics.
-/
structure PulsarClockFormulaReadout where
  couplingOmegaValue : Real
  pulsarMassSolarValue : Real
  companionMassSolarValue : Real
  companionSensitivityValue : Real
  orbitalInclinationSineValue : Real
  totalMassSolarCubeRootValue : Real
  fractionalLocalGravityVariationValue : Real
  logarithmicInertiaDerivativeWithGValue : Real
  logarithmicInertiaDerivativeWithBaryonNumberValue : Real
  fractionalPulsePeriodVariationValue : Real

namespace PulsarClockFormulaReadout

def FormulaDomainAt
    (readout : PulsarClockFormulaReadout) : Prop :=
  0 < 2 * readout.couplingOmegaValue + 4 /\
    0 < readout.pulsarMassSolarValue /\
      0 < readout.companionMassSolarValue /\
        0 < readout.orbitalInclinationSineValue /\
          readout.orbitalInclinationSineValue ≤ 1 /\
            0 ≤ readout.companionSensitivityValue /\
              readout.companionSensitivityValue ≤ 1 /\
                0 < readout.totalMassSolarCubeRootValue /\
                  readout.totalMassSolarCubeRootValue ^ 3 =
                    readout.pulsarMassSolarValue +
                      readout.companionMassSolarValue

/--
Equation (12), with its 1.3*10^-7 coefficient, companion factor 1-s_2,
inclination denominator, positive total-mass cube root, and coupling factor.
-/
def EquationTwelveLocalGravityVariationAt
    (readout : PulsarClockFormulaReadout) : Prop :=
  readout.fractionalLocalGravityVariationValue =
    (13 / 100000000 : Real) *
      (16 / (2 * readout.couplingOmegaValue + 4)) *
        ((1 - readout.companionSensitivityValue) /
          readout.orbitalInclinationSineValue) *
            readout.totalMassSolarCubeRootValue

/-- Both equalities in equation (13), including the signed pulse variation. -/
def EquationThirteenPulsePeriodResponseAt
    (readout : PulsarClockFormulaReadout) : Prop :=
  -readout.fractionalPulsePeriodVariationValue =
      -readout.fractionalLocalGravityVariationValue *
        readout.logarithmicInertiaDerivativeWithGValue /\
    -readout.fractionalPulsePeriodVariationValue =
      readout.fractionalLocalGravityVariationValue *
        (5 / 2 -
          3 / 2 *
            readout.logarithmicInertiaDerivativeWithBaryonNumberValue)

def ReportedNeutronStarInertiaBoundAt
    (readout : PulsarClockFormulaReadout) : Prop :=
  readout.logarithmicInertiaDerivativeWithBaryonNumberValue ≤ 13 / 10

def SourceFormulaAt
    (readout : PulsarClockFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationTwelveLocalGravityVariationAt /\
      readout.EquationThirteenPulsePeriodResponseAt /\
        readout.ReportedNeutronStarInertiaBoundAt

theorem equation_twelve_gives_nonnegative_local_gravity_variation
    (readout : PulsarClockFormulaReadout)
    (source : readout.SourceFormulaAt) :
    0 ≤ readout.fractionalLocalGravityVariationValue := by
  obtain ⟨domain, variation, _, _⟩ := source
  obtain ⟨coupling, _, _, inclination, _, _, sensitivityUpper, cubeRoot, _⟩ :=
    domain
  have sensitivityDifference :
      0 ≤ 1 - readout.companionSensitivityValue :=
    sub_nonneg.mpr sensitivityUpper
  unfold EquationTwelveLocalGravityVariationAt at variation
  rw [variation]
  positivity

theorem equation_thirteen_and_stellar_bound_give_equation_fourteen
    (readout : PulsarClockFormulaReadout)
    (source : readout.SourceFormulaAt) :
    readout.fractionalLocalGravityVariationValue / 2 ≤
      -readout.fractionalPulsePeriodVariationValue := by
  have gravityNonnegative :=
    readout.equation_twelve_gives_nonnegative_local_gravity_variation source
  have response := source.2.2.1.2
  have inertiaBound := source.2.2.2
  unfold ReportedNeutronStarInertiaBoundAt at inertiaBound
  unfold EquationThirteenPulsePeriodResponseAt at response
  have margin :
      0 ≤
        (5 / 2 -
          3 / 2 *
            readout.logarithmicInertiaDerivativeWithBaryonNumberValue) -
          1 / 2 := by
    linarith
  nlinarith [mul_nonneg gravityNonnegative margin]

theorem black_hole_companion_eliminates_local_gravity_and_clock_variation
    (readout : PulsarClockFormulaReadout)
    (source : readout.SourceFormulaAt)
    (blackHole : readout.companionSensitivityValue = 1) :
    readout.fractionalLocalGravityVariationValue = 0 /\
      readout.fractionalPulsePeriodVariationValue = 0 := by
  have gravity : readout.fractionalLocalGravityVariationValue = 0 := by
    simpa [EquationTwelveLocalGravityVariationAt, blackHole] using source.2.1
  have response := source.2.2.1.1
  simp [gravity] at response
  constructor
  · exact gravity
  · linarith

theorem nonblack_hole_companion_produces_positive_local_gravity_variation
    (readout : PulsarClockFormulaReadout)
    (source : readout.SourceFormulaAt)
    (nonblackHole : readout.companionSensitivityValue < 1) :
    0 < readout.fractionalLocalGravityVariationValue := by
  obtain ⟨domain, variation, _, _⟩ := source
  obtain ⟨coupling, _, _, inclination, _, _, _, cubeRoot, _⟩ := domain
  have sensitivityDifference :
      0 < 1 - readout.companionSensitivityValue :=
    sub_pos.mpr nonblackHole
  unfold EquationTwelveLocalGravityVariationAt at variation
  rw [variation]
  positivity

end PulsarClockFormulaReadout

namespace SourceFormulaCountermodels

noncomputable def physicalOrdinaryMatterPair :
    ScalarDipoleFormulaReadout where
  couplingOmegaValue := 6
  firstInertialMassSolarValue := 1
  secondInertialMassSolarValue := 2
  firstSensitivityValue := 0
  secondSensitivityValue := 0
  firstScalarMassSolarValue := 1 / 16
  secondScalarMassSolarValue := 1 / 8
  modifiedForceFactorValue := 1
  firstCenterOfMassPositionValue := 2
  secondCenterOfMassPositionValue := -1
  scalarDipoleMomentValue := 0
  reducedMassSolarValue := 2 / 3
  orbitalPeriodHoursValue := 1
  orbitalEccentricityValue := 0
  fractionalOrbitalDecayPerYearValue := 0

noncomputable def physicalUnequalCompactPair :
    ScalarDipoleFormulaReadout where
  couplingOmegaValue := 6
  firstInertialMassSolarValue := 1
  secondInertialMassSolarValue := 1
  firstSensitivityValue := 1 / 2
  secondSensitivityValue := 0
  firstScalarMassSolarValue := 1 / 32
  secondScalarMassSolarValue := 1 / 16
  modifiedForceFactorValue := 31 / 32
  firstCenterOfMassPositionValue := 1
  secondCenterOfMassPositionValue := -1
  scalarDipoleMomentValue := -(1 / 32)
  reducedMassSolarValue := 1 / 2
  orbitalPeriodHoursValue := 1
  orbitalEccentricityValue := 0
  fractionalOrbitalDecayPerYearValue := -(1 / 272000)

noncomputable def physicalIdenticalCompactPair :
    ScalarDipoleFormulaReadout :=
  { physicalUnequalCompactPair with
    secondSensitivityValue := 1 / 2
    secondScalarMassSolarValue := 1 / 32
    modifiedForceFactorValue := 61 / 64
    scalarDipoleMomentValue := 0
    fractionalOrbitalDecayPerYearValue := 0 }

noncomputable def physicalBlackHoleCompanionPair :
    ScalarDipoleFormulaReadout :=
  { physicalUnequalCompactPair with
    secondSensitivityValue := 1
    secondScalarMassSolarValue := 0
    modifiedForceFactorValue :=
      1 - ((1 / 2 + 1 - (1 / 2) * 1) / (2 * 6 + 4))
    scalarDipoleMomentValue := 1 / 32 }

noncomputable def physicalEccentricCompactPair :
    ScalarDipoleFormulaReadout :=
  { physicalUnequalCompactPair with
    orbitalEccentricityValue := 3 / 5
    fractionalOrbitalDecayPerYearValue := -(59 / 4456448) }

noncomputable def physicalPsr1913Estimate :
    PsrDipoleEstimateFormulaReadout where
  firstSensitivityValue := 1 / 2
  secondSensitivityValue := 0
  couplingOmegaValue := 6
  reducedMassSolarValue := 1 / 2
  observedOrbitalPeriodHoursValue := 31 / 4
  observedMassFunctionSolarValue := 13 / 100
  observedOrbitalEccentricityValue := 123 / 200
  fractionalOrbitalDecayPerYearValue := -(1 / 4160000)

noncomputable def physicalNonblackHolePulsarClock :
    PulsarClockFormulaReadout where
  couplingOmegaValue := 6
  pulsarMassSolarValue := 1 / 2
  companionMassSolarValue := 1 / 2
  companionSensitivityValue := 0
  orbitalInclinationSineValue := 1
  totalMassSolarCubeRootValue := 1
  fractionalLocalGravityVariationValue := 13 / 100000000
  logarithmicInertiaDerivativeWithGValue := -1
  logarithmicInertiaDerivativeWithBaryonNumberValue := 1
  fractionalPulsePeriodVariationValue := -(13 / 100000000)

noncomputable def physicalBlackHolePulsarClock :
    PulsarClockFormulaReadout :=
  { physicalNonblackHolePulsarClock with
    companionSensitivityValue := 1
    fractionalLocalGravityVariationValue := 0
    fractionalPulsePeriodVariationValue := 0 }

theorem ordinary_matter_source_scalar_dipole_is_nonvacuous :
    physicalOrdinaryMatterPair.SourceFormulaAt := by
  norm_num [ScalarDipoleFormulaReadout.SourceFormulaAt,
    ScalarDipoleFormulaReadout.FormulaDomainAt,
    ScalarDipoleFormulaReadout.EquationSevenPairForceFactorAt,
    ScalarDipoleFormulaReadout.ScalarMassFormulaAt,
    ScalarDipoleFormulaReadout.CenterOfInertialMassFrameAt,
    ScalarDipoleFormulaReadout.ScalarDipoleMomentFormulaAt,
    ScalarDipoleFormulaReadout.ReducedMassFormulaAt,
    ScalarDipoleFormulaReadout.EquationTenOrbitalDecayAt,
    ScalarDipoleFormulaReadout.eccentricityEnhancementValue,
    physicalOrdinaryMatterPair]

theorem unequal_compact_source_scalar_dipole_is_nonvacuous :
    physicalUnequalCompactPair.SourceFormulaAt := by
  norm_num [ScalarDipoleFormulaReadout.SourceFormulaAt,
    ScalarDipoleFormulaReadout.FormulaDomainAt,
    ScalarDipoleFormulaReadout.EquationSevenPairForceFactorAt,
    ScalarDipoleFormulaReadout.ScalarMassFormulaAt,
    ScalarDipoleFormulaReadout.CenterOfInertialMassFrameAt,
    ScalarDipoleFormulaReadout.ScalarDipoleMomentFormulaAt,
    ScalarDipoleFormulaReadout.ReducedMassFormulaAt,
    ScalarDipoleFormulaReadout.EquationTenOrbitalDecayAt,
    ScalarDipoleFormulaReadout.eccentricityEnhancementValue,
    physicalUnequalCompactPair]

theorem identical_compact_source_scalar_dipole_is_nonvacuous :
    physicalIdenticalCompactPair.SourceFormulaAt := by
  norm_num [ScalarDipoleFormulaReadout.SourceFormulaAt,
    ScalarDipoleFormulaReadout.FormulaDomainAt,
    ScalarDipoleFormulaReadout.EquationSevenPairForceFactorAt,
    ScalarDipoleFormulaReadout.ScalarMassFormulaAt,
    ScalarDipoleFormulaReadout.CenterOfInertialMassFrameAt,
    ScalarDipoleFormulaReadout.ScalarDipoleMomentFormulaAt,
    ScalarDipoleFormulaReadout.ReducedMassFormulaAt,
    ScalarDipoleFormulaReadout.EquationTenOrbitalDecayAt,
    ScalarDipoleFormulaReadout.eccentricityEnhancementValue,
    physicalIdenticalCompactPair, physicalUnequalCompactPair]

theorem black_hole_companion_source_scalar_dipole_is_nonvacuous :
    physicalBlackHoleCompanionPair.SourceFormulaAt := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [ScalarDipoleFormulaReadout.FormulaDomainAt,
      physicalBlackHoleCompanionPair, physicalUnequalCompactPair]
  · rfl
  · norm_num [ScalarDipoleFormulaReadout.ScalarMassFormulaAt,
      ScalarDipoleFormulaReadout.CenterOfInertialMassFrameAt,
      ScalarDipoleFormulaReadout.ScalarDipoleMomentFormulaAt,
      ScalarDipoleFormulaReadout.ReducedMassFormulaAt,
      ScalarDipoleFormulaReadout.EquationTenOrbitalDecayAt,
      ScalarDipoleFormulaReadout.eccentricityEnhancementValue,
      physicalBlackHoleCompanionPair, physicalUnequalCompactPair]
    rfl

theorem eccentric_compact_source_scalar_dipole_is_nonvacuous :
    physicalEccentricCompactPair.SourceFormulaAt := by
  norm_num [ScalarDipoleFormulaReadout.SourceFormulaAt,
    ScalarDipoleFormulaReadout.FormulaDomainAt,
    ScalarDipoleFormulaReadout.EquationSevenPairForceFactorAt,
    ScalarDipoleFormulaReadout.ScalarMassFormulaAt,
    ScalarDipoleFormulaReadout.CenterOfInertialMassFrameAt,
    ScalarDipoleFormulaReadout.ScalarDipoleMomentFormulaAt,
    ScalarDipoleFormulaReadout.ReducedMassFormulaAt,
    ScalarDipoleFormulaReadout.EquationTenOrbitalDecayAt,
    ScalarDipoleFormulaReadout.eccentricityEnhancementValue,
    physicalEccentricCompactPair, physicalUnequalCompactPair]

theorem original_psr_observations_and_rounded_decay_are_nonvacuous :
    physicalPsr1913Estimate.SourceFormulaAt := by
  norm_num [PsrDipoleEstimateFormulaReadout.SourceFormulaAt,
    PsrDipoleEstimateFormulaReadout.FormulaDomainAt,
    PsrDipoleEstimateFormulaReadout.ReportedObservationAt,
    PsrDipoleEstimateFormulaReadout.EquationElevenPsrDecayAt,
    physicalPsr1913Estimate]

theorem nonblack_hole_companion_pulsar_clock_is_nonvacuous :
    physicalNonblackHolePulsarClock.SourceFormulaAt := by
  norm_num [PulsarClockFormulaReadout.SourceFormulaAt,
    PulsarClockFormulaReadout.FormulaDomainAt,
    PulsarClockFormulaReadout.EquationTwelveLocalGravityVariationAt,
    PulsarClockFormulaReadout.EquationThirteenPulsePeriodResponseAt,
    PulsarClockFormulaReadout.ReportedNeutronStarInertiaBoundAt,
    physicalNonblackHolePulsarClock]
  rfl

theorem black_hole_companion_pulsar_clock_is_nonvacuous :
    physicalBlackHolePulsarClock.SourceFormulaAt := by
  norm_num [PulsarClockFormulaReadout.SourceFormulaAt,
    PulsarClockFormulaReadout.FormulaDomainAt,
    PulsarClockFormulaReadout.EquationTwelveLocalGravityVariationAt,
    PulsarClockFormulaReadout.EquationThirteenPulsePeriodResponseAt,
    PulsarClockFormulaReadout.ReportedNeutronStarInertiaBoundAt,
    physicalBlackHolePulsarClock, physicalNonblackHolePulsarClock]
  rfl

theorem black_hole_companion_suppresses_clock_without_suppressing_dipole :
    physicalBlackHoleCompanionPair.SourceFormulaAt /\
      physicalBlackHolePulsarClock.SourceFormulaAt /\
        physicalBlackHoleCompanionPair.secondSensitivityValue = 1 /\
          physicalBlackHoleCompanionPair.secondScalarMassSolarValue = 0 /\
            physicalBlackHoleCompanionPair.scalarDipoleMomentValue = 1 / 32 /\
              physicalBlackHoleCompanionPair.fractionalOrbitalDecayPerYearValue < 0 /\
                physicalBlackHolePulsarClock.fractionalLocalGravityVariationValue =
                    0 /\
                  physicalBlackHolePulsarClock.fractionalPulsePeriodVariationValue =
                    0 := by
  refine ⟨black_hole_companion_source_scalar_dipole_is_nonvacuous,
    black_hole_companion_pulsar_clock_is_nonvacuous, ?_⟩
  norm_num [physicalBlackHoleCompanionPair, physicalUnequalCompactPair,
    physicalBlackHolePulsarClock, physicalNonblackHolePulsarClock]

noncomputable def namedScalarChargeIgnoringCompactSensitivity :
    ScalarDipoleFormulaReadout :=
  { physicalUnequalCompactPair with
    firstScalarMassSolarValue := 1 / 16
    scalarDipoleMomentValue := 0 }

noncomputable def pairForceMissingSensitivityCrossTerm :
    ScalarDipoleFormulaReadout :=
  { physicalIdenticalCompactPair with
    modifiedForceFactorValue := 15 / 16 }

noncomputable def identicalSensitivitiesWithInventedDipole :
    ScalarDipoleFormulaReadout :=
  { physicalIdenticalCompactPair with
    scalarDipoleMomentValue := 1 / 32
    fractionalOrbitalDecayPerYearValue := -(1 / 272000) }

noncomputable def eccentricOrbitWithoutPrintedEnhancement :
    ScalarDipoleFormulaReadout :=
  { physicalEccentricCompactPair with
    fractionalOrbitalDecayPerYearValue := -(1 / 272000) }

noncomputable def observedPsrMassFunctionMistakenForReducedMass :
    PsrDipoleEstimateFormulaReadout :=
  { physicalPsr1913Estimate with
    reducedMassSolarValue := 13 / 100 }

noncomputable def blackHoleCompanionWithInventedClockSignal :
    PulsarClockFormulaReadout :=
  { physicalBlackHolePulsarClock with
    fractionalLocalGravityVariationValue := 13 / 100000000
    fractionalPulsePeriodVariationValue := -(13 / 100000000) }

noncomputable def localGravityWithWrongSignedPulseResponse :
    PulsarClockFormulaReadout :=
  { physicalNonblackHolePulsarClock with
    fractionalPulsePeriodVariationValue := 13 / 100000000 }

theorem named_scalar_mass_does_not_supply_sensitivity_weighted_scalar_charge :
    namedScalarChargeIgnoringCompactSensitivity.firstSensitivityValue = 1 / 2 /\
      namedScalarChargeIgnoringCompactSensitivity.firstScalarMassSolarValue =
          1 / 16 /\
        ¬namedScalarChargeIgnoringCompactSensitivity.SourceFormulaAt := by
  refine ⟨rfl, rfl, ?_⟩
  intro source
  have scalar := source.2.2.1.1
  norm_num [ScalarDipoleFormulaReadout.ScalarMassFormulaAt,
    namedScalarChargeIgnoringCompactSensitivity,
    physicalUnequalCompactPair] at scalar

theorem sensitivity_labels_do_not_supply_the_force_cross_term :
    pairForceMissingSensitivityCrossTerm.firstSensitivityValue = 1 / 2 /\
      pairForceMissingSensitivityCrossTerm.secondSensitivityValue = 1 / 2 /\
        pairForceMissingSensitivityCrossTerm.modifiedForceFactorValue =
            15 / 16 /\
          ¬pairForceMissingSensitivityCrossTerm.SourceFormulaAt := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro source
  have force := source.2.1
  norm_num [ScalarDipoleFormulaReadout.EquationSevenPairForceFactorAt,
    pairForceMissingSensitivityCrossTerm,
    physicalIdenticalCompactPair, physicalUnequalCompactPair] at force

theorem identical_compact_sensitivities_do_not_support_a_nonzero_dipole :
    identicalSensitivitiesWithInventedDipole.firstSensitivityValue =
        identicalSensitivitiesWithInventedDipole.secondSensitivityValue /\
      0 < identicalSensitivitiesWithInventedDipole.scalarDipoleMomentValue /\
        ¬identicalSensitivitiesWithInventedDipole.SourceFormulaAt := by
  refine ⟨rfl, by norm_num [identicalSensitivitiesWithInventedDipole], ?_⟩
  intro source
  have dipole :=
    identicalSensitivitiesWithInventedDipole
      |>.equal_sensitivities_cancel_center_of_mass_scalar_dipole source rfl
  norm_num [identicalSensitivitiesWithInventedDipole] at dipole

theorem eccentric_binary_decay_requires_the_printed_eccentricity_factor :
    eccentricOrbitWithoutPrintedEnhancement.orbitalEccentricityValue = 3 / 5 /\
      eccentricOrbitWithoutPrintedEnhancement.fractionalOrbitalDecayPerYearValue =
          -(1 / 272000) /\
        ¬eccentricOrbitWithoutPrintedEnhancement.SourceFormulaAt := by
  refine ⟨rfl, rfl, ?_⟩
  intro source
  have decay := source.2.2.2.2.2.2
  norm_num [ScalarDipoleFormulaReadout.EquationTenOrbitalDecayAt,
    ScalarDipoleFormulaReadout.eccentricityEnhancementValue,
    eccentricOrbitWithoutPrintedEnhancement,
    physicalEccentricCompactPair, physicalUnequalCompactPair] at decay

theorem measured_psr_mass_function_is_not_the_binary_reduced_mass :
    observedPsrMassFunctionMistakenForReducedMass.ReportedObservationAt /\
      observedPsrMassFunctionMistakenForReducedMass.reducedMassSolarValue =
          observedPsrMassFunctionMistakenForReducedMass.observedMassFunctionSolarValue /\
        ¬observedPsrMassFunctionMistakenForReducedMass.SourceFormulaAt := by
  refine ⟨?_, rfl, ?_⟩
  · norm_num [PsrDipoleEstimateFormulaReadout.ReportedObservationAt,
      observedPsrMassFunctionMistakenForReducedMass,
      physicalPsr1913Estimate]
  intro source
  have decay := source.2.2
  norm_num [PsrDipoleEstimateFormulaReadout.EquationElevenPsrDecayAt,
    observedPsrMassFunctionMistakenForReducedMass,
    physicalPsr1913Estimate] at decay

theorem black_hole_companion_cannot_support_a_nonzero_local_clock_signal :
    blackHoleCompanionWithInventedClockSignal.companionSensitivityValue = 1 /\
      0 <
        blackHoleCompanionWithInventedClockSignal.fractionalLocalGravityVariationValue /\
        ¬blackHoleCompanionWithInventedClockSignal.SourceFormulaAt := by
  refine ⟨rfl, ?_, ?_⟩
  · norm_num [blackHoleCompanionWithInventedClockSignal]
  intro source
  have cancellation :=
    blackHoleCompanionWithInventedClockSignal
      |>.black_hole_companion_eliminates_local_gravity_and_clock_variation
        source rfl
  norm_num [blackHoleCompanionWithInventedClockSignal] at cancellation

theorem local_gravity_variation_does_not_allow_the_wrong_pulse_response_sign :
    0 < localGravityWithWrongSignedPulseResponse.fractionalLocalGravityVariationValue /\
      0 < localGravityWithWrongSignedPulseResponse.fractionalPulsePeriodVariationValue /\
        ¬localGravityWithWrongSignedPulseResponse.SourceFormulaAt := by
  refine ⟨by norm_num [localGravityWithWrongSignedPulseResponse,
    physicalNonblackHolePulsarClock],
    by norm_num [localGravityWithWrongSignedPulseResponse], ?_⟩
  intro source
  have response := source.2.2.1.1
  norm_num [PulsarClockFormulaReadout.EquationThirteenPulsePeriodResponseAt,
    localGravityWithWrongSignedPulseResponse,
    physicalNonblackHolePulsarClock] at response

end SourceFormulaCountermodels

inductive PulsarOrbitalPlace where
  | periastron
  | apastron
deriving DecidableEq, Repr

inductive PulsarLocalFrame where
  | periastronFrame
  | apastronFrame
deriving DecidableEq, Repr

/--
Paper-local physical vocabulary.  Data fields identify selected objects.
All physics, calculations, approximations, and interpretations are
proposition-valued relations.
-/
structure BinaryPulsarFramework (T : BinaryPulsarTypes) where
  ordinaryMatterBody : T.Body
  ordinaryStar : T.Body
  whiteDwarf : T.Body
  neutronStar : T.Body
  blackHole : T.Body
  pulsar : T.Body
  companion : T.Body

  dickeBransJordanTheory : T.Theory
  generalRelativity : T.Theory
  localScalarField : T.ScalarField
  backgroundScalarField : T.ScalarField
  localGravitationalConstant : T.GravitationalConstant
  compactMassFunction : T.MassFunction
  generalizedEIHAction : T.Action
  generalizedFieldEquations : T.EquationSet

  ordinarySensitivity : T.Sensitivity
  ordinaryStarSensitivity : T.Sensitivity
  whiteDwarfSensitivity : T.Sensitivity
  neutronStarSensitivity : T.Sensitivity
  blackHoleSensitivity : T.Sensitivity

  selectedBinary : T.Binary
  psr1913 : T.Binary
  selectedOrbit : T.Orbit
  dipoleRadiation : T.Radiation
  quadrupoleRadiation : T.Radiation
  pulsarClock : T.Clock
  orbitalPeriod : T.Period
  pulsePeriod : T.Period

  dipoleOrbitalDecay : T.Effect
  varyingGClockEffect : T.Effect
  correlatedTimingResidual : T.Effect
  weakOrbitCompactBodyRegime : T.Regime
  omegaNearSix : T.CouplingParameter
  selectedObservation : T.Observation
  neutronStarEquationOfState : T.StructureQuantity
  pulsarMomentOfInertia : T.StructureQuantity
  selectedNeutronStarTableRow : NeutronStarTableRow
  sensitivityFormulaReadout : SensitivityFormulaReadout
  scalarDipoleFormulaReadout : ScalarDipoleFormulaReadout
  psrDipoleEstimateFormulaReadout : PsrDipoleEstimateFormulaReadout
  pulsarClockFormulaReadout : PulsarClockFormulaReadout
  bodyInertialMassSolarValueAt : T.Body → Real
  bodySensitivityValueAt : T.Body → Real
  sensitivityValueAt : T.Sensitivity → Real
  couplingOmegaValueAt : T.CouplingParameter → Real
  orbitalPeriodHoursValueAt : T.Period → Real
  orbitalEccentricityValueAt : T.Orbit → Real
  observedMassFunctionSolarValueAt : T.Observation → Real
  fractionalOrbitalDecayPerYearValueAt : T.Binary → T.Effect → Real
  fractionalPulsePeriodVariationValueAt : T.Effect → Real
  sensitivityFormulaRepresentsAt :
    SensitivityFormulaReadout -> T.Body -> T.Sensitivity ->
      T.MassFunction -> T.ScalarField -> T.GravitationalConstant ->
        T.StructureQuantity -> T.Regime -> Prop

  scalarTensorTheory : T.Theory → Prop
  generalRelativisticTheory : T.Theory → Prop
  weakFieldSlowMotionOrbitAt : T.Binary → T.Orbit → T.Regime → Prop
  compactBodyInternallyRelativisticAt : T.Body → T.Regime → Prop
  bodyPointlikeOnOrbitalScaleAt : T.Body → T.Binary → T.Regime → Prop
  bodyInBinary : T.Body → T.Binary → Prop
  selfGravitatingBody : T.Body → Prop
  ordinaryWeaklySelfGravitatingBody : T.Body → Prop

  localGDeterminedByScalarFieldAt :
    T.GravitationalConstant → T.ScalarField → T.Theory → T.Regime → Prop
  inertialMassDependsOnLocalGThroughBindingEnergyAt :
    T.Body → T.GravitationalConstant → T.Regime → Prop
  bodyRepresentedByMassFunctionAt :
    T.Body → T.MassFunction → T.ScalarField → T.Regime → Prop
  generalizedActionAppliesAt :
    T.Action → T.Binary → T.Theory → T.Regime → Prop
  fieldEquationsDerivedFromActionAt :
    T.Action → T.EquationSet → T.Theory → T.Regime → Prop
  scalarSourceContainsMassDerivativeAt :
    T.EquationSet → T.MassFunction → T.ScalarField → T.Regime → Prop
  massGradientProducesNongeodeticMotionAt :
    T.EquationSet → T.Body → T.MassFunction → T.ScalarField →
      T.Regime → Prop
  weakOrbitPairForceDerivedAt :
    T.EquationSet → T.Binary → T.Orbit → T.Regime → Prop
  sensitivityDefinedFromMassDerivativeAt :
    T.Sensitivity → T.Body → T.MassFunction → T.ScalarField →
      T.Regime → Prop
  pairForceDependsOnSensitivitiesAt :
    T.Binary → T.Sensitivity → T.Sensitivity → T.Regime → Prop

  coldNonrotatingSequenceSelectedAt :
    T.Body → T.StructureQuantity → T.Regime → Prop
  tovScalingAtFixedCentralDensityAt :
    T.Body → T.GravitationalConstant → T.Regime → Prop
  sensitivityDerivativeHoldsBaryonNumberFixedAt :
    T.Body → T.Sensitivity → T.Regime → Prop
  neutronStarSensitivityFormulaCalculatedAt :
    T.Body → T.Sensitivity → T.StructureQuantity → T.Regime → Prop
  publishedStructureValuesSupplySensitivityAt :
    T.Body → T.Sensitivity → T.Regime → Prop
  finiteOmegaModelsCloseToGeneralRelativityAt :
    T.Body → T.CouplingParameter → T.Regime → Prop
  generalRelativisticSensitivityAdoptedAtFiniteOmegaAt :
    T.Body → T.Sensitivity → T.CouplingParameter → T.Regime → Prop
  sensitivityApproximationErrorBelowEquationOfStateUncertaintyAt :
    T.Body → T.Sensitivity → T.StructureQuantity → T.Regime → Prop
  sensitivityRoughlyTracksRelativeBindingEnergyAt :
    T.Body → T.Sensitivity → T.Regime → Prop
  ordinarySensitivityNegligibleAt :
    T.Body → T.Sensitivity → T.Regime → Prop
  reversibleBlackHoleTransformationAt : T.Body → T.Regime → Prop
  blackHoleSecondLawGivesUnitSensitivityAt :
    T.Body → T.Sensitivity → T.CouplingParameter → T.Regime → Prop
  sensitivitiesDistinguishedAt :
    T.Sensitivity → T.Sensitivity → T.Regime → Prop

  closeCompactBinaryAt : T.Binary → T.Orbit → T.Regime → Prop
  scalarMassCalculatedAt :
    T.Body → T.Sensitivity → T.CouplingParameter → T.Regime → Prop
  universalScalarToInertialRatioForOrdinaryMatterAt :
    T.Body → T.CouplingParameter → T.Regime → Prop
  ordinaryMatterDipoleVanishesInCenterOfMassFrameAt :
    T.Binary → T.Regime → Prop
  compactSensitivityProducesAnomalousTimeDependentDipoleAt :
    T.Binary → T.Sensitivity → T.Sensitivity → T.Regime → Prop
  dipoleRadiationAppearsAtLowerVelocityOrderThanQuadrupoleAt :
    T.Radiation → T.Radiation → T.Regime → Prop
  dipoleLuminosityCalculatedAt :
    T.Binary → T.Radiation → T.Sensitivity → T.Sensitivity →
      T.CouplingParameter → T.Regime → Prop
  orbitalPeriodDecayCalculatedAt :
    T.Binary → T.Period → T.Effect → T.Radiation → T.Regime → Prop
  dipoleEffectAttributedToSensitivityDifferenceAt :
    T.Sensitivity → T.Sensitivity → T.Effect →
      T.Body → T.Body → T.ScalarField → T.Regime → Prop

  observedBinaryParametersInsertedAt :
    T.Binary → T.Observation → T.Regime → Prop
  dipoleDecayExpectedObservableAt :
    T.Binary → T.Effect → T.CouplingParameter → T.Regime → Prop
  identicalCompactComponentsCouldCancelDipoleAt :
    T.Binary → T.Regime → Prop
  blackHoleCompanionGuaranteesNonzeroDipoleAt :
    T.Binary → T.Body → T.Regime → Prop
  additionalTimingDataNeededToEstimateComponentMassesAt :
    T.Binary → T.Regime → Prop

  companionFieldChangesLocalGOverOrbitAt :
    T.Binary → T.GravitationalConstant → T.Orbit → T.Regime → Prop
  blackHoleCompanionEliminatesLocalGVariationAt :
    T.Binary → T.Body → T.Regime → Prop
  pulsarQuasistaticallyChangesSizeAt :
    T.Body → T.GravitationalConstant → T.Orbit → T.Regime → Prop
  pulsarRotationalAngularMomentumConservedAt :
    T.Body → T.Orbit → T.Regime → Prop
  momentOfInertiaResponseCalculatedAt :
    T.Body → T.StructureQuantity → T.GravitationalConstant →
      T.Regime → Prop
  truePulsePeriodVariationCalculatedAt :
    T.Clock → T.Period → T.Effect → T.Orbit → T.Regime → Prop
  trueClockVariationDirectlyDegenerateWithRelativisticTimingAt :
    T.Effect → T.Binary → T.Regime → Prop
  irregularPulseEvolutionExpectedAt : T.Body → T.Regime → Prop
  ordinarySpinDownTimescaleConditionAt : T.Body → T.Regime → Prop
  orbitalPhaseCorrelatedResidualPredictedAt :
    T.Binary → T.Effect → T.Regime → Prop
  nongravitationalMaskingExcludedAt : T.Binary → T.Regime → Prop

  pulsarClockResultAt :
    T.Clock → PulsarLocalFrame → PulsarOrbitalPlace → T.Period
  gravitationalClockExperiment : T.Clock → Prop
  clockLocalizedAtOrbitalPlace :
    T.Clock → PulsarOrbitalPlace → Prop
  pulsarFrameFreelyFallingAt :
    PulsarLocalFrame → PulsarOrbitalPlace → Prop

  firstEffectStrongIfBlackHoleCompanionAt :
    T.Binary → T.Effect → T.Regime → Prop
  secondEffectStrongUnlessBlackHoleCompanionAt :
    T.Binary → T.Effect → T.Regime → Prop
  atLeastOneEffectObservableAt :
    T.Binary → T.Effect → T.Effect → T.CouplingParameter → T.Regime → Prop
  effectsProbeNeutronStarStructureAt :
    T.Binary → T.Sensitivity → T.StructureQuantity → T.Regime → Prop

namespace BinaryPulsarFramework

variable {T : BinaryPulsarTypes}

def GeneralizedEIHSetup
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.scalarTensorTheory framework.dickeBransJordanTheory ∧
    framework.weakFieldSlowMotionOrbitAt
      framework.selectedBinary framework.selectedOrbit
        framework.weakOrbitCompactBodyRegime ∧
      framework.compactBodyInternallyRelativisticAt
        framework.neutronStar framework.weakOrbitCompactBodyRegime ∧
        framework.bodyPointlikeOnOrbitalScaleAt
          framework.neutronStar framework.selectedBinary
            framework.weakOrbitCompactBodyRegime ∧
          framework.bodyInBinary
            framework.neutronStar framework.selectedBinary ∧
            framework.bodyInBinary
              framework.companion framework.selectedBinary ∧
              framework.localGDeterminedByScalarFieldAt
                framework.localGravitationalConstant
                  framework.localScalarField framework.dickeBransJordanTheory
                    framework.weakOrbitCompactBodyRegime

def FieldDependentMassCalculation
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.GeneralizedEIHSetup →
    framework.inertialMassDependsOnLocalGThroughBindingEnergyAt
        framework.neutronStar framework.localGravitationalConstant
          framework.weakOrbitCompactBodyRegime ∧
      framework.bodyRepresentedByMassFunctionAt
        framework.neutronStar framework.compactMassFunction
          framework.localScalarField framework.weakOrbitCompactBodyRegime ∧
      framework.generalizedActionAppliesAt
        framework.generalizedEIHAction framework.selectedBinary
          framework.dickeBransJordanTheory
            framework.weakOrbitCompactBodyRegime ∧
      framework.fieldEquationsDerivedFromActionAt
        framework.generalizedEIHAction framework.generalizedFieldEquations
          framework.dickeBransJordanTheory
            framework.weakOrbitCompactBodyRegime ∧
      framework.scalarSourceContainsMassDerivativeAt
        framework.generalizedFieldEquations framework.compactMassFunction
          framework.localScalarField framework.weakOrbitCompactBodyRegime ∧
      framework.massGradientProducesNongeodeticMotionAt
        framework.generalizedFieldEquations framework.neutronStar
          framework.compactMassFunction framework.localScalarField
            framework.weakOrbitCompactBodyRegime ∧
      framework.weakOrbitPairForceDerivedAt
        framework.generalizedFieldEquations framework.selectedBinary
          framework.selectedOrbit framework.weakOrbitCompactBodyRegime ∧
      framework.sensitivityDefinedFromMassDerivativeAt
        framework.neutronStarSensitivity framework.neutronStar
          framework.compactMassFunction framework.backgroundScalarField
            framework.weakOrbitCompactBodyRegime ∧
      framework.pairForceDependsOnSensitivitiesAt
        framework.selectedBinary framework.neutronStarSensitivity
          framework.ordinarySensitivity framework.weakOrbitCompactBodyRegime

def SensitivityDependentNongeodeticMotion
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.inertialMassDependsOnLocalGThroughBindingEnergyAt
      framework.neutronStar framework.localGravitationalConstant
        framework.weakOrbitCompactBodyRegime ∧
    framework.massGradientProducesNongeodeticMotionAt
      framework.generalizedFieldEquations framework.neutronStar
        framework.compactMassFunction framework.localScalarField
          framework.weakOrbitCompactBodyRegime ∧
    framework.sensitivityDefinedFromMassDerivativeAt
      framework.neutronStarSensitivity framework.neutronStar
        framework.compactMassFunction framework.backgroundScalarField
          framework.weakOrbitCompactBodyRegime ∧
    framework.pairForceDependsOnSensitivitiesAt
      framework.selectedBinary framework.neutronStarSensitivity
        framework.ordinarySensitivity framework.weakOrbitCompactBodyRegime

theorem field_dependent_mass_function_yields_sensitivity_dependent_nongeodetic_motion
    (framework : BinaryPulsarFramework T)
    (setup : framework.GeneralizedEIHSetup)
    (calculation : framework.FieldDependentMassCalculation) :
    framework.SensitivityDependentNongeodeticMotion := by
  have result := calculation setup
  exact
    ⟨result.1, result.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2.2⟩

def CompactSensitivitySetup
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.selfGravitatingBody framework.neutronStar ∧
    framework.selfGravitatingBody framework.blackHole ∧
      framework.ordinaryWeaklySelfGravitatingBody
        framework.ordinaryMatterBody ∧
        framework.ordinaryWeaklySelfGravitatingBody
          framework.ordinaryStar ∧
          framework.ordinaryWeaklySelfGravitatingBody
            framework.whiteDwarf ∧
            framework.coldNonrotatingSequenceSelectedAt
              framework.neutronStar framework.neutronStarEquationOfState
                framework.weakOrbitCompactBodyRegime

/--
The selected equations-(8)-(9) readout is attached to the neutron star,
selected sensitivity, compact mass function, background scalar field, local
gravitational constant, stellar-structure input, and weak-orbit regime used
by Eardley's compact-sensitivity route. The formula remains paper-local.
-/
def PrintedNeutronStarTableAt
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.bodyInertialMassSolarValueAt framework.neutronStar =
      framework.selectedNeutronStarTableRow.massSolarValue /\
    framework.sensitivityValueAt framework.neutronStarSensitivity =
      framework.selectedNeutronStarTableRow.sensitivityValue

def EquationsEightAndNineSensitivityFormulaAt
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.sensitivityFormulaRepresentsAt
      framework.sensitivityFormulaReadout framework.neutronStar
        framework.neutronStarSensitivity framework.compactMassFunction
          framework.backgroundScalarField framework.localGravitationalConstant
            framework.neutronStarEquationOfState
              framework.weakOrbitCompactBodyRegime /\
    framework.sensitivityFormulaReadout.SourceFormulaAt /\
      framework.sensitivityFormulaReadout.sensitivityValue =
          framework.sensitivityValueAt framework.neutronStarSensitivity /\
        framework.bodySensitivityValueAt framework.neutronStar =
            framework.sensitivityFormulaReadout.sensitivityValue /\
          framework.PrintedNeutronStarTableAt

theorem selected_neutron_star_table_row_has_positive_mass_and_subunit_sensitivity
    (framework : BinaryPulsarFramework T)
    (table : framework.PrintedNeutronStarTableAt) :
    0 < framework.bodyInertialMassSolarValueAt framework.neutronStar /\
      0 < framework.sensitivityValueAt framework.neutronStarSensitivity /\
        framework.sensitivityValueAt framework.neutronStarSensitivity < 1 := by
  obtain ⟨mass, sensitivity, upper⟩ :=
    framework.selectedNeutronStarTableRow
      |>.every_printed_neutron_star_has_positive_subunit_sensitivity
  exact ⟨table.1.symm ▸ mass, table.2.symm ▸ sensitivity,
    table.2.symm ▸ upper⟩

def NeutronStarSensitivityCalculation
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.CompactSensitivitySetup →
    framework.tovScalingAtFixedCentralDensityAt
        framework.neutronStar framework.localGravitationalConstant
          framework.weakOrbitCompactBodyRegime ∧
      framework.sensitivityDerivativeHoldsBaryonNumberFixedAt
        framework.neutronStar framework.neutronStarSensitivity
          framework.weakOrbitCompactBodyRegime ∧
      framework.neutronStarSensitivityFormulaCalculatedAt
        framework.neutronStar framework.neutronStarSensitivity
          framework.neutronStarEquationOfState
            framework.weakOrbitCompactBodyRegime ∧
      framework.publishedStructureValuesSupplySensitivityAt
        framework.neutronStar framework.neutronStarSensitivity
          framework.weakOrbitCompactBodyRegime ∧
      framework.finiteOmegaModelsCloseToGeneralRelativityAt
        framework.neutronStar framework.omegaNearSix
          framework.weakOrbitCompactBodyRegime ∧
      framework.generalRelativisticSensitivityAdoptedAtFiniteOmegaAt
        framework.neutronStar framework.neutronStarSensitivity
          framework.omegaNearSix framework.weakOrbitCompactBodyRegime ∧
      framework.sensitivityApproximationErrorBelowEquationOfStateUncertaintyAt
        framework.neutronStar framework.neutronStarSensitivity
          framework.neutronStarEquationOfState
            framework.weakOrbitCompactBodyRegime ∧
      framework.EquationsEightAndNineSensitivityFormulaAt

def BlackHoleAndOrdinarySensitivityCalculation
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.CompactSensitivitySetup →
    framework.ordinarySensitivityNegligibleAt
        framework.ordinaryMatterBody framework.ordinarySensitivity
          framework.weakOrbitCompactBodyRegime ∧
      framework.sensitivityRoughlyTracksRelativeBindingEnergyAt
        framework.ordinaryStar framework.ordinaryStarSensitivity
          framework.weakOrbitCompactBodyRegime ∧
      framework.ordinarySensitivityNegligibleAt
        framework.ordinaryStar framework.ordinaryStarSensitivity
          framework.weakOrbitCompactBodyRegime ∧
      framework.sensitivityRoughlyTracksRelativeBindingEnergyAt
        framework.whiteDwarf framework.whiteDwarfSensitivity
          framework.weakOrbitCompactBodyRegime ∧
      framework.ordinarySensitivityNegligibleAt
        framework.whiteDwarf framework.whiteDwarfSensitivity
          framework.weakOrbitCompactBodyRegime ∧
      framework.reversibleBlackHoleTransformationAt
        framework.blackHole framework.weakOrbitCompactBodyRegime ∧
      (∀ parameter : T.CouplingParameter,
        framework.blackHoleSecondLawGivesUnitSensitivityAt
          framework.blackHole framework.blackHoleSensitivity
            parameter framework.weakOrbitCompactBodyRegime) ∧
      framework.sensitivitiesDistinguishedAt
        framework.ordinarySensitivity framework.neutronStarSensitivity
          framework.weakOrbitCompactBodyRegime ∧
      framework.sensitivitiesDistinguishedAt
        framework.neutronStarSensitivity framework.blackHoleSensitivity
          framework.weakOrbitCompactBodyRegime

def DistinctCompactSensitivities
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.publishedStructureValuesSupplySensitivityAt
      framework.neutronStar framework.neutronStarSensitivity
        framework.weakOrbitCompactBodyRegime ∧
    framework.generalRelativisticSensitivityAdoptedAtFiniteOmegaAt
      framework.neutronStar framework.neutronStarSensitivity
        framework.omegaNearSix framework.weakOrbitCompactBodyRegime ∧
    framework.sensitivityApproximationErrorBelowEquationOfStateUncertaintyAt
      framework.neutronStar framework.neutronStarSensitivity
        framework.neutronStarEquationOfState
          framework.weakOrbitCompactBodyRegime ∧
    framework.sensitivityRoughlyTracksRelativeBindingEnergyAt
      framework.ordinaryStar framework.ordinaryStarSensitivity
        framework.weakOrbitCompactBodyRegime ∧
    framework.ordinarySensitivityNegligibleAt
      framework.ordinaryStar framework.ordinaryStarSensitivity
        framework.weakOrbitCompactBodyRegime ∧
    framework.sensitivityRoughlyTracksRelativeBindingEnergyAt
      framework.whiteDwarf framework.whiteDwarfSensitivity
        framework.weakOrbitCompactBodyRegime ∧
    framework.ordinarySensitivityNegligibleAt
      framework.whiteDwarf framework.whiteDwarfSensitivity
        framework.weakOrbitCompactBodyRegime ∧
    framework.ordinarySensitivityNegligibleAt
      framework.ordinaryMatterBody framework.ordinarySensitivity
        framework.weakOrbitCompactBodyRegime ∧
    (∀ parameter : T.CouplingParameter,
      framework.blackHoleSecondLawGivesUnitSensitivityAt
        framework.blackHole framework.blackHoleSensitivity
          parameter framework.weakOrbitCompactBodyRegime) ∧
    framework.sensitivitiesDistinguishedAt
      framework.ordinarySensitivity framework.neutronStarSensitivity
        framework.weakOrbitCompactBodyRegime ∧
    framework.sensitivitiesDistinguishedAt
      framework.neutronStarSensitivity framework.blackHoleSensitivity
        framework.weakOrbitCompactBodyRegime

theorem compact_object_calculations_supply_distinct_sensitivities_with_qualified_neutron_star_approximation
    (framework : BinaryPulsarFramework T)
    (setup : framework.CompactSensitivitySetup)
    (neutron : framework.NeutronStarSensitivityCalculation)
    (blackHole : framework.BlackHoleAndOrdinarySensitivityCalculation) :
    framework.DistinctCompactSensitivities := by
  rcases neutron setup with
    ⟨_, _, _, neutronValues, _, finiteOmegaAdoption, approximationScope,
      _formula⟩
  rcases blackHole setup with
    ⟨ordinaryMatterNegligible,
      ordinaryStarBindingScale, ordinaryStarNegligible,
      whiteDwarfBindingScale, whiteDwarfNegligible,
      _, blackHoleForEveryParameter,
      ordinaryNeutronDistinct, neutronBlackHoleDistinct⟩
  exact
    ⟨neutronValues, finiteOmegaAdoption, approximationScope,
      ordinaryStarBindingScale, ordinaryStarNegligible,
      whiteDwarfBindingScale, whiteDwarfNegligible,
      ordinaryMatterNegligible, blackHoleForEveryParameter,
      ordinaryNeutronDistinct, neutronBlackHoleDistinct⟩

/--
The source-map compact-sensitivity result retains both the qualitative
ordinary/neutron-star/black-hole distinctions and the literal equations
(8)-(9) selected sensitivity formula.
-/
def DistinctCompactSensitivitiesResult
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.DistinctCompactSensitivities ∧
    framework.EquationsEightAndNineSensitivityFormulaAt

theorem
    compact_object_calculations_supply_distinct_sensitivities_with_equations_eight_and_nine
    (framework : BinaryPulsarFramework T)
    (setup : framework.CompactSensitivitySetup)
    (neutron : framework.NeutronStarSensitivityCalculation)
    (blackHole : framework.BlackHoleAndOrdinarySensitivityCalculation) :
    framework.DistinctCompactSensitivitiesResult := by
  rcases neutron setup with
    ⟨_, _, _, _, _, _, _, formula⟩
  exact
    ⟨framework
      |>.compact_object_calculations_supply_distinct_sensitivities_with_qualified_neutron_star_approximation
        setup neutron blackHole,
      formula⟩

theorem
    distinct_compact_sensitivities_result_retains_equations_eight_and_nine
    (framework : BinaryPulsarFramework T)
    (result : framework.DistinctCompactSensitivitiesResult) :
    framework.EquationsEightAndNineSensitivityFormulaAt :=
  result.2

def DipoleRadiationSetup
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.closeCompactBinaryAt
      framework.selectedBinary framework.selectedOrbit
        framework.weakOrbitCompactBodyRegime ∧
    framework.bodyInBinary framework.neutronStar framework.selectedBinary ∧
      framework.bodyInBinary
        framework.ordinaryMatterBody framework.selectedBinary

/--
The force, both scalar charges, center-of-mass dipole, reduced mass, and full
equation-(10) decay refer to the exact bodies, sensitivity values, coupling,
orbit, period, and physical effect selected by the existing source route.
-/
def ScalarDipoleSourceFormulaAt
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.scalarDipoleFormulaReadout.SourceFormulaAt /\
    framework.scalarDipoleFormulaReadout.firstInertialMassSolarValue =
        framework.bodyInertialMassSolarValueAt framework.neutronStar /\
      framework.scalarDipoleFormulaReadout.secondInertialMassSolarValue =
          framework.bodyInertialMassSolarValueAt framework.ordinaryMatterBody /\
        framework.scalarDipoleFormulaReadout.firstSensitivityValue =
            framework.sensitivityValueAt framework.neutronStarSensitivity /\
          framework.scalarDipoleFormulaReadout.secondSensitivityValue =
              framework.sensitivityValueAt framework.ordinarySensitivity /\
            framework.bodySensitivityValueAt framework.neutronStar =
                framework.scalarDipoleFormulaReadout.firstSensitivityValue /\
              framework.bodySensitivityValueAt framework.ordinaryMatterBody =
                  framework.scalarDipoleFormulaReadout.secondSensitivityValue /\
                framework.scalarDipoleFormulaReadout.couplingOmegaValue =
                    framework.couplingOmegaValueAt framework.omegaNearSix /\
                  framework.scalarDipoleFormulaReadout.orbitalPeriodHoursValue =
                      framework.orbitalPeriodHoursValueAt
                        framework.orbitalPeriod /\
                    framework.scalarDipoleFormulaReadout.orbitalEccentricityValue =
                        framework.orbitalEccentricityValueAt
                          framework.selectedOrbit /\
                      framework.scalarDipoleFormulaReadout.fractionalOrbitalDecayPerYearValue =
                        framework.fractionalOrbitalDecayPerYearValueAt
                          framework.selectedBinary framework.dipoleOrbitalDecay /\
                        framework.scalarDipoleFormulaReadout.firstSensitivityValue ≠
                          framework.scalarDipoleFormulaReadout.secondSensitivityValue

def DipoleRadiationCalculation
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.scalarSourceContainsMassDerivativeAt
      framework.generalizedFieldEquations framework.compactMassFunction
        framework.localScalarField framework.weakOrbitCompactBodyRegime →
    framework.sensitivityDefinedFromMassDerivativeAt
        framework.neutronStarSensitivity framework.neutronStar
          framework.compactMassFunction framework.backgroundScalarField
            framework.weakOrbitCompactBodyRegime →
      framework.sensitivitiesDistinguishedAt
          framework.ordinarySensitivity framework.neutronStarSensitivity
            framework.weakOrbitCompactBodyRegime →
        framework.DipoleRadiationSetup →
          framework.scalarMassCalculatedAt
              framework.neutronStar framework.neutronStarSensitivity
                framework.omegaNearSix framework.weakOrbitCompactBodyRegime ∧
            framework.universalScalarToInertialRatioForOrdinaryMatterAt
              framework.ordinaryMatterBody framework.omegaNearSix
                framework.weakOrbitCompactBodyRegime ∧
            framework.ordinaryMatterDipoleVanishesInCenterOfMassFrameAt
              framework.selectedBinary framework.weakOrbitCompactBodyRegime ∧
            framework.compactSensitivityProducesAnomalousTimeDependentDipoleAt
              framework.selectedBinary framework.neutronStarSensitivity
                framework.ordinarySensitivity
                  framework.weakOrbitCompactBodyRegime ∧
            framework.dipoleRadiationAppearsAtLowerVelocityOrderThanQuadrupoleAt
              framework.dipoleRadiation framework.quadrupoleRadiation
                framework.weakOrbitCompactBodyRegime ∧
            framework.dipoleLuminosityCalculatedAt
              framework.selectedBinary framework.dipoleRadiation
                framework.neutronStarSensitivity framework.ordinarySensitivity
                  framework.omegaNearSix framework.weakOrbitCompactBodyRegime ∧
            framework.orbitalPeriodDecayCalculatedAt
              framework.selectedBinary framework.orbitalPeriod
                framework.dipoleOrbitalDecay framework.dipoleRadiation
                  framework.weakOrbitCompactBodyRegime ∧
            framework.dipoleEffectAttributedToSensitivityDifferenceAt
              framework.ordinarySensitivity framework.neutronStarSensitivity
                framework.dipoleOrbitalDecay framework.ordinaryMatterBody
                  framework.neutronStar framework.localScalarField
                    framework.weakOrbitCompactBodyRegime /\
              framework.ScalarDipoleSourceFormulaAt

/--
PSR 1913+16's quoted period, observed mass function, and eccentricity are
selected observational inputs. The mass function is not the reduced mass.
-/
def PsrObservedSourceValuesAt
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.psrDipoleEstimateFormulaReadout.ReportedObservationAt /\
    framework.psrDipoleEstimateFormulaReadout.observedOrbitalPeriodHoursValue =
        framework.orbitalPeriodHoursValueAt framework.orbitalPeriod /\
      framework.psrDipoleEstimateFormulaReadout.observedMassFunctionSolarValue =
          framework.observedMassFunctionSolarValueAt
            framework.selectedObservation /\
        framework.psrDipoleEstimateFormulaReadout.observedOrbitalEccentricityValue =
          framework.orbitalEccentricityValueAt framework.selectedOrbit

def PsrObservedParameters
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.observedBinaryParametersInsertedAt
    framework.psr1913 framework.selectedObservation
      framework.weakOrbitCompactBodyRegime /\
    framework.PsrObservedSourceValuesAt

theorem psr_observed_parameters_retain_original_period_mass_function_and_eccentricity
    (framework : BinaryPulsarFramework T)
    (observed : framework.PsrObservedParameters) :
    framework.psrDipoleEstimateFormulaReadout.observedOrbitalPeriodHoursValue =
          31 / 4 /\
      framework.psrDipoleEstimateFormulaReadout.observedMassFunctionSolarValue =
          13 / 100 /\
        framework.psrDipoleEstimateFormulaReadout.observedOrbitalEccentricityValue =
          123 / 200 :=
  observed.2.1

/--
The PSR-specialized, separately rounded equation (11) uses the actual
two-body reduced mass, not the independently observed 0.13-solar-mass mass
function, and retains the PSR's selected pulsar/companion sensitivities.
-/
def PsrDipoleSourceFormulaAt
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.psrDipoleEstimateFormulaReadout.SourceFormulaAt /\
    framework.psrDipoleEstimateFormulaReadout.firstSensitivityValue =
        framework.bodySensitivityValueAt framework.pulsar /\
      framework.psrDipoleEstimateFormulaReadout.secondSensitivityValue =
          framework.bodySensitivityValueAt framework.companion /\
        framework.psrDipoleEstimateFormulaReadout.couplingOmegaValue =
            framework.couplingOmegaValueAt framework.omegaNearSix /\
          framework.psrDipoleEstimateFormulaReadout.reducedMassSolarValue =
              framework.bodyInertialMassSolarValueAt framework.pulsar *
                  framework.bodyInertialMassSolarValueAt framework.companion /
                (framework.bodyInertialMassSolarValueAt framework.pulsar +
                  framework.bodyInertialMassSolarValueAt
                    framework.companion) /\
            framework.psrDipoleEstimateFormulaReadout.fractionalOrbitalDecayPerYearValue =
              framework.fractionalOrbitalDecayPerYearValueAt
                framework.psr1913 framework.dipoleOrbitalDecay

def PsrDipoleAssessment
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.PsrObservedParameters →
    framework.dipoleDecayExpectedObservableAt
        framework.psr1913 framework.dipoleOrbitalDecay
          framework.omegaNearSix framework.weakOrbitCompactBodyRegime ∧
      framework.identicalCompactComponentsCouldCancelDipoleAt
        framework.psr1913 framework.weakOrbitCompactBodyRegime ∧
      framework.blackHoleCompanionGuaranteesNonzeroDipoleAt
        framework.psr1913 framework.blackHole
          framework.weakOrbitCompactBodyRegime ∧
      framework.additionalTimingDataNeededToEstimateComponentMassesAt
        framework.psr1913 framework.weakOrbitCompactBodyRegime /\
        framework.PsrDipoleSourceFormulaAt

def DipoleDecayResult
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.compactSensitivityProducesAnomalousTimeDependentDipoleAt
      framework.selectedBinary framework.neutronStarSensitivity
        framework.ordinarySensitivity framework.weakOrbitCompactBodyRegime ∧
    framework.dipoleRadiationAppearsAtLowerVelocityOrderThanQuadrupoleAt
      framework.dipoleRadiation framework.quadrupoleRadiation
        framework.weakOrbitCompactBodyRegime ∧
    framework.orbitalPeriodDecayCalculatedAt
      framework.selectedBinary framework.orbitalPeriod
        framework.dipoleOrbitalDecay framework.dipoleRadiation
          framework.weakOrbitCompactBodyRegime ∧
    framework.dipoleDecayExpectedObservableAt
      framework.psr1913 framework.dipoleOrbitalDecay
        framework.omegaNearSix framework.weakOrbitCompactBodyRegime ∧
    framework.identicalCompactComponentsCouldCancelDipoleAt
      framework.psr1913 framework.weakOrbitCompactBodyRegime ∧
    framework.blackHoleCompanionGuaranteesNonzeroDipoleAt
      framework.psr1913 framework.blackHole
        framework.weakOrbitCompactBodyRegime /\
      framework.ScalarDipoleSourceFormulaAt /\
        framework.PsrDipoleSourceFormulaAt

theorem unequal_compact_sensitivities_generate_lower_order_dipole_decay_with_stated_exceptions
    (framework : BinaryPulsarFramework T)
    (generalSetup : framework.GeneralizedEIHSetup)
    (massCalculation : framework.FieldDependentMassCalculation)
    (sensitivityResult : framework.DistinctCompactSensitivities)
    (setup : framework.DipoleRadiationSetup)
    (calculation : framework.DipoleRadiationCalculation)
    (observed : framework.PsrObservedParameters)
    (assessment : framework.PsrDipoleAssessment) :
    framework.DipoleDecayResult := by
  rcases massCalculation generalSetup with
    ⟨_, _, _, _, scalarSource, _, _, sensitivityDefinition, _⟩
  rcases sensitivityResult with
    ⟨_, _, _, _, _, _, _, _, _, ordinaryNeutronDistinct, _⟩
  have result :=
    calculation scalarSource sensitivityDefinition ordinaryNeutronDistinct setup
  have status := assessment observed
  exact
    ⟨result.2.2.2.1, result.2.2.2.2.1,
      result.2.2.2.2.2.2.1, status.1, status.2.1, status.2.2.1,
      result.2.2.2.2.2.2.2.2, status.2.2.2.2⟩

theorem dipole_decay_result_retains_scalar_charge_eccentric_decay_and_psr_estimate
    (framework : BinaryPulsarFramework T)
    (result : framework.DipoleDecayResult) :
    framework.ScalarDipoleSourceFormulaAt /\
      framework.PsrDipoleSourceFormulaAt :=
  ⟨result.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2⟩

theorem selected_dipole_result_establishes_nonzero_dipole_and_negative_decay
    (framework : BinaryPulsarFramework T)
    (result : framework.DipoleDecayResult) :
    framework.scalarDipoleFormulaReadout.scalarDipoleMomentValue ≠ 0 /\
      framework.scalarDipoleFormulaReadout.fractionalOrbitalDecayPerYearValue <
        0 := by
  obtain ⟨source, _, _, _, _, _, _, _, _, _, _, different⟩ :=
    (framework
      |>.dipole_decay_result_retains_scalar_charge_eccentric_decay_and_psr_estimate
        result).1
  exact
    ⟨framework.scalarDipoleFormulaReadout
        |>.unequal_sensitivities_give_nonzero_center_of_mass_scalar_dipole
          source different,
      framework.scalarDipoleFormulaReadout
        |>.unequal_sensitivities_make_scalar_dipole_period_decay_negative
          source different⟩

theorem identical_psr_compact_sensitivities_cancel_selected_decay
    (framework : BinaryPulsarFramework T)
    (result : framework.DipoleDecayResult)
    (identical :
      framework.bodySensitivityValueAt framework.pulsar =
        framework.bodySensitivityValueAt framework.companion) :
    framework.psrDipoleEstimateFormulaReadout.fractionalOrbitalDecayPerYearValue =
      0 := by
  have selected :=
    (framework
      |>.dipole_decay_result_retains_scalar_charge_eccentric_decay_and_psr_estimate
        result).2
  have equal :
      framework.psrDipoleEstimateFormulaReadout.firstSensitivityValue =
        framework.psrDipoleEstimateFormulaReadout.secondSensitivityValue := by
    calc
      framework.psrDipoleEstimateFormulaReadout.firstSensitivityValue =
          framework.bodySensitivityValueAt framework.pulsar := selected.2.1
      _ = framework.bodySensitivityValueAt framework.companion := identical
      _ = framework.psrDipoleEstimateFormulaReadout.secondSensitivityValue :=
        selected.2.2.1.symm
  exact
    framework.psrDipoleEstimateFormulaReadout
      |>.identical_psr_sensitivities_cancel_reported_dipole_decay
        selected.1 equal

def VaryingGClockSetup
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.closeCompactBinaryAt
      framework.psr1913 framework.selectedOrbit
        framework.weakOrbitCompactBodyRegime ∧
    framework.bodyInBinary framework.pulsar framework.psr1913 ∧
      framework.bodyInBinary framework.companion framework.psr1913

/--
Equations (12)-(14) concern the same pulsar, companion, coupling, and
companion sensitivity retained by the selected PSR dipole assessment.
-/
def PulsarClockSourceFormulaAt
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.pulsarClockFormulaReadout.SourceFormulaAt /\
    framework.pulsarClockFormulaReadout.couplingOmegaValue =
        framework.couplingOmegaValueAt framework.omegaNearSix /\
      framework.pulsarClockFormulaReadout.pulsarMassSolarValue =
          framework.bodyInertialMassSolarValueAt framework.pulsar /\
        framework.pulsarClockFormulaReadout.companionMassSolarValue =
            framework.bodyInertialMassSolarValueAt framework.companion /\
          framework.pulsarClockFormulaReadout.companionSensitivityValue =
              framework.bodySensitivityValueAt framework.companion /\
            framework.pulsarClockFormulaReadout.companionSensitivityValue =
                framework.psrDipoleEstimateFormulaReadout.secondSensitivityValue /\
              framework.pulsarClockFormulaReadout.fractionalPulsePeriodVariationValue =
                framework.fractionalPulsePeriodVariationValueAt
                  framework.varyingGClockEffect

def VaryingGClockCalculation
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.localGDeterminedByScalarFieldAt
      framework.localGravitationalConstant framework.localScalarField
        framework.dickeBransJordanTheory framework.weakOrbitCompactBodyRegime →
    framework.fieldEquationsDerivedFromActionAt
        framework.generalizedEIHAction framework.generalizedFieldEquations
          framework.dickeBransJordanTheory
            framework.weakOrbitCompactBodyRegime →
      framework.VaryingGClockSetup →
        framework.companionFieldChangesLocalGOverOrbitAt
            framework.psr1913 framework.localGravitationalConstant
              framework.selectedOrbit framework.weakOrbitCompactBodyRegime ∧
          framework.blackHoleCompanionEliminatesLocalGVariationAt
            framework.psr1913 framework.blackHole
              framework.weakOrbitCompactBodyRegime ∧
          framework.pulsarQuasistaticallyChangesSizeAt
            framework.pulsar framework.localGravitationalConstant
              framework.selectedOrbit framework.weakOrbitCompactBodyRegime ∧
          framework.pulsarRotationalAngularMomentumConservedAt
            framework.pulsar framework.selectedOrbit
              framework.weakOrbitCompactBodyRegime ∧
          framework.momentOfInertiaResponseCalculatedAt
            framework.pulsar framework.pulsarMomentOfInertia
              framework.localGravitationalConstant
                framework.weakOrbitCompactBodyRegime ∧
          framework.truePulsePeriodVariationCalculatedAt
            framework.pulsarClock framework.pulsePeriod
              framework.varyingGClockEffect framework.selectedOrbit
                framework.weakOrbitCompactBodyRegime /\
            framework.PulsarClockSourceFormulaAt

def TimingInterpretation
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.truePulsePeriodVariationCalculatedAt
      framework.pulsarClock framework.pulsePeriod
        framework.varyingGClockEffect framework.selectedOrbit
          framework.weakOrbitCompactBodyRegime →
    framework.trueClockVariationDirectlyDegenerateWithRelativisticTimingAt
        framework.varyingGClockEffect framework.psr1913
          framework.weakOrbitCompactBodyRegime ∧
      framework.irregularPulseEvolutionExpectedAt
        framework.pulsar framework.weakOrbitCompactBodyRegime ∧
      (framework.ordinarySpinDownTimescaleConditionAt
          framework.pulsar framework.weakOrbitCompactBodyRegime →
        framework.orbitalPhaseCorrelatedResidualPredictedAt
          framework.psr1913 framework.correlatedTimingResidual
            framework.weakOrbitCompactBodyRegime)

def OrdinarySpinDownTimescaleCondition
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.ordinarySpinDownTimescaleConditionAt
    framework.pulsar framework.weakOrbitCompactBodyRegime

def toLocalGravitationalExperimentContext
    (framework : BinaryPulsarFramework T) :
    EquivalencePrinciples.LocalGravitationalExperimentContext
      T.Clock PulsarLocalFrame PulsarOrbitalPlace T.Period where
  gravitationalExperiment := framework.gravitationalClockExperiment
  localAt := framework.clockLocalizedAtOrbitalPlace
  freelyFallingFrameAt := framework.pulsarFrameFreelyFallingAt
  experimentResult := framework.pulsarClockResultAt

/--
The paper's true periodic clock change, interpreted at the two distinguished
orbital positions.  This bridge does not identify the directly hidden clock
change with an observed timing residual.
-/
def PulsarClockVariationBridge
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.truePulsePeriodVariationCalculatedAt
      framework.pulsarClock framework.pulsePeriod
        framework.varyingGClockEffect framework.selectedOrbit
          framework.weakOrbitCompactBodyRegime →
    framework.gravitationalClockExperiment framework.pulsarClock ∧
      framework.clockLocalizedAtOrbitalPlace
        framework.pulsarClock PulsarOrbitalPlace.periastron ∧
      framework.clockLocalizedAtOrbitalPlace
        framework.pulsarClock PulsarOrbitalPlace.apastron ∧
      framework.pulsarFrameFreelyFallingAt
        PulsarLocalFrame.periastronFrame PulsarOrbitalPlace.periastron ∧
      framework.pulsarFrameFreelyFallingAt
        PulsarLocalFrame.apastronFrame PulsarOrbitalPlace.apastron ∧
      framework.pulsarClockResultAt
          framework.pulsarClock PulsarLocalFrame.periastronFrame
            PulsarOrbitalPlace.periastron ≠
        framework.pulsarClockResultAt
          framework.pulsarClock PulsarLocalFrame.apastronFrame
            PulsarOrbitalPlace.apastron

theorem true_pulsar_clock_variation_realizes_local_gravitational_experiment_variation
    (framework : BinaryPulsarFramework T)
    (calculated :
      framework.truePulsePeriodVariationCalculatedAt
        framework.pulsarClock framework.pulsePeriod
          framework.varyingGClockEffect framework.selectedOrbit
            framework.weakOrbitCompactBodyRegime)
    (bridge : framework.PulsarClockVariationBridge) :
    framework.toLocalGravitationalExperimentContext
      |>.LocalGravitationalExperimentVariation := by
  rcases bridge calculated with
    ⟨gravitational, periastronLocal, apastronLocal,
      periastronFalling, apastronFalling, unequal⟩
  exact
    ⟨framework.pulsarClock,
      PulsarOrbitalPlace.periastron, PulsarOrbitalPlace.apastron,
      PulsarLocalFrame.periastronFrame, PulsarLocalFrame.apastronFrame,
      by decide, gravitational, periastronLocal, apastronLocal,
      periastronFalling, apastronFalling, unequal⟩

theorem true_pulsar_clock_variation_refutes_strong_equivalence
    (framework : BinaryPulsarFramework T)
    {Body Trial FallResult FallPlace : Type u}
    {NExperiment NFrame NPlace NResult : Type u}
    (extended :
      EquivalencePrinciples.ExtendedFreeFallContext
        Body Trial FallResult FallPlace)
    (nongravitational :
      EquivalencePrinciples.LocalNongravitationalExperimentContext
        NExperiment NFrame NPlace NResult)
    (calculated :
      framework.truePulsePeriodVariationCalculatedAt
        framework.pulsarClock framework.pulsePeriod
          framework.varyingGClockEffect framework.selectedOrbit
            framework.weakOrbitCompactBodyRegime)
    (bridge : framework.PulsarClockVariationBridge) :
    ¬EquivalencePrinciples.StrongEquivalencePrinciple
      extended nongravitational
        framework.toLocalGravitationalExperimentContext :=
  PhysicsLogic.Paradigm.EquivalencePrinciples.local_gravitational_experiment_variation_refutes_strong_equivalence
      extended nongravitational
        framework.toLocalGravitationalExperimentContext
        (framework
          |>.true_pulsar_clock_variation_realizes_local_gravitational_experiment_variation
            calculated bridge)

/--
The exact equivalence-principle status of Eardley's position-dependent true
pulsar clock.  The witnessed variation supplies a distinct-place local
gravitational comparison and excludes both the universal and nonvacuous local
gravitational-invariance clauses.  A separate generic theorem carries that
failure to any explicitly supplied strong-equivalence composition.  No
test-body free-fall context or direct observational record is manufactured.

Source: journal p. L61, equations (12)-(14) and the paragraph following them.
-/
def LocalGravitationalClockEquivalenceFailure
    (framework : BinaryPulsarFramework T) : Prop :=
  (framework.toLocalGravitationalExperimentContext
    |>.LocalGravitationalExperimentVariation) /\
    (framework.toLocalGravitationalExperimentContext
      |>.LocalGravitationalExperimentComparisonScope) /\
      Not (framework.toLocalGravitationalExperimentContext
        |>.LocalGravitationalExperimentInvariance) /\
        Not (framework.toLocalGravitationalExperimentContext
          |>.NonvacuousLocalGravitationalExperimentInvariance)

theorem true_pulsar_clock_variation_establishes_local_gravitational_equivalence_failure
    (framework : BinaryPulsarFramework T)
    (calculated :
      framework.truePulsePeriodVariationCalculatedAt
        framework.pulsarClock framework.pulsePeriod
          framework.varyingGClockEffect framework.selectedOrbit
            framework.weakOrbitCompactBodyRegime)
    (bridge : framework.PulsarClockVariationBridge) :
    framework.LocalGravitationalClockEquivalenceFailure := by
  have variation :=
    framework
      |>.true_pulsar_clock_variation_realizes_local_gravitational_experiment_variation
        calculated bridge
  exact
    ⟨variation,
      EquivalencePrinciples.local_gravitational_experiment_variation_supplies_comparison_scope
        framework.toLocalGravitationalExperimentContext variation,
      EquivalencePrinciples.local_gravitational_experiment_variation_refutes_invariance
        framework.toLocalGravitationalExperimentContext variation,
      EquivalencePrinciples.local_gravitational_experiment_variation_refutes_nonvacuous_invariance
        framework.toLocalGravitationalExperimentContext variation⟩

def VaryingGClockResult
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.blackHoleCompanionEliminatesLocalGVariationAt
      framework.psr1913 framework.blackHole
        framework.weakOrbitCompactBodyRegime ∧
    framework.truePulsePeriodVariationCalculatedAt
      framework.pulsarClock framework.pulsePeriod
        framework.varyingGClockEffect framework.selectedOrbit
          framework.weakOrbitCompactBodyRegime ∧
    framework.trueClockVariationDirectlyDegenerateWithRelativisticTimingAt
      framework.varyingGClockEffect framework.psr1913
        framework.weakOrbitCompactBodyRegime ∧
    framework.orbitalPhaseCorrelatedResidualPredictedAt
      framework.psr1913 framework.correlatedTimingResidual
        framework.weakOrbitCompactBodyRegime ∧
    framework.LocalGravitationalClockEquivalenceFailure /\
      framework.PulsarClockSourceFormulaAt

theorem varying_local_G_produces_true_but_directly_degenerate_clock_variation_and_conditional_timing_residual
    (framework : BinaryPulsarFramework T)
    (generalSetup : framework.GeneralizedEIHSetup)
    (massCalculation : framework.FieldDependentMassCalculation)
    (setup : framework.VaryingGClockSetup)
    (calculation : framework.VaryingGClockCalculation)
    (interpretation : framework.TimingInterpretation)
    (timescale : framework.OrdinarySpinDownTimescaleCondition) :
    framework.blackHoleCompanionEliminatesLocalGVariationAt
        framework.psr1913 framework.blackHole
          framework.weakOrbitCompactBodyRegime ∧
      framework.truePulsePeriodVariationCalculatedAt
        framework.pulsarClock framework.pulsePeriod
          framework.varyingGClockEffect framework.selectedOrbit
            framework.weakOrbitCompactBodyRegime ∧
      framework.trueClockVariationDirectlyDegenerateWithRelativisticTimingAt
        framework.varyingGClockEffect framework.psr1913
          framework.weakOrbitCompactBodyRegime ∧
      framework.orbitalPhaseCorrelatedResidualPredictedAt
        framework.psr1913 framework.correlatedTimingResidual
          framework.weakOrbitCompactBodyRegime := by
  have localG := generalSetup.2.2.2.2.2.2
  have fieldEquations := (massCalculation generalSetup).2.2.2.1
  have result := calculation localG fieldEquations setup
  have status := interpretation result.2.2.2.2.2.1
  exact
    ⟨result.2.1, result.2.2.2.2.2.1,
      status.1, status.2.2 timescale⟩

theorem varying_local_G_inputs_establish_clock_result
    (framework : BinaryPulsarFramework T)
    (generalSetup : framework.GeneralizedEIHSetup)
    (massCalculation : framework.FieldDependentMassCalculation)
    (setup : framework.VaryingGClockSetup)
    (calculation : framework.VaryingGClockCalculation)
    (interpretation : framework.TimingInterpretation)
    (equivalenceBridge : framework.PulsarClockVariationBridge)
    (timescale : framework.OrdinarySpinDownTimescaleCondition) :
    framework.VaryingGClockResult := by
  have timing :=
    framework
      |>.varying_local_G_produces_true_but_directly_degenerate_clock_variation_and_conditional_timing_residual
        generalSetup massCalculation setup calculation interpretation timescale
  have equivalenceFailure :=
    framework
      |>.true_pulsar_clock_variation_establishes_local_gravitational_equivalence_failure
        timing.2.1 equivalenceBridge
  have localG := generalSetup.2.2.2.2.2.2
  have fieldEquations := (massCalculation generalSetup).2.2.2.1
  have source := calculation localG fieldEquations setup
  exact
    ⟨timing.1, timing.2.1, timing.2.2.1, timing.2.2.2,
      equivalenceFailure, source.2.2.2.2.2.2⟩

theorem clock_result_retains_printed_gravity_inertia_and_pulse_equations
    (framework : BinaryPulsarFramework T)
    (result : framework.VaryingGClockResult) :
    framework.PulsarClockSourceFormulaAt :=
  result.2.2.2.2.2

theorem clock_source_result_derives_printed_half_variation_bound
    (framework : BinaryPulsarFramework T)
    (result : framework.VaryingGClockResult) :
    framework.pulsarClockFormulaReadout.fractionalLocalGravityVariationValue / 2 ≤
      -framework.pulsarClockFormulaReadout.fractionalPulsePeriodVariationValue :=
  framework.pulsarClockFormulaReadout
    |>.equation_thirteen_and_stellar_bound_give_equation_fourteen
      (framework.clock_result_retains_printed_gravity_inertia_and_pulse_equations
        result).1

theorem black_hole_psr_companion_suppresses_clock_but_preserves_negative_decay
    (framework : BinaryPulsarFramework T)
    (dipole : framework.DipoleDecayResult)
    (clock : framework.VaryingGClockResult)
    (blackHole :
      framework.bodySensitivityValueAt framework.companion = 1)
    (pulsarDifferent :
      framework.bodySensitivityValueAt framework.pulsar ≠ 1) :
    framework.psrDipoleEstimateFormulaReadout.fractionalOrbitalDecayPerYearValue <
        0 /\
      framework.pulsarClockFormulaReadout.fractionalLocalGravityVariationValue =
          0 /\
        framework.pulsarClockFormulaReadout.fractionalPulsePeriodVariationValue =
          0 := by
  have dipoleFormula :=
    (framework
      |>.dipole_decay_result_retains_scalar_charge_eccentric_decay_and_psr_estimate
        dipole).2
  have clockFormula :=
    framework.clock_result_retains_printed_gravity_inertia_and_pulse_equations
      clock
  have different :
      framework.psrDipoleEstimateFormulaReadout.firstSensitivityValue ≠
        framework.psrDipoleEstimateFormulaReadout.secondSensitivityValue := by
    intro equal
    apply pulsarDifferent
    calc
      framework.bodySensitivityValueAt framework.pulsar =
          framework.psrDipoleEstimateFormulaReadout.firstSensitivityValue :=
        dipoleFormula.2.1.symm
      _ = framework.psrDipoleEstimateFormulaReadout.secondSensitivityValue :=
        equal
      _ = framework.bodySensitivityValueAt framework.companion :=
        dipoleFormula.2.2.1
      _ = 1 := blackHole
  have clockSensitivity :
      framework.pulsarClockFormulaReadout.companionSensitivityValue = 1 :=
    clockFormula.2.2.2.2.1.trans blackHole
  exact
    ⟨framework.psrDipoleEstimateFormulaReadout
        |>.distinct_psr_sensitivities_give_negative_reported_decay
          dipoleFormula.1 different,
      framework.pulsarClockFormulaReadout
        |>.black_hole_companion_eliminates_local_gravity_and_clock_variation
          clockFormula.1 clockSensitivity⟩

def ComplementaryObservationalAssessment
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.DipoleDecayResult →
    framework.VaryingGClockResult →
      framework.firstEffectStrongIfBlackHoleCompanionAt
          framework.psr1913 framework.dipoleOrbitalDecay
            framework.weakOrbitCompactBodyRegime ∧
        framework.secondEffectStrongUnlessBlackHoleCompanionAt
          framework.psr1913 framework.varyingGClockEffect
            framework.weakOrbitCompactBodyRegime ∧
        (framework.nongravitationalMaskingExcludedAt
            framework.psr1913 framework.weakOrbitCompactBodyRegime →
          framework.atLeastOneEffectObservableAt
            framework.psr1913 framework.dipoleOrbitalDecay
              framework.varyingGClockEffect framework.omegaNearSix
                framework.weakOrbitCompactBodyRegime) ∧
        framework.effectsProbeNeutronStarStructureAt
          framework.psr1913 framework.neutronStarSensitivity
            framework.pulsarMomentOfInertia framework.weakOrbitCompactBodyRegime

def ComplementaryObservationResult
    (framework : BinaryPulsarFramework T) : Prop :=
  framework.firstEffectStrongIfBlackHoleCompanionAt
      framework.psr1913 framework.dipoleOrbitalDecay
        framework.weakOrbitCompactBodyRegime ∧
    framework.secondEffectStrongUnlessBlackHoleCompanionAt
      framework.psr1913 framework.varyingGClockEffect
        framework.weakOrbitCompactBodyRegime ∧
    framework.atLeastOneEffectObservableAt
      framework.psr1913 framework.dipoleOrbitalDecay
        framework.varyingGClockEffect framework.omegaNearSix
          framework.weakOrbitCompactBodyRegime ∧
    framework.effectsProbeNeutronStarStructureAt
      framework.psr1913 framework.neutronStarSensitivity
        framework.pulsarMomentOfInertia framework.weakOrbitCompactBodyRegime

theorem complementary_binary_effects_support_a_qualified_test_and_structure_probe
    (framework : BinaryPulsarFramework T)
    (dipole : framework.DipoleDecayResult)
    (clock : framework.VaryingGClockResult)
    (assessment : framework.ComplementaryObservationalAssessment)
    (maskingExcluded :
      framework.nongravitationalMaskingExcludedAt
        framework.psr1913 framework.weakOrbitCompactBodyRegime) :
    framework.ComplementaryObservationResult := by
  have qualified := assessment dipole clock
  exact
    ⟨qualified.1, qualified.2.1,
      qualified.2.2.1 maskingExcluded, qualified.2.2.2⟩

def toBodyDependentSelfGravityContext
    (framework : BinaryPulsarFramework T) :
    BodyDependentSelfGravityContext
      T.Body T.ScalarField T.Sensitivity T.Effect T.Regime where
  selectedComparisonBody := framework.ordinaryMatterBody
  selectedBody := framework.neutronStar
  selectedExternalField := framework.localScalarField
  selectedComparisonResponse := framework.ordinarySensitivity
  selectedResponse := framework.neutronStarSensitivity
  selectedEffect := framework.dipoleOrbitalDecay
  selectedRegime := framework.weakOrbitCompactBodyRegime
  validity :=
    { validAt := fun selection regime =>
        selection =
            (framework.ordinaryMatterBody,
              framework.neutronStar, framework.localScalarField) ∧
          regime = framework.weakOrbitCompactBodyRegime ∧
          framework.weakFieldSlowMotionOrbitAt
            framework.selectedBinary framework.selectedOrbit regime }
  comparisonBodyAdmissibleAt := fun body regime =>
    body = framework.ordinaryMatterBody ∧
      regime = framework.weakOrbitCompactBodyRegime ∧
        framework.ordinaryWeaklySelfGravitatingBody body
  selectedBodySelfGravitatingAt := fun body regime =>
    body = framework.neutronStar ∧
      regime = framework.weakOrbitCompactBodyRegime ∧
        framework.selfGravitatingBody body
  bodiesShareExternalGravitationalSettingAt :=
    fun comparison selected field regime =>
      comparison = framework.ordinaryMatterBody ∧
        selected = framework.neutronStar ∧
            field = framework.localScalarField ∧
              regime = framework.weakOrbitCompactBodyRegime ∧
              framework.bodyInBinary selected framework.selectedBinary ∧
                framework.bodyInBinary
                  comparison framework.selectedBinary
  internalSelfGravityAffectsInertialMassAt := fun body field regime =>
    body = framework.neutronStar ∧
      field = framework.localScalarField ∧
        regime = framework.weakOrbitCompactBodyRegime ∧
          framework.inertialMassDependsOnLocalGThroughBindingEnergyAt
            body framework.localGravitationalConstant regime
  gravitationalResponseCalculatedAt := fun response body field regime =>
    field = framework.localScalarField ∧
      regime = framework.weakOrbitCompactBodyRegime ∧
        ((body = framework.ordinaryMatterBody ∧
            response = framework.ordinarySensitivity ∧
              framework.ordinarySensitivityNegligibleAt
                body response regime) ∨
          (body = framework.neutronStar ∧
            response = framework.neutronStarSensitivity ∧
              framework.publishedStructureValuesSupplySensitivityAt
                body response regime))
  responseDescriptorsDistinguishedAt := fun first second regime =>
    first = framework.ordinarySensitivity ∧
      second = framework.neutronStarSensitivity ∧
        framework.sensitivitiesDistinguishedAt first second regime
  bodyDependentGravitationalEffectCalculatedAt :=
    fun effect comparison selected field regime =>
      effect = framework.dipoleOrbitalDecay ∧
        comparison = framework.ordinaryMatterBody ∧
          selected = framework.neutronStar ∧
            field = framework.localScalarField ∧
              framework.orbitalPeriodDecayCalculatedAt
                framework.selectedBinary framework.orbitalPeriod effect
                  framework.dipoleRadiation regime
  effectAttributedToResponseDifferenceAt :=
    fun comparisonResponse selectedResponse effect comparison selected field regime =>
      framework.dipoleEffectAttributedToSensitivityDifferenceAt
        comparisonResponse selectedResponse effect comparison selected
          field regime

def sharedBodyDependentSelfGravityModel
    (framework : BinaryPulsarFramework T) :
    BodyDependentSelfGravityModel
      T.Body T.ScalarField T.Sensitivity T.Effect T.Regime :=
  framework.toBodyDependentSelfGravityContext.selectedModel

theorem body_dependent_self_gravity_model_retains_paper_semantics
    (framework : BinaryPulsarFramework T) :
    framework.toBodyDependentSelfGravityContext
      |>.SelectedBodyDependentSelfGravitySemanticsAt
        framework.sharedBodyDependentSelfGravityModel :=
  rfl

def toBodyDependentSelfGravityInterpretation
    (framework : BinaryPulsarFramework T) :
    BodyDependentSelfGravityInterpretation
      EardleySelfGravityTheory EardleySelfGravityWorld
        T.Body T.ScalarField T.Sensitivity T.Effect T.Regime where
  theoryUsesSelfGravityModel := fun theory model =>
    theory = .dickeBransJordanCompactBinary ∧
      model = framework.sharedBodyDependentSelfGravityModel ∧
        (framework.toBodyDependentSelfGravityContext
          |>.SelectedBodyDependentSelfGravitySemanticsAt model)
  selfGravityModelRepresentsWorld := fun model world =>
    world = .psr1913LikeCompactBinary ∧
      model = framework.sharedBodyDependentSelfGravityModel ∧
        (framework.toBodyDependentSelfGravityContext
          |>.SelectedBodyDependentSelfGravitySemanticsAt model)
  theoryClaim := fun _theory model claim =>
    framework.toBodyDependentSelfGravityContext.claimHoldsAt model claim
  physicalClaim := fun _world model claim =>
    framework.toBodyDependentSelfGravityContext.claimHoldsAt model claim

theorem compact_sensitivity_and_dipole_routes_make_shared_route_applicable
    (framework : BinaryPulsarFramework T)
    (generalSetup : framework.GeneralizedEIHSetup)
    (massCalculation : framework.FieldDependentMassCalculation)
    (sensitivitySetup : framework.CompactSensitivitySetup)
    (neutronCalculation : framework.NeutronStarSensitivityCalculation)
    (blackHoleCalculation :
      framework.BlackHoleAndOrdinarySensitivityCalculation)
    (dipoleSetup : framework.DipoleRadiationSetup)
    (dipoleCalculation : framework.DipoleRadiationCalculation) :
    framework.toBodyDependentSelfGravityContext
      |>.BodyDependentSelfGravityRouteApplicableAt
        framework.sharedBodyDependentSelfGravityModel := by
  let context := framework.toBodyDependentSelfGravityContext
  have massResult := massCalculation generalSetup
  have scalarSource := massResult.2.2.2.2.1
  have sensitivityDefinition := massResult.2.2.2.2.2.2.2.1
  rcases neutronCalculation sensitivitySetup with
    ⟨_, _, _, neutronResponse, _, _, _, _formula⟩
  rcases blackHoleCalculation sensitivitySetup with
    ⟨ordinaryResponse, _, _, _, _, _, _,
      responsesDistinguished, _⟩
  have dipoleResult :=
    dipoleCalculation scalarSource sensitivityDefinition
      responsesDistinguished dipoleSetup
  have setup : context.CommonFieldSetupAt
      framework.sharedBodyDependentSelfGravityModel := by
    exact
      ⟨framework.body_dependent_self_gravity_model_retains_paper_semantics,
        ⟨rfl, rfl, generalSetup.2.1⟩,
        ⟨rfl, rfl, sensitivitySetup.2.2.1⟩,
        ⟨rfl, rfl, sensitivitySetup.1⟩,
        ⟨rfl, rfl, rfl, rfl, dipoleSetup.2.1, dipoleSetup.2.2⟩,
        ⟨rfl, rfl, rfl, massResult.1⟩⟩
  have responseCalculation :
      context.ResponseCalculationAt
        framework.sharedBodyDependentSelfGravityModel := by
    intro _
    exact
      ⟨⟨rfl, rfl, Or.inl ⟨rfl, rfl, ordinaryResponse⟩⟩,
        ⟨rfl, rfl, Or.inr ⟨rfl, rfl, neutronResponse⟩⟩,
        ⟨rfl, rfl, responsesDistinguished⟩⟩
  have effectCalculation :
      context.EffectCalculationAt
        framework.sharedBodyDependentSelfGravityModel := by
    intro _ _ _ _
    exact
      ⟨rfl, rfl, rfl, rfl, dipoleResult.2.2.2.2.2.2.1⟩
  have interpretation :
      context.ResponseDifferenceInterpretationAt
        framework.sharedBodyDependentSelfGravityModel := by
    intro _ _ _ _ _
    exact dipoleResult.2.2.2.2.2.2.2.1
  exact ⟨setup, responseCalculation, effectCalculation, interpretation⟩

/-!
Eardley's source route begins with the generalized EIH description by a
field-dependent compact-body mass, computes ordinary and compact-object
sensitivities, and derives scalar dipole radiation and orbital decay from
their difference. The relation stores no proof.
-/
def eardleySelfGravityDerivationObtains
    (framework : BinaryPulsarFramework T) :
    EardleySelfGravityDerivation -> Prop
  | .fieldDependentMassCompactSensitivityAndScalarDipoleRadiation =>
      framework.GeneralizedEIHSetup ∧
        framework.FieldDependentMassCalculation ∧
          framework.CompactSensitivitySetup ∧
            framework.NeutronStarSensitivityCalculation ∧
              framework.BlackHoleAndOrdinarySensitivityCalculation ∧
                framework.DipoleRadiationSetup ∧
                  framework.DipoleRadiationCalculation

/-!
The original field-dependent-mass, compact-sensitivity, and scalar-dipole
premises realize a source-sensitive mechanism without accepting an
established shared response or an ordinary mechanistic explanation.
-/
theorem
    field_dependent_mass_sensitivity_and_dipole_route_realize_source_mechanistic_self_gravity_explanation
    (framework : BinaryPulsarFramework T)
    (generalSetup : framework.GeneralizedEIHSetup)
    (massCalculation : framework.FieldDependentMassCalculation)
    (sensitivitySetup : framework.CompactSensitivitySetup)
    (neutronCalculation : framework.NeutronStarSensitivityCalculation)
    (blackHoleCalculation :
      framework.BlackHoleAndOrdinarySensitivityCalculation)
    (dipoleSetup : framework.DipoleRadiationSetup)
    (dipoleCalculation : framework.DipoleRadiationCalculation)
    (distinctBodyWitness :
      framework.ordinaryMatterBody ≠ framework.neutronStar)
    (distinctResponseWitness :
      framework.ordinarySensitivity ≠ framework.neutronStarSensitivity) :
    framework.sharedBodyDependentSelfGravityModel
      |>.DirectSourceMechanisticBodyDependentSelfGravityExplanationAt
        .fieldDependentMassCompactSensitivityAndScalarDipoleRadiation
          framework.eardleySelfGravityDerivationObtains := by
  have route :=
    framework.compact_sensitivity_and_dipole_routes_make_shared_route_applicable
      generalSetup massCalculation sensitivitySetup neutronCalculation
        blackHoleCalculation dipoleSetup dipoleCalculation
  have sourceRealized :
      framework.eardleySelfGravityDerivationObtains
        .fieldDependentMassCompactSensitivityAndScalarDipoleRadiation :=
    ⟨generalSetup, massCalculation, sensitivitySetup, neutronCalculation,
      blackHoleCalculation, dipoleSetup, dipoleCalculation⟩
  have distinctBody :
      framework.sharedBodyDependentSelfGravityModel.comparisonBody ≠
        framework.sharedBodyDependentSelfGravityModel.selectedBody := by
    simpa [sharedBodyDependentSelfGravityModel,
      BodyDependentSelfGravityContext.selectedModel,
      BodyDependentSelfGravityContext.calculationModelAt,
      toBodyDependentSelfGravityContext] using distinctBodyWitness
  have distinctResponse :
      framework.sharedBodyDependentSelfGravityModel.comparisonResponse ≠
        framework.sharedBodyDependentSelfGravityModel.selectedResponse := by
    simpa [sharedBodyDependentSelfGravityModel,
      BodyDependentSelfGravityContext.selectedModel,
      BodyDependentSelfGravityContext.calculationModelAt,
      toBodyDependentSelfGravityContext] using distinctResponseWitness
  exact
    framework.toBodyDependentSelfGravityContext
      |>.source_derivation_and_applicable_route_realize_source_mechanistic_body_dependent_self_gravity_explanation
        .fieldDependentMassCompactSensitivityAndScalarDipoleRadiation
          framework.eardleySelfGravityDerivationObtains sourceRealized route
            distinctBody distinctResponse

theorem compact_sensitivity_and_dipole_routes_establish_shared_response
    (framework : BinaryPulsarFramework T)
    (generalSetup : framework.GeneralizedEIHSetup)
    (massCalculation : framework.FieldDependentMassCalculation)
    (sensitivitySetup : framework.CompactSensitivitySetup)
    (neutronCalculation : framework.NeutronStarSensitivityCalculation)
    (blackHoleCalculation :
      framework.BlackHoleAndOrdinarySensitivityCalculation)
    (dipoleSetup : framework.DipoleRadiationSetup)
    (dipoleCalculation : framework.DipoleRadiationCalculation)
    (distinctBodyWitness :
      framework.ordinaryMatterBody ≠ framework.neutronStar)
    (distinctResponseWitness :
      framework.ordinarySensitivity ≠ framework.neutronStarSensitivity) :
    framework.toBodyDependentSelfGravityContext
      |>.EstablishedBodyDependentSelfGravityResponseAt
        framework.sharedBodyDependentSelfGravityModel := by
  apply
    framework.toBodyDependentSelfGravityContext
      |>.applicable_route_establishes_body_dependent_self_gravity_response
        (framework.compact_sensitivity_and_dipole_routes_make_shared_route_applicable
          generalSetup massCalculation sensitivitySetup neutronCalculation
            blackHoleCalculation dipoleSetup dipoleCalculation)
  · simpa [sharedBodyDependentSelfGravityModel,
      BodyDependentSelfGravityContext.selectedModel,
      BodyDependentSelfGravityContext.calculationModelAt,
      toBodyDependentSelfGravityContext] using distinctBodyWitness
  · simpa [sharedBodyDependentSelfGravityModel,
      BodyDependentSelfGravityContext.selectedModel,
      BodyDependentSelfGravityContext.calculationModelAt,
      toBodyDependentSelfGravityContext] using distinctResponseWitness

/--
Original Astrophysical Journal pp. L59-L61, especially eqs. (5), (7)-(10):
ordinary matter and the neutron star have distinct selected sensitivities in
one scalar-gravity binary setting, and the dipole orbital decay is attributed
to that sensitivity difference. Body and response noncollapse remain explicit
obligations rather than consequences of relation names.
-/
theorem compact_sensitivity_and_dipole_routes_exhibit_nonvacuous_shared_response
    (framework : BinaryPulsarFramework T)
    (generalSetup : framework.GeneralizedEIHSetup)
    (massCalculation : framework.FieldDependentMassCalculation)
    (sensitivitySetup : framework.CompactSensitivitySetup)
    (neutronCalculation : framework.NeutronStarSensitivityCalculation)
    (blackHoleCalculation :
      framework.BlackHoleAndOrdinarySensitivityCalculation)
    (dipoleSetup : framework.DipoleRadiationSetup)
    (dipoleCalculation : framework.DipoleRadiationCalculation)
    (distinctBodyWitness :
      framework.ordinaryMatterBody ≠ framework.neutronStar)
    (distinctResponseWitness :
      framework.ordinarySensitivity ≠ framework.neutronStarSensitivity) :
    framework.sharedBodyDependentSelfGravityModel
      |>.NonvacuousBodyDependentSelfGravityResponseAt := by
  exact
    (framework.compact_sensitivity_and_dipole_routes_establish_shared_response
      generalSetup massCalculation sensitivitySetup neutronCalculation
        blackHoleCalculation dipoleSetup dipoleCalculation
          distinctBodyWitness distinctResponseWitness).2

/--
Eardley's calculated sensitivity difference mechanistically explains the
selected scalar dipole orbital decay. The result retains Eardley's compact
bodies, sensitivities, local scalar field, radiation effect, and regime.
-/
theorem compact_sensitivity_and_dipole_routes_realize_mechanistic_self_gravity_explanation
    (framework : BinaryPulsarFramework T)
    (generalSetup : framework.GeneralizedEIHSetup)
    (massCalculation : framework.FieldDependentMassCalculation)
    (sensitivitySetup : framework.CompactSensitivitySetup)
    (neutronCalculation : framework.NeutronStarSensitivityCalculation)
    (blackHoleCalculation :
      framework.BlackHoleAndOrdinarySensitivityCalculation)
    (dipoleSetup : framework.DipoleRadiationSetup)
    (dipoleCalculation : framework.DipoleRadiationCalculation)
    (distinctBodyWitness :
      framework.ordinaryMatterBody ≠ framework.neutronStar)
    (distinctResponseWitness :
      framework.ordinarySensitivity ≠ framework.neutronStarSensitivity) :
    framework.sharedBodyDependentSelfGravityModel
      |>.DirectMechanisticBodyDependentSelfGravityExplanationAt := by
  exact
    framework.toBodyDependentSelfGravityContext
      |>.established_response_realizes_mechanistic_explanation
        (framework.compact_sensitivity_and_dipole_routes_establish_shared_response
          generalSetup massCalculation sensitivitySetup neutronCalculation
            blackHoleCalculation dipoleSetup dipoleCalculation
              distinctBodyWitness distinctResponseWitness)

theorem eardley_self_gravity_model_inputs_establish_theory_model_grounding
    (framework : BinaryPulsarFramework T)
    (generalSetup : framework.GeneralizedEIHSetup)
    (massCalculation : framework.FieldDependentMassCalculation)
    (sensitivitySetup : framework.CompactSensitivitySetup)
    (dipoleSetup : framework.DipoleRadiationSetup)
    (distinctBodyWitness :
      framework.ordinaryMatterBody ≠ framework.neutronStar) :
    framework.toBodyDependentSelfGravityContext
      |>.TheoryModelGroundingAt
        framework.toBodyDependentSelfGravityInterpretation
          .dickeBransJordanCompactBinary
            .psr1913LikeCompactBinary
              framework.sharedBodyDependentSelfGravityModel := by
  let context := framework.toBodyDependentSelfGravityContext
  have massResult := massCalculation generalSetup
  have sharedSetup :
      context.CommonFieldSetupAt
        framework.sharedBodyDependentSelfGravityModel := by
    exact
      ⟨framework.body_dependent_self_gravity_model_retains_paper_semantics,
        ⟨rfl, rfl, generalSetup.2.1⟩,
        ⟨rfl, rfl, sensitivitySetup.2.2.1⟩,
        ⟨rfl, rfl, sensitivitySetup.1⟩,
        ⟨rfl, rfl, rfl, rfl, dipoleSetup.2.1, dipoleSetup.2.2⟩,
        ⟨rfl, rfl, rfl, massResult.1⟩⟩
  have sharedBodyWitness :
      framework.sharedBodyDependentSelfGravityModel.comparisonBody ≠
        framework.sharedBodyDependentSelfGravityModel.selectedBody := by
    simpa [sharedBodyDependentSelfGravityModel,
      BodyDependentSelfGravityContext.selectedModel,
      BodyDependentSelfGravityContext.calculationModelAt,
      toBodyDependentSelfGravityContext] using distinctBodyWitness
  apply
    framework.toBodyDependentSelfGravityContext
      |>.theory_model_inputs_establish_grounding
        framework.toBodyDependentSelfGravityInterpretation
  · exact ⟨sharedSetup, sharedBodyWitness⟩
  · exact
      ⟨rfl, rfl,
        framework.body_dependent_self_gravity_model_retains_paper_semantics⟩
  · exact
      ⟨rfl, rfl,
        framework.body_dependent_self_gravity_model_retains_paper_semantics⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem compact_sensitivity_and_dipole_routes_establish_grounded_shared_response
    (framework : BinaryPulsarFramework T)
    (generalSetup : framework.GeneralizedEIHSetup)
    (massCalculation : framework.FieldDependentMassCalculation)
    (sensitivitySetup : framework.CompactSensitivitySetup)
    (neutronCalculation : framework.NeutronStarSensitivityCalculation)
    (blackHoleCalculation :
      framework.BlackHoleAndOrdinarySensitivityCalculation)
    (dipoleSetup : framework.DipoleRadiationSetup)
    (dipoleCalculation : framework.DipoleRadiationCalculation)
    (distinctBodyWitness :
      framework.ordinaryMatterBody ≠ framework.neutronStar)
    (distinctResponseWitness :
      framework.ordinarySensitivity ≠ framework.neutronStarSensitivity) :
    framework.toBodyDependentSelfGravityContext
      |>.TheoryModelGroundedBodyDependentSelfGravityResponseAt
        framework.toBodyDependentSelfGravityInterpretation
          .dickeBransJordanCompactBinary
            .psr1913LikeCompactBinary
              framework.sharedBodyDependentSelfGravityModel := by
  have established :=
    framework.compact_sensitivity_and_dipole_routes_establish_shared_response
      generalSetup massCalculation sensitivitySetup neutronCalculation
        blackHoleCalculation dipoleSetup dipoleCalculation
          distinctBodyWitness distinctResponseWitness
  exact
    framework.toBodyDependentSelfGravityContext
      |>.established_response_and_grounding_establish_grounded_response
        established
        (framework.eardley_self_gravity_model_inputs_establish_theory_model_grounding
          generalSetup massCalculation sensitivitySetup dipoleSetup
            distinctBodyWitness)

theorem grounded_eardley_response_transfers_every_shared_claim
    (framework : BinaryPulsarFramework T)
    (grounded :
      framework.toBodyDependentSelfGravityContext
        |>.TheoryModelGroundedBodyDependentSelfGravityResponseAt
          framework.toBodyDependentSelfGravityInterpretation
            .dickeBransJordanCompactBinary
              .psr1913LikeCompactBinary
                framework.sharedBodyDependentSelfGravityModel) :
    ∀ claim : BodyDependentSelfGravityClaim,
      (framework.toBodyDependentSelfGravityContext.toTheoryModelContext
        framework.toBodyDependentSelfGravityInterpretation
        |>.theoryEntails
          (BodyDependentSelfGravityContext.theoryAt
            EardleySelfGravityTheory.dickeBransJordanCompactBinary
              framework.sharedBodyDependentSelfGravityModel)
          claim ()) ∧
        (framework.toBodyDependentSelfGravityContext.toTheoryModelContext
          framework.toBodyDependentSelfGravityInterpretation
          |>.trueIn
            (BodyDependentSelfGravityContext.worldAt
              EardleySelfGravityWorld.psr1913LikeCompactBinary
                framework.sharedBodyDependentSelfGravityModel)
            claim ()) :=
  framework.toBodyDependentSelfGravityContext
    |>.grounded_response_transfers_all_claims_to_theory_and_world
      grounded


namespace Countermodels

structure ReducedCompactBinaryDipoleReadout where
  firstBodySensitivityValue : Real
  secondBodySensitivityValue : Real
  calculatedScalarDipolePowerValue : Real
  observedExcessRadiationPowerValue : Real
  dipoleCalculationResidualValue : Real

def ReducedCompactBinaryDipoleReadout.HasDifferentCompactBodySensitivities
    (readout : ReducedCompactBinaryDipoleReadout) : Prop :=
  readout.firstBodySensitivityValue ≠
    readout.secondBodySensitivityValue

def ReducedCompactBinaryDipoleReadout.HasCompletedScalarDipoleCalculation
    (readout : ReducedCompactBinaryDipoleReadout) : Prop :=
  readout.dipoleCalculationResidualValue = 0 ∧
    0 < readout.calculatedScalarDipolePowerValue

def ReducedCompactBinaryDipoleReadout.HasObservedExcessRadiation
    (readout : ReducedCompactBinaryDipoleReadout) : Prop :=
  0 < readout.observedExcessRadiationPowerValue

noncomputable def distinctSensitivitiesWithoutDipoleCalculation :
    ReducedCompactBinaryDipoleReadout where
  firstBodySensitivityValue := 0
  secondBodySensitivityValue := 1
  calculatedScalarDipolePowerValue := 0
  observedExcessRadiationPowerValue := 0
  dipoleCalculationResidualValue := 1

theorem distinct_compact_sensitivities_do_not_supply_scalar_dipole_radiation :
    distinctSensitivitiesWithoutDipoleCalculation.HasDifferentCompactBodySensitivities ∧
      ¬distinctSensitivitiesWithoutDipoleCalculation.HasCompletedScalarDipoleCalculation := by
  norm_num [
    ReducedCompactBinaryDipoleReadout.HasDifferentCompactBodySensitivities,
    ReducedCompactBinaryDipoleReadout.HasCompletedScalarDipoleCalculation,
    distinctSensitivitiesWithoutDipoleCalculation]

noncomputable def calculatedDipoleWithoutObservedExcess :
    ReducedCompactBinaryDipoleReadout where
  firstBodySensitivityValue := 0
  secondBodySensitivityValue := 1
  calculatedScalarDipolePowerValue := 1
  observedExcessRadiationPowerValue := 0
  dipoleCalculationResidualValue := 0

theorem calculated_scalar_dipole_does_not_establish_an_observed_binary_excess :
    calculatedDipoleWithoutObservedExcess.HasCompletedScalarDipoleCalculation ∧
      ¬calculatedDipoleWithoutObservedExcess.HasObservedExcessRadiation := by
  norm_num [
    ReducedCompactBinaryDipoleReadout.HasCompletedScalarDipoleCalculation,
    ReducedCompactBinaryDipoleReadout.HasObservedExcessRadiation,
    calculatedDipoleWithoutObservedExcess]

structure ReducedPulsarClockReadout where
  firstLocalTickIntervalValue : Real
  secondLocalTickIntervalValue : Real
  pureTimeDilationContributionValue : Real

def ReducedPulsarClockReadout.HasOrbitalLocalClockVariation
    (readout : ReducedPulsarClockReadout) : Prop :=
  readout.firstLocalTickIntervalValue ≠
    readout.secondLocalTickIntervalValue

def ReducedPulsarClockReadout.HasPureTimeDilationExplanation
    (readout : ReducedPulsarClockReadout) : Prop :=
  readout.secondLocalTickIntervalValue -
      readout.firstLocalTickIntervalValue =
    readout.pureTimeDilationContributionValue

noncomputable def intrinsicClockVariationWithoutPureTimeDilation :
    ReducedPulsarClockReadout where
  firstLocalTickIntervalValue := 1
  secondLocalTickIntervalValue := 2
  pureTimeDilationContributionValue := 0

theorem true_orbital_clock_variation_is_not_pure_external_time_dilation :
    intrinsicClockVariationWithoutPureTimeDilation.HasOrbitalLocalClockVariation ∧
      ¬intrinsicClockVariationWithoutPureTimeDilation.HasPureTimeDilationExplanation := by
  constructor
  · norm_num [ReducedPulsarClockReadout.HasOrbitalLocalClockVariation,
      intrinsicClockVariationWithoutPureTimeDilation]
  · intro explanation
    norm_num [ReducedPulsarClockReadout.HasPureTimeDilationExplanation,
      intrinsicClockVariationWithoutPureTimeDilation] at explanation
    exact (one_ne_zero : (1 : Real) ≠ 0) explanation

end Countermodels

end BinaryPulsarFramework

end PhysicsLogic.Papers.Eardley1975
