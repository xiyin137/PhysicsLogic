import PhysicsLogic.Framework.AcceleratedFrameGravity
import PhysicsLogic.Framework.GravitationalFrequencyShift
import PhysicsLogic.Framework.GravitationalRayDeflection
import PhysicsLogic.Philosophy.Measurement
import PhysicsLogic.Paradigm.EquivalencePrinciples
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Einstein's 1911 Light-Propagation Paper

This module parses Einstein's original 1911 argument from universal free fall
to the equivalence hypothesis, the weight of energy, gravitational clock and
frequency comparison, position-dependent coordinate light speed, and
first-order light deflection.

The accelerated-frame Doppler calculation, cyclic energy argument, Huygens
construction, and solar integral evaluation remain explicit
proposition-valued hypotheses. The printed first-order frequency,
coordinate-light-speed, local-curvature, deflection-integral, and reported
solar formulas are retained as paper-local scalar propositions bound to
selected physical readouts. Lean checks the deductions from their stated
outputs and preserves the paper's first-order scope and evidential cautions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Einstein1911

open PhysicsLogic.Paradigm
open PhysicsLogic.Framework

/-!
Journal p. 905 separates the predicted gravitational shift from pressure and
temperature effects on solar lines. The following first-order additive model
makes the identifiability issue explicit; no historical fit or quantitative
bound on those effects is asserted.
-/
namespace SpectralIdentification

open PhysicsLogic.Paradigm.ScaleAndRegime

/-- First-order additive relative shifts; not an assertion of a historical spectral fit. -/
structure ShiftDecomposition where
  gravitational : Real
  pressure : Real
  thermal : Real

def ShiftDecomposition.observed (shifts : ShiftDecomposition) : Real :=
  shifts.gravitational + shifts.pressure + shifts.thermal

def ShiftDecomposition.MatchesRecordWithin
    (shifts : ShiftDecomposition) (record contaminationBound : Real) : Prop :=
  shifts.observed = record /\ abs (shifts.pressure + shifts.thermal) <= contaminationBound

def positiveGravityArgument (record contaminationBound : Real) :
    ScopedArgumentContext ShiftDecomposition where
  premisesHold := fun shifts =>
    shifts.MatchesRecordWithin record contaminationBound /\ contaminationBound < record
  conclusionHolds := fun shifts => 0 < shifts.gravitational

theorem a_resolved_positive_record_establishes_positive_gravity
    (record contaminationBound : Real) :
    (positiveGravityArgument record contaminationBound).Sound := by
  intro shifts premises
  have upper : shifts.pressure + shifts.thermal <= contaminationBound :=
    (le_abs_self _).trans premises.1.2
  have sum := premises.1.1
  change shifts.gravitational + shifts.pressure + shifts.thermal = record at sum
  change 0 < shifts.gravitational
  linarith [premises.2]

def shiftRecordAccess (contaminationBound : Real) :
    PhysicsLogic.Philosophy.Measurement.RecordAccessContext ShiftDecomposition Unit Real Real where
  admissible := fun shifts => abs (shifts.pressure + shifts.thermal) <= contaminationBound
  recordAt := fun _ shifts => shifts.observed
  valueAt := ShiftDecomposition.gravitational

theorem a_calibrated_record_constrains_positive_gravity
    (record contaminationBound : Real) (nonnegative : 0 <= contaminationBound)
    (resolved : contaminationBound < record) :
    (shiftRecordAccess contaminationBound).RecordConstrainsValueAt () record
      (fun gravitational => 0 < gravitational) := by
  refine ⟨⟨⟨record, 0, 0⟩, ?_, ?_⟩, ?_⟩
  · simpa [shiftRecordAccess] using nonnegative
  · simp [shiftRecordAccess, ShiftDecomposition.observed]
  · intro shifts compatible
    exact a_resolved_positive_record_establishes_positive_gravity record contaminationBound
      shifts ⟨⟨compatible.2, compatible.1⟩, resolved⟩

namespace Controls

/-- Synthetic data at the printed predicted scale, not historical observations. -/
noncomputable def nominalRelativeShift : Real := 2 / 10 ^ 6

noncomputable def gravityExplanation : ShiftDecomposition := ⟨nominalRelativeShift, 0, 0⟩
noncomputable def nongravitationalExplanation : ShiftDecomposition :=
  ⟨0, nominalRelativeShift / 2, nominalRelativeShift / 2⟩

theorem the_same_positive_record_has_two_admissible_explanations :
    gravityExplanation.MatchesRecordWithin nominalRelativeShift nominalRelativeShift /\
      nongravitationalExplanation.MatchesRecordWithin nominalRelativeShift nominalRelativeShift /\
      gravityExplanation.observed = nongravitationalExplanation.observed := by
  norm_num [nominalRelativeShift, ShiftDecomposition.MatchesRecordWithin, ShiftDecomposition.observed,
    gravityExplanation, nongravitationalExplanation]

theorem unresolved_contamination_makes_this_record_inconclusive :
    (positiveGravityArgument nominalRelativeShift nominalRelativeShift).InconclusiveOn
      (fun shifts => shifts.MatchesRecordWithin nominalRelativeShift nominalRelativeShift) := by
  exact ⟨⟨gravityExplanation, the_same_positive_record_has_two_admissible_explanations.1,
      by norm_num [nominalRelativeShift, positiveGravityArgument, gravityExplanation]⟩,
    ⟨nongravitationalExplanation, the_same_positive_record_has_two_admissible_explanations.2.1,
      by simp [positiveGravityArgument, nongravitationalExplanation]⟩⟩

theorem this_record_neither_establishes_nor_refutes_positive_gravity :
    Not (forall shifts : ShiftDecomposition, shifts.MatchesRecordWithin nominalRelativeShift nominalRelativeShift -> 0 < shifts.gravitational) /\
      Not (forall shifts : ShiftDecomposition, shifts.MatchesRecordWithin nominalRelativeShift nominalRelativeShift -> Not (0 < shifts.gravitational)) :=
  (positiveGravityArgument nominalRelativeShift nominalRelativeShift).inconclusive_constraints_entail_neither_alternative
    _ unresolved_contamination_makes_this_record_inconclusive

theorem failure_of_the_resolution_condition_is_not_a_refutation :
    Not ((positiveGravityArgument nominalRelativeShift nominalRelativeShift).premisesHold gravityExplanation) /\
      (positiveGravityArgument nominalRelativeShift nominalRelativeShift).conclusionHolds gravityExplanation := by
  norm_num [nominalRelativeShift, positiveGravityArgument, gravityExplanation]

theorem restricting_to_a_calibrated_nuisance_class_resolves_the_record :
    forall shifts : ShiftDecomposition, shifts.MatchesRecordWithin nominalRelativeShift (nominalRelativeShift / 2) -> 0 < shifts.gravitational := by
  intro shifts matched
  exact (positiveGravityArgument nominalRelativeShift (nominalRelativeShift / 2)).sound_argument_establishes_its_conclusion
    (a_resolved_positive_record_establishes_positive_gravity nominalRelativeShift (nominalRelativeShift / 2)) shifts
    ⟨matched, by norm_num [nominalRelativeShift]⟩

theorem the_calibrated_class_is_nonempty_and_excludes_the_alternative :
    gravityExplanation.MatchesRecordWithin nominalRelativeShift (nominalRelativeShift / 2) /\
      Not (nongravitationalExplanation.MatchesRecordWithin nominalRelativeShift (nominalRelativeShift / 2)) := by
  norm_num [nominalRelativeShift, ShiftDecomposition.MatchesRecordWithin, ShiftDecomposition.observed,
    gravityExplanation, nongravitationalExplanation]

/-- Both contributions are positive; the calibrated bound does not identify their split. -/
noncomputable def partlyNongravitationalExplanation : ShiftDecomposition :=
  ⟨nominalRelativeShift / 2, nominalRelativeShift / 2, 0⟩

theorem the_calibrated_record_determines_sign_but_not_exact_gravity :
    (shiftRecordAccess (nominalRelativeShift / 2)).RecordConstrainsValueAt
        () nominalRelativeShift (fun gravitational => 0 < gravitational) /\
      Not (exists gravitational,
        (shiftRecordAccess (nominalRelativeShift / 2)).RecordDeterminesValueAt
          () nominalRelativeShift gravitational) := by
  constructor
  · exact a_calibrated_record_constrains_positive_gravity _ _
      (by norm_num [nominalRelativeShift]) (by norm_num [nominalRelativeShift])
  · have ambiguity := (shiftRecordAccess (nominalRelativeShift / 2)).ambiguous_record_does_not_determine_a_value
      () gravityExplanation partlyNongravitationalExplanation
      (by norm_num [shiftRecordAccess, gravityExplanation, nominalRelativeShift])
      (by norm_num [shiftRecordAccess, partlyNongravitationalExplanation, nominalRelativeShift])
      (by norm_num [shiftRecordAccess, ShiftDecomposition.observed, gravityExplanation,
        partlyNongravitationalExplanation, nominalRelativeShift])
      (by norm_num [shiftRecordAccess, gravityExplanation,
        partlyNongravitationalExplanation, nominalRelativeShift])
    simpa [shiftRecordAccess, ShiftDecomposition.observed, gravityExplanation] using ambiguity

theorem the_shared_record_constraint_retains_gravity_for_each_compatible_case
    (shifts : ShiftDecomposition)
    (compatible : (shiftRecordAccess (nominalRelativeShift / 2)).RecordFiberAt
      () nominalRelativeShift shifts) : 0 < shifts.gravitational :=
  (shiftRecordAccess (nominalRelativeShift / 2)).record_constraint_holds_on_compatible_configuration
    () nominalRelativeShift (fun gravitational => 0 < gravitational)
    the_calibrated_record_determines_sign_but_not_exact_gravity.1 shifts compatible

end Controls
end SpectralIdentification

universe u

structure LightGravityTypes where
  Description : Type u
  Regime : Type u
  CoordinateSystem : Type u
  Location : Type u
  Clock : Type u
  Body : Type u
  FreeFallResult : Type u
  EnergyPacket : Type u
  Signal : Type u
  Frequency : Type u
  PotentialDifference : Type u
  Mass : Type u
  LightSpeed : Type u
  LightRay : Type u
  Phenomenon : Type u

inductive Einstein1911FrequencyTheory where
  | equivalenceBasedFirstOrderGravity

inductive Einstein1911FrequencyWorld where
  | selectedStationaryClockComparison

/-- Typed name for the original accelerated-frame frequency-shift route. -/
inductive Einstein1911FrequencyShiftDerivation where
  | acceleratedFrameDopplerClockComparison
deriving DecidableEq, Repr

inductive Einstein1911DeflectionTheory where
  | equivalenceBasedFirstOrderGravity

inductive Einstein1911DeflectionWorld where
  | selectedSolarGrazingRay

/-- Typed name for the original coordinate-speed/Huygens deflection route. -/
inductive Einstein1911RayDeflectionDerivation where
  | coordinateLightSpeedHuygensSolarDeflection
deriving DecidableEq, Repr

/-- Typed source for the 1911 accelerated-clock/coordinate-speed optical join. -/
inductive Einstein1911OpticalHandoffDerivation where
  | acceleratedClockCoordinateSpeedHuygensSolarOptics
deriving DecidableEq, Repr

/-- Theory role for the paper's first-order accelerated-frame comparison. -/
inductive Einstein1911AcceleratedFrameTheory where
  | equivalenceBasedFirstOrderGravity

/-- The paper's homogeneous-field mechanical comparison route. -/
inductive Einstein1911AcceleratedFrameDerivation where
  | homogeneousFieldMatchedAccelerationMechanicalComparison
deriving DecidableEq, Repr

/-- Data identifying the represented accelerated-frame comparison. -/
structure Einstein1911AcceleratedFrameWorld (T : LightGravityTypes) where
  gravitationalFrame : T.CoordinateSystem
  acceleratedFrame : T.CoordinateSystem
  body : T.Body
  regime : T.Regime

structure ArcsecondHundredths where
  hundredths : Nat
deriving DecidableEq, Repr

def solarDeflection1911 : ArcsecondHundredths where
  hundredths := 83

def ArcsecondHundredths.Nonzero
    (value : ArcsecondHundredths) : Prop :=
  value.hundredths ≠ 0

theorem solarDeflection1911_is_nonzero :
    ArcsecondHundredths.Nonzero solarDeflection1911 := by
  simp [ArcsecondHundredths.Nonzero, solarDeflection1911]

/--
Paper-local scalar readout for the original pp. 903-906 optical formulas.
The values are selected physical readouts; Lean retains the printed
first-order relations without importing a later metric or clock model.
-/
structure FirstOrderOpticalFormulaReadout where
  emittedFrequencyValue : Real
  receivedFrequencyValue : Real
  accelerationValue : Real
  heightDifferenceValue : Real
  potentialDifferenceValue : Real
  referenceLightSpeedValue : Real
  coordinateLightSpeedValue : Real
  solarRelativeRedshiftValue : Real

namespace FirstOrderOpticalFormulaReadout

/--
The source compares nonzero emitted frequencies against a positive reference
light speed. No sign for the potential is built into the generic formula:
the negative solar potential appears only in the reported redshift branch.
-/
def FormulaDomainAt
    (readout : FirstOrderOpticalFormulaReadout) : Prop :=
  0 < readout.referenceLightSpeedValue /\
    readout.emittedFrequencyValue ≠ 0

/--
Journal p. 903, equation (2):
`nu_1 = nu_2 (1 + gamma h / c^2)`.
-/
def EquationTwoAt
    (readout : FirstOrderOpticalFormulaReadout) : Prop :=
  readout.receivedFrequencyValue =
    readout.emittedFrequencyValue *
      (1 +
        readout.accelerationValue * readout.heightDifferenceValue /
          readout.referenceLightSpeedValue ^ 2)

/--
Journal p. 904, equation (2a):
`nu_1 = nu_2 (1 + Phi / c^2)`.
-/
def EquationTwoAAt
    (readout : FirstOrderOpticalFormulaReadout) : Prop :=
  readout.receivedFrequencyValue =
    readout.emittedFrequencyValue *
      (1 +
        readout.potentialDifferenceValue /
          readout.referenceLightSpeedValue ^ 2)

/--
Journal p. 906, equation (3), retained with the paper's own first-order
notation: `c = c_0 (1 + Phi / c^2)`. The local coordinate speed therefore
appears both on the left and in the displayed denominator.
-/
def EquationThreeAt
    (readout : FirstOrderOpticalFormulaReadout) : Prop :=
  readout.coordinateLightSpeedValue =
    readout.referenceLightSpeedValue *
      (1 +
        readout.potentialDifferenceValue /
          readout.coordinateLightSpeedValue ^ 2)

/--
Journal pp. 904-905: for the solar surface-to-Earth comparison,
`nu = nu_0 (1 + Phi / c^2)` and
`(nu_0 - nu) / nu_0 = -Phi / c^2 = 2 * 10^-6`.
-/
def SolarRelativeRedshiftAt
    (readout : FirstOrderOpticalFormulaReadout) : Prop :=
  readout.solarRelativeRedshiftValue =
      (readout.emittedFrequencyValue - readout.receivedFrequencyValue) /
        readout.emittedFrequencyValue /\
    readout.solarRelativeRedshiftValue =
        -(readout.potentialDifferenceValue /
          readout.referenceLightSpeedValue ^ 2) /\
      readout.solarRelativeRedshiftValue = (2 : Real) / 10 ^ 6

/- The actual selected solar readout and reported magnitude do not assume
their further identification with the gravitational potential. -/
def SolarFrequencyReadoutAt
    (readout : FirstOrderOpticalFormulaReadout) : Prop :=
  readout.solarRelativeRedshiftValue =
      (readout.emittedFrequencyValue - readout.receivedFrequencyValue) /
        readout.emittedFrequencyValue /\
    readout.solarRelativeRedshiftValue = (2 : Real) / 10 ^ 6

/- Equation (2a) determines the fractional shift whenever its emitted
frequency is nonzero; no separate redshift law is an imported input. -/
theorem equation_two_a_derives_fractional_gravitational_redshift
    (readout : FirstOrderOpticalFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (equationTwoA : readout.EquationTwoAAt) :
    (readout.emittedFrequencyValue - readout.receivedFrequencyValue) /
        readout.emittedFrequencyValue =
      -(readout.potentialDifferenceValue /
        readout.referenceLightSpeedValue ^ 2) := by
  rw [equationTwoA]
  field_simp [domain.2]
  ring

/- The sign of the predicted frequency displacement is fixed by the source
potential because the reference light speed has strictly positive square. -/
theorem equation_two_a_has_positive_redshift_iff_negative_potential
    (readout : FirstOrderOpticalFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (equationTwoA : readout.EquationTwoAAt) :
    0 <
        (readout.emittedFrequencyValue - readout.receivedFrequencyValue) /
          readout.emittedFrequencyValue ↔
      readout.potentialDifferenceValue < 0 := by
  rw [readout.equation_two_a_derives_fractional_gravitational_redshift
    domain equationTwoA]
  have speedSquarePositive : 0 < readout.referenceLightSpeedValue ^ 2 :=
    sq_pos_of_pos domain.1
  constructor
  · intro positiveRedshift
    have negativeRatio :
        readout.potentialDifferenceValue /
          readout.referenceLightSpeedValue ^ 2 < 0 := by
      linarith
    rcases (div_neg_iff).1 negativeRatio with
      ⟨_positivePotential, negativeSquare⟩ |
        ⟨negativePotential, _positiveSquare⟩
    · linarith
    · exact negativePotential
  · intro negativePotential
    have negativeRatio :=
      div_neg_of_neg_of_pos negativePotential speedSquarePositive
    linarith

theorem equation_two_a_and_solar_readout_derive_reported_redshift
    (readout : FirstOrderOpticalFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (equationTwoA : readout.EquationTwoAAt)
    (solarReadout : readout.SolarFrequencyReadoutAt) :
    readout.SolarRelativeRedshiftAt := by
  refine ⟨solarReadout.1, ?_, solarReadout.2⟩
  rw [solarReadout.1]
  exact
    readout.equation_two_a_derives_fractional_gravitational_redshift
      domain equationTwoA

def FrequencySourceInputsAt
    (readout : FirstOrderOpticalFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationTwoAt /\
      readout.EquationTwoAAt /\
        readout.SolarFrequencyReadoutAt

def FrequencySourceFormulaAt
    (readout : FirstOrderOpticalFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationTwoAt /\
      readout.EquationTwoAAt /\
        readout.SolarRelativeRedshiftAt

theorem frequency_source_inputs_derive_full_reported_redshift_formula
    (readout : FirstOrderOpticalFormulaReadout)
    (inputs : readout.FrequencySourceInputsAt) :
    readout.FrequencySourceFormulaAt := by
  obtain ⟨domain, equationTwo, equationTwoA, solarReadout⟩ := inputs
  exact
    ⟨domain, equationTwo, equationTwoA,
      readout.equation_two_a_and_solar_readout_derive_reported_redshift
        domain equationTwoA solarReadout⟩

def CoordinateLightSpeedSourceFormulaAt
    (readout : FirstOrderOpticalFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationThreeAt

/-- Replacing `gamma h` by the selected potential difference yields (2a). -/
theorem equation_two_and_potential_identification_yield_equation_two_a
    (readout : FirstOrderOpticalFormulaReadout)
    (equationTwo : readout.EquationTwoAt)
    (potentialIdentification :
      readout.potentialDifferenceValue =
        readout.accelerationValue * readout.heightDifferenceValue) :
    readout.EquationTwoAAt := by
  simpa [EquationTwoAt, EquationTwoAAt, potentialIdentification] using
    equationTwo

/-- At zero potential difference, equation (2a) returns equal frequencies. -/
theorem equation_two_a_at_zero_potential_recovers_equal_frequencies
    (readout : FirstOrderOpticalFormulaReadout)
    (equationTwoA : readout.EquationTwoAAt)
    (zeroPotential : readout.potentialDifferenceValue = 0) :
    readout.receivedFrequencyValue = readout.emittedFrequencyValue := by
  simpa [EquationTwoAAt, zeroPotential] using equationTwoA

/-- At zero potential, the printed equation (3) returns the reference speed. -/
theorem equation_three_at_zero_potential_recovers_reference_speed
    (readout : FirstOrderOpticalFormulaReadout)
    (equationThree : readout.EquationThreeAt)
    (zeroPotential : readout.potentialDifferenceValue = 0) :
    readout.coordinateLightSpeedValue =
      readout.referenceLightSpeedValue := by
  simpa [EquationThreeAt, zeroPotential] using equationThree

/-- The printed solar magnitude is positive; it is not a zero-shift label. -/
theorem solar_report_gives_positive_redshift_magnitude
    (readout : FirstOrderOpticalFormulaReadout)
    (solar : readout.SolarRelativeRedshiftAt) :
    0 < readout.solarRelativeRedshiftValue := by
  rw [solar.2.2]
  norm_num

namespace Countermodels

noncomputable def positivePotentialBlueShift :
    FirstOrderOpticalFormulaReadout where
  emittedFrequencyValue := 1
  receivedFrequencyValue := 2
  accelerationValue := 1
  heightDifferenceValue := 1
  potentialDifferenceValue := 1
  referenceLightSpeedValue := 1
  coordinateLightSpeedValue := 1
  solarRelativeRedshiftValue := -1

/- Equation (2a) predicts a blueshift for the opposite sign of potential;
neither a named gravitational shift nor a nonzero potential fixes redshift. -/
theorem equation_two_a_with_positive_potential_does_not_predict_redshift :
    positivePotentialBlueShift.FormulaDomainAt /\
      positivePotentialBlueShift.EquationTwoAAt /\
        0 < positivePotentialBlueShift.potentialDifferenceValue /\
          Not
            (0 <
              (positivePotentialBlueShift.emittedFrequencyValue -
                positivePotentialBlueShift.receivedFrequencyValue) /
                  positivePotentialBlueShift.emittedFrequencyValue) := by
  norm_num [FormulaDomainAt, EquationTwoAAt, positivePotentialBlueShift]

noncomputable def namedOpticalCalculationWithoutPrintedFormulas :
    FirstOrderOpticalFormulaReadout where
  emittedFrequencyValue := 1
  receivedFrequencyValue := 1 - (2 : Real) / 10 ^ 6
  accelerationValue := -(2 : Real) / 10 ^ 6
  heightDifferenceValue := 1
  potentialDifferenceValue := -(2 : Real) / 10 ^ 6
  referenceLightSpeedValue := 1
  coordinateLightSpeedValue := 0
  solarRelativeRedshiftValue := (2 : Real) / 10 ^ 6

def HasNamedOpticalCalculation
    (readout : FirstOrderOpticalFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.potentialDifferenceValue =
        readout.accelerationValue * readout.heightDifferenceValue /\
      readout.EquationTwoAt /\
        readout.EquationTwoAAt /\
          readout.SolarRelativeRedshiftAt

/--
The valid frequency comparison, potential identification, equations (2) and
(2a), and solar redshift value do not supply the separate coordinate-light-
speed equation (3).
-/
theorem named_optical_calculation_does_not_supply_printed_equations_two_two_a_and_three :
    HasNamedOpticalCalculation namedOpticalCalculationWithoutPrintedFormulas /\
      Not
        (namedOpticalCalculationWithoutPrintedFormulas.FrequencySourceFormulaAt /\
          CoordinateLightSpeedSourceFormulaAt
            namedOpticalCalculationWithoutPrintedFormulas) := by
  constructor
  · norm_num [HasNamedOpticalCalculation, FormulaDomainAt, EquationTwoAt,
      EquationTwoAAt, SolarRelativeRedshiftAt,
      namedOpticalCalculationWithoutPrintedFormulas]
  · intro formulas
    have equationThree := formulas.2.2
    norm_num [EquationThreeAt,
      namedOpticalCalculationWithoutPrintedFormulas] at equationThree

end Countermodels

end FirstOrderOpticalFormulaReadout

/--
Paper-local scalar readout for the original pp. 907-908 Huygens and solar
deflection formulas. Integral values are selected readouts: this layer
retains the printed physics logic without proving the calculus.
-/
structure FirstOrderDeflectionFormulaReadout where
  lowerPointLightSpeedValue : Real
  upperPointLightSpeedValue : Real
  phasePointSeparationValue : Real
  timeIncrementValue : Real
  referenceLightSpeedValue : Real
  normalCoordinateSpeedDerivativeValue : Real
  normalPotentialDerivativeValue : Real
  curvaturePerPathLengthValue : Real
  potentialGradientPathIntegralValue : Real
  deflectionAngleValue : Real
  gravitationalConstantValue : Real
  sourceMassValue : Real
  impactParameterValue : Real
  solarRadialIntegralValue : Real
  reportedSolarDeflectionRadianValue : Real
  reportedSolarDeflectionHundredthsValue : Nat

namespace FirstOrderDeflectionFormulaReadout

/--
The local wavefront comparison uses a nonzero point separation and a positive
reference light speed; the solar reduction additionally uses a positive
impact parameter.
-/
def FormulaDomainAt
    (readout : FirstOrderDeflectionFormulaReadout) : Prop :=
  0 < readout.referenceLightSpeedValue /\
    readout.phasePointSeparationValue ≠ 0 /\
      0 < readout.impactParameterValue

/--
Journal p. 907, the local Huygens increment before equation (4):
`((c_1 - c_2) dt) / l = -(partial c / partial n') dt`.
-/
def WavefrontIncrementAt
    (readout : FirstOrderDeflectionFormulaReadout) : Prop :=
  ((readout.lowerPointLightSpeedValue -
      readout.upperPointLightSpeedValue) *
      readout.timeIncrementValue) /
      readout.phasePointSeparationValue =
    -readout.normalCoordinateSpeedDerivativeValue *
      readout.timeIncrementValue

/--
Journal p. 907, curvature per path length:
`-(1/c)(partial c / partial n')`,
or by equation (3), `-(1/c^2)(partial Phi / partial n')`.
-/
def LocalCurvatureAt
    (readout : FirstOrderDeflectionFormulaReadout) : Prop :=
  readout.curvaturePerPathLengthValue =
      -(1 / readout.referenceLightSpeedValue) *
        readout.normalCoordinateSpeedDerivativeValue /\
    readout.curvaturePerPathLengthValue =
      -(1 / readout.referenceLightSpeedValue ^ 2) *
        readout.normalPotentialDerivativeValue

/--
Journal p. 907, equation (4):
`alpha = -(1/c^2) integral (partial Phi / partial n') ds`.
-/
def EquationFourAt
    (readout : FirstOrderDeflectionFormulaReadout) : Prop :=
  readout.deflectionAngleValue =
    -(1 / readout.referenceLightSpeedValue ^ 2) *
      readout.potentialGradientPathIntegralValue

/--
Journal p. 908, the point-mass solar reduction:
`alpha = (1/c^2) integral (k M / r^2) cos(theta) ds
       = 2 k M / (c^2 Delta)`.
The integral is retained as a selected scalar readout rather than proved.
-/
def SolarPointMassReductionAt
    (readout : FirstOrderDeflectionFormulaReadout) : Prop :=
  readout.solarRadialIntegralValue =
      2 * readout.gravitationalConstantValue * readout.sourceMassValue /
        readout.impactParameterValue /\
    readout.deflectionAngleValue =
        readout.solarRadialIntegralValue /
          readout.referenceLightSpeedValue ^ 2 /\
      readout.deflectionAngleValue =
        2 * readout.gravitationalConstantValue * readout.sourceMassValue /
          (readout.referenceLightSpeedValue ^ 2 *
            readout.impactParameterValue)

/--
Journal p. 908 reports the solar result as
`4 * 10^-6 = 0.83 arcseconds`.
-/
def ReportedSolarMagnitudeAt
    (readout : FirstOrderDeflectionFormulaReadout) : Prop :=
  readout.reportedSolarDeflectionRadianValue = (4 : Real) / 10 ^ 6 /\
    readout.reportedSolarDeflectionHundredthsValue =
      solarDeflection1911.hundredths

def SourceFormulaAt
    (readout : FirstOrderDeflectionFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.WavefrontIncrementAt /\
      readout.LocalCurvatureAt /\
        readout.EquationFourAt /\
          readout.SolarPointMassReductionAt /\
            readout.ReportedSolarMagnitudeAt

/-- A zero path-integrated normal gradient gives zero equation-(4) angle. -/
theorem equation_four_at_zero_gradient_integral_recovers_zero_angle
    (readout : FirstOrderDeflectionFormulaReadout)
    (equationFour : readout.EquationFourAt)
    (zeroIntegral : readout.potentialGradientPathIntegralValue = 0) :
    readout.deflectionAngleValue = 0 := by
  simpa [EquationFourAt, zeroIntegral] using equationFour

/-- The printed point-mass reduction gives zero angle at zero source mass. -/
theorem solar_point_mass_reduction_at_zero_mass_recovers_zero_angle
    (readout : FirstOrderDeflectionFormulaReadout)
    (solar : readout.SolarPointMassReductionAt)
    (zeroMass : readout.sourceMassValue = 0) :
    readout.deflectionAngleValue = 0 := by
  simpa [SolarPointMassReductionAt, zeroMass] using solar.2.2

/-- The reported solar radian magnitude is positive, not a zero-angle label. -/
theorem reported_solar_radian_magnitude_is_positive
    (readout : FirstOrderDeflectionFormulaReadout)
    (reported : readout.ReportedSolarMagnitudeAt) :
    0 < readout.reportedSolarDeflectionRadianValue := by
  rw [reported.1]
  norm_num

namespace Countermodels

def namedDeflectionCalculationWithoutPrintedFormulas :
    FirstOrderDeflectionFormulaReadout where
  lowerPointLightSpeedValue := 1
  upperPointLightSpeedValue := 1
  phasePointSeparationValue := 1
  timeIncrementValue := 0
  referenceLightSpeedValue := 1
  normalCoordinateSpeedDerivativeValue := 0
  normalPotentialDerivativeValue := 0
  curvaturePerPathLengthValue := 0
  potentialGradientPathIntegralValue := 0
  deflectionAngleValue := 0
  gravitationalConstantValue := 1
  sourceMassValue := 0
  impactParameterValue := 1
  solarRadialIntegralValue := 0
  reportedSolarDeflectionRadianValue := 0
  reportedSolarDeflectionHundredthsValue := 0

def HasNamedDeflectionCalculation
    (readout : FirstOrderDeflectionFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.WavefrontIncrementAt /\
      readout.LocalCurvatureAt /\
        readout.EquationFourAt /\
          readout.SolarPointMassReductionAt

/--
The valid local Huygens, curvature, equation-(4), and point-mass relations
do not supply the independently reported solar magnitude.
-/
theorem named_deflection_calculation_does_not_supply_printed_formulas :
    HasNamedDeflectionCalculation
        namedDeflectionCalculationWithoutPrintedFormulas /\
      Not namedDeflectionCalculationWithoutPrintedFormulas.SourceFormulaAt := by
  constructor
  · norm_num [HasNamedDeflectionCalculation, FormulaDomainAt,
      WavefrontIncrementAt, LocalCurvatureAt, EquationFourAt,
      SolarPointMassReductionAt, namedDeflectionCalculationWithoutPrintedFormulas]
  · intro formulas
    have reported := formulas.2.2.2.2.2
    have radian := reported.1
    norm_num [ReportedSolarMagnitudeAt,
      namedDeflectionCalculationWithoutPrintedFormulas] at radian

end Countermodels

end FirstOrderDeflectionFormulaReadout

/--
Paper-local physical vocabulary. Fields contain data and proposition-valued
relations only; none stores a proof of a desired conclusion.
-/
structure LightGravityFramework (T : LightGravityTypes) where
  firstOrderDescription : T.Description
  firstOrderRegime : T.Regime
  gravitationalFrame : T.CoordinateSystem
  acceleratedFrame : T.CoordinateSystem
  inertialFrame : T.CoordinateSystem
  lowerLocation : T.Location
  upperLocation : T.Location
  lowerClock : T.Clock
  upperClock : T.Clock
  selectedBody : T.Body
  selectedEnergy : T.EnergyPacket
  selectedSignal : T.Signal
  selectedRay : T.LightRay
  solarRedshift : T.Phenomenon
  solarDeflection : T.Phenomenon
  firstOrderOpticalFormulaReadout : FirstOrderOpticalFormulaReadout
  firstOrderDeflectionFormulaReadout : FirstOrderDeflectionFormulaReadout

  validity :
    ScaleAndRegime.ValidityContext T.Description T.Regime

  homogeneousGravitationalField :
    T.CoordinateSystem → T.Regime → Prop
  gravityFreeFrame :
    T.CoordinateSystem → T.Regime → Prop
  uniformlyAcceleratedFrame :
    T.CoordinateSystem → T.Regime → Prop
  accelerationMatchesGravity :
    T.CoordinateSystem → T.CoordinateSystem → T.Regime → Prop
  freeBodyAt :
    T.Body → T.CoordinateSystem → T.Regime → Prop
  freeFallResult :
    T.Body → T.CoordinateSystem → T.Regime → T.FreeFallResult
  sameFreeFallMotionIn :
    T.Body → T.CoordinateSystem → T.CoordinateSystem → T.Regime → Prop
  mechanicallyEquivalentFrames :
    T.CoordinateSystem → T.CoordinateSystem → T.Regime → Prop
  physicallyEquivalentForAllProcesses :
    T.CoordinateSystem → T.CoordinateSystem → T.Regime → Prop
  arbitraryGravitationalFieldEliminableByOneFrame :
    T.Regime → Prop

  energySentByRadiation :
    T.EnergyPacket → T.Location → T.Location → T.Regime → Prop
  gravitationalPotentialDifference :
    T.Location → T.Location → T.PotentialDifference → T.Regime → Prop
  radiationEnergyChangesAcrossPotential :
    T.EnergyPacket → T.Location → T.Location → T.Regime → Prop
  cyclicEnergyBalanceSatisfied :
    T.EnergyPacket → T.Location → T.Location → T.Regime → Prop
  inertialMassOfEnergy :
    T.EnergyPacket → T.Mass → Prop
  gravitationalMassOfEnergy :
    T.EnergyPacket → T.Mass → Prop
  inertialAndGravitationalMassEqualForEnergy :
    T.EnergyPacket → Prop

  clockAt : T.Clock → T.Location → T.Regime → Prop
  sameKindWhenCoLocated : T.Clock → T.Clock → Prop
  staticGravitationalComparison :
    T.Location → T.Location → T.Regime → Prop
  signalTransferred :
    T.Signal → T.Location → T.Location → T.Regime → Prop
  frequencyMeasuredBy :
    T.Signal → T.Clock → T.Location → T.Frequency → T.Regime → Prop
  formulaEmittedFrequencyValueRepresentsAt :
    Real → T.Signal → T.Location → T.Regime → Prop
  formulaReceivedFrequencyValueRepresentsAt :
    Real → T.Signal → T.Location → T.Regime → Prop
  formulaAccelerationHeightValuesRepresentComparisonAt :
    Real → Real → T.CoordinateSystem → T.CoordinateSystem →
      T.Location → T.Location → T.Regime → Prop
  formulaPotentialDifferenceValueRepresentsAt :
    Real → T.Location → T.Location → T.Regime → Prop
  formulaReferenceLightSpeedValueRepresentsAt :
    Real → T.Description → T.Regime → Prop
  formulaCoordinateLightSpeedValueRepresentsAt :
    Real → T.Location → T.Regime → Prop
  formulaSolarRelativeRedshiftValueRepresentsAt :
    Real → T.Phenomenon → T.Signal → T.Regime → Prop
  acceleratedFrameDopplerRelation :
    T.Signal → T.Location → T.Location → T.Regime → Prop
  frequencyShiftRelativeToLocalClocks :
    T.Signal → T.Location → T.Location → T.Regime → Prop
  localClockRatesDiffer :
    T.Location → T.Location → T.Regime → Prop
  solarLightSignal :
    T.Signal → Prop
  spectralShiftPredicted :
    T.Phenomenon → T.Signal →
      T.Location → T.Location → T.Regime → Prop
  pressureAndTemperatureCanShiftSpectralLines :
    T.Phenomenon → Prop
  spectralTestConclusive :
    T.Phenomenon → T.Regime → Prop

  coordinateLightSpeedAt :
    T.Location → T.LightSpeed → T.Regime → Prop
  coordinateLightSpeedDependsOnPotential :
    T.Regime → Prop
  constantCoordinateLightSpeedGlobally :
    T.Regime → Prop

  transverseLightRayInField :
    T.LightRay → T.Regime → Prop
  huygensConstructionApplied :
    T.LightRay → T.Regime → Prop
  formulaLocalWavefrontValuesRepresentAt :
    Real → Real → Real → Real → T.LightRay → T.Regime → Prop
  formulaNormalDerivativeValuesRepresentAt :
    Real → Real → Real → T.LightRay → T.Regime → Prop
  formulaPotentialGradientPathIntegralValueRepresentsAt :
    Real → T.LightRay → T.Regime → Prop
  formulaDeflectionAngleValueRepresentsAt :
    Real → T.Phenomenon → T.LightRay → T.Regime → Prop
  formulaSolarMassImpactValuesRepresentAt :
    Real → Real → Real → T.Phenomenon → T.Regime → Prop
  formulaSolarRadialIntegralValueRepresentsAt :
    Real → T.LightRay → T.Regime → Prop
  formulaReportedSolarRadianValueRepresentsAt :
    Real → T.Phenomenon → T.Regime → Prop
  formulaReportedSolarHundredthsValueRepresentsAt :
    Nat → T.Phenomenon → ArcsecondHundredths → T.Regime → Prop
  rayCurvesTowardLowerPotential :
    T.LightRay → T.Regime → Prop
  deflectionPredictedAt :
    T.Phenomenon → T.LightRay →
      ArcsecondHundredths → T.Regime → Prop
  eclipseObservationCanTest :
    T.Phenomenon → T.Regime → Prop
  fullTheoryEstablished :
    T.Regime → Prop

namespace LightGravityFramework

variable {T : LightGravityTypes}

/--
All free bodies in the selected gravitational frame and regime have the same
free-fall result, and two distinct such bodies are available for comparison.
The witness conjunct prevents the universal conditional from being satisfied
substantively by an empty or singleton class.
-/
def universalFreeFallIn
    (framework : LightGravityFramework T)
    (gravitational : T.CoordinateSystem) (regime : T.Regime) : Prop :=
  (∃ first second,
      first ≠ second ∧
        framework.freeBodyAt first gravitational regime ∧
          framework.freeBodyAt second gravitational regime) ∧
    ∀ first second,
      framework.freeBodyAt first gravitational regime →
        framework.freeBodyAt second gravitational regime →
          framework.freeFallResult first gravitational regime =
            framework.freeFallResult second gravitational regime

/-- The 1911 homogeneous-field comparison as exact free-fall semantics. -/
def selectedWeakEquivalenceContext
    (framework : LightGravityFramework T) :
    EquivalencePrinciples.FreeFallContext
      T.Body Unit T.FreeFallResult Unit where
  testBody := fun body =>
    framework.freeBodyAt body framework.gravitationalFrame
      framework.firstOrderRegime
  trialAt := fun _ _ =>
    framework.homogeneousGravitationalField framework.gravitationalFrame
      framework.firstOrderRegime
  freeFallResult := fun body _ =>
    framework.freeFallResult body framework.gravitationalFrame
      framework.firstOrderRegime

def EquivalenceSetup
    (framework : LightGravityFramework T) : Prop :=
  framework.validity.validAt
      framework.firstOrderDescription framework.firstOrderRegime ∧
    framework.homogeneousGravitationalField
      framework.gravitationalFrame framework.firstOrderRegime ∧
    framework.gravityFreeFrame
      framework.acceleratedFrame framework.firstOrderRegime ∧
    framework.uniformlyAcceleratedFrame
      framework.acceleratedFrame framework.firstOrderRegime ∧
    framework.accelerationMatchesGravity
      framework.gravitationalFrame framework.acceleratedFrame
        framework.firstOrderRegime ∧
    framework.universalFreeFallIn
      framework.gravitationalFrame framework.firstOrderRegime

/--
Journal pp. 899-900: equal fall of free bodies in the selected homogeneous
field realizes an inhabited weak-equivalence claim. The separate extension
from mechanical equivalence to all physical processes is not used here.
-/
theorem equivalence_setup_realizes_nonvacuous_weak_equivalence
    (framework : LightGravityFramework T)
    (setup : framework.EquivalenceSetup) :
    framework.selectedWeakEquivalenceContext
      |>.NonvacuousWeakEquivalencePrinciple := by
  refine ⟨?_, ?_⟩
  · intro first second trial place firstFree secondFree trialAt
    exact setup.2.2.2.2.2.2 first second firstFree secondFree
  · obtain ⟨first, second, distinct, firstFree, secondFree⟩ :=
      setup.2.2.2.2.2.1
    exact
      ⟨first, second, (), (), distinct, firstFree, secondFree, setup.2.1⟩

def MechanicalEquivalenceCalculation
    (framework : LightGravityFramework T) : Prop :=
  framework.EquivalenceSetup →
    framework.sameFreeFallMotionIn
        framework.selectedBody framework.gravitationalFrame
          framework.acceleratedFrame framework.firstOrderRegime ∧
      framework.mechanicallyEquivalentFrames
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime

def FullProcessEquivalenceHypothesis
    (framework : LightGravityFramework T) : Prop :=
  framework.mechanicallyEquivalentFrames
      framework.gravitationalFrame framework.acceleratedFrame
        framework.firstOrderRegime →
    framework.physicallyEquivalentForAllProcesses
      framework.gravitationalFrame framework.acceleratedFrame
        framework.firstOrderRegime

theorem universal_free_fall_supports_the_scoped_equivalence_hypothesis
    (framework : LightGravityFramework T)
    (setup : framework.EquivalenceSetup)
    (mechanics : framework.MechanicalEquivalenceCalculation)
    (extension : framework.FullProcessEquivalenceHypothesis) :
    framework.mechanicallyEquivalentFrames
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime ∧
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime := by
  have mechanical := mechanics setup
  exact ⟨mechanical.2, extension mechanical.2⟩

/--
The paper explicitly excludes replacement of an arbitrary gravitational field
by one acceleration frame. It is retained as a separate scope premise instead
of being manufactured by the equivalence calculation.
-/
theorem scoped_equivalence_retains_nonuniform_field_limitation
    (framework : LightGravityFramework T)
    (setup : framework.EquivalenceSetup)
    (mechanics : framework.MechanicalEquivalenceCalculation)
    (extension : framework.FullProcessEquivalenceHypothesis)
    (limitation :
      ¬framework.arbitraryGravitationalFieldEliminableByOneFrame
        framework.firstOrderRegime) :
    framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime ∧
      ¬framework.arbitraryGravitationalFieldEliminableByOneFrame
        framework.firstOrderRegime := by
  have mechanical := mechanics setup
  exact ⟨extension mechanical.2, limitation⟩

/--
The 1911 comparison viewed through the shared accelerated-frame gravity
semantics. Matching the acceleration belongs to the comparison setup; the
calculated agreement of free-fall motion realizes the gravity-description
output.
-/
def toAcceleratedFrameGravityContext
    (framework : LightGravityFramework T) :
    AcceleratedFrameGravityContext
      T.CoordinateSystem T.Body T.Regime where
  selectedReferenceFrame := framework.gravitationalFrame
  selectedAcceleratedFrame := framework.acceleratedFrame
  selectedExperiment := framework.selectedBody
  selectedRegime := framework.firstOrderRegime
  acceleratedComparisonSetupAt := fun gravitational accelerated body regime =>
    body = framework.selectedBody ∧
      framework.validity.validAt framework.firstOrderDescription regime ∧
        framework.homogeneousGravitationalField gravitational regime ∧
          framework.gravityFreeFrame accelerated regime ∧
            framework.uniformlyAcceleratedFrame accelerated regime ∧
              framework.accelerationMatchesGravity
                gravitational accelerated regime
  universalFreeFallAt := fun gravitational _body regime =>
    framework.universalFreeFallIn gravitational regime
  acceleratedDescriptionReproducesGravitationalMotionAt :=
    fun gravitational accelerated body regime =>
      framework.sameFreeFallMotionIn
        body gravitational accelerated regime
  descriptionsEquivalentAt := fun gravitational accelerated _body regime =>
    framework.mechanicallyEquivalentFrames
      gravitational accelerated regime

def selectedAcceleratedFrameGravityModel
    (framework : LightGravityFramework T) :
    AcceleratedFrameGravityModel
      T.CoordinateSystem T.Body T.Regime :=
  framework.toAcceleratedFrameGravityContext
    |>.modelAt
      framework.gravitationalFrame framework.acceleratedFrame
        framework.selectedBody framework.firstOrderRegime

/--
The named Einstein 1911 model has exactly the paper-local accelerated-frame
relations selected above.
-/
theorem accelerated_frame_gravity_model_retains_paper_semantics
    (framework : LightGravityFramework T) :
    framework.toAcceleratedFrameGravityContext
      |>.SelectedAcceleratedFrameGravitySemanticsAt
        framework.selectedAcceleratedFrameGravityModel :=
  rfl

/--
Raw source relation for journal pp. 899-900. It retains the homogeneous-field
and uniformly accelerated-frame setup together with the mechanical
calculation, but contains no established shared endpoint.
-/
def einstein1911AcceleratedFrameDerivationObtains
    (framework : LightGravityFramework T) :
    Einstein1911AcceleratedFrameDerivation → Prop
  | .homogeneousFieldMatchedAccelerationMechanicalComparison =>
      framework.EquivalenceSetup ∧
        framework.MechanicalEquivalenceCalculation

def selectedAcceleratedFrameGravityWorld
    (framework : LightGravityFramework T) :
    Einstein1911AcceleratedFrameWorld T where
  gravitationalFrame := framework.gravitationalFrame
  acceleratedFrame := framework.acceleratedFrame
  body := framework.selectedBody
  regime := framework.firstOrderRegime

def toAcceleratedFrameGravityInterpretation
    (framework : LightGravityFramework T) :
    AcceleratedFrameGravityInterpretation
      Einstein1911AcceleratedFrameTheory
      (Einstein1911AcceleratedFrameWorld T)
      T.CoordinateSystem T.Body T.Regime where
  theoryUsesAcceleratedFrameModel := fun theory model =>
    theory = .equivalenceBasedFirstOrderGravity ∧
      model = framework.selectedAcceleratedFrameGravityModel
  acceleratedFrameModelRepresentsWorld := fun model world =>
    world = framework.selectedAcceleratedFrameGravityWorld ∧
      model = framework.selectedAcceleratedFrameGravityModel
  theoryClaim := fun theory model claim =>
    theory = .equivalenceBasedFirstOrderGravity ∧
      (framework.toAcceleratedFrameGravityContext
        |>.ClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = framework.selectedAcceleratedFrameGravityWorld ∧
      (framework.toAcceleratedFrameGravityContext
        |>.ClaimHoldsAt model claim)

theorem equivalence_setup_realizes_shared_accelerated_comparison_setup
    (framework : LightGravityFramework T)
    (setup : framework.EquivalenceSetup) :
    framework.selectedAcceleratedFrameGravityModel.ComparisonSetup :=
  ⟨rfl, setup.1, setup.2.1, setup.2.2.1,
    setup.2.2.2.1, setup.2.2.2.2.1⟩

/--
The shared model's selected setup and universal-free-fall premise realize the
paper's exact two-body weak-equivalence semantics. This is the explicit
foundation contract required by `AcceleratedFrameGravity`; the technical
framework does not infer it from the name of its premise.

Primary-source anchor: journal pp. 898-900, especially the homogeneous-field
comparison and equal fall of free bodies on p. 899.
-/
theorem accelerated_frame_universal_free_fall_realizes_weak_equivalence
    (framework : LightGravityFramework T) :
    framework.selectedAcceleratedFrameGravityModel
      |>.WeakEquivalenceRealization
        framework.selectedWeakEquivalenceContext := by
  intro sharedSetup universal
  apply framework.equivalence_setup_realizes_nonvacuous_weak_equivalence
  exact
    ⟨sharedSetup.2.1, sharedSetup.2.2.1,
      sharedSetup.2.2.2.1, sharedSetup.2.2.2.2.1,
      sharedSetup.2.2.2.2.2, universal⟩

/-- The mechanical calculation first reproduces the selected free-fall motion. -/
theorem mechanical_equivalence_realizes_shared_gravitational_motion_bridge
    (framework : LightGravityFramework T)
    (mechanics : framework.MechanicalEquivalenceCalculation) :
    framework.selectedAcceleratedFrameGravityModel
      |>.GravitationalMotionReproductionBridge := by
  intro sharedSetup universal
  have localSetup : framework.EquivalenceSetup :=
    ⟨sharedSetup.2.1, sharedSetup.2.2.1,
      sharedSetup.2.2.2.1, sharedSetup.2.2.2.2.1,
      sharedSetup.2.2.2.2.2, universal⟩
  exact (mechanics localSetup).1

/-- Mechanical equivalence is a second output, not the all-process hypothesis. -/
theorem mechanical_equivalence_realizes_shared_description_equivalence_bridge
    (framework : LightGravityFramework T)
    (mechanics : framework.MechanicalEquivalenceCalculation) :
    framework.selectedAcceleratedFrameGravityModel
      |>.DescriptionEquivalenceBridge := by
  intro sharedSetup universal _reproducedMotion
  have localSetup : framework.EquivalenceSetup :=
    ⟨sharedSetup.2.1, sharedSetup.2.2.1,
      sharedSetup.2.2.2.1, sharedSetup.2.2.2.2.1,
      sharedSetup.2.2.2.2.2, universal⟩
  exact (mechanics localSetup).2

theorem einstein_1911_inputs_make_shared_accelerated_frame_gravity_route_applicable
    (framework : LightGravityFramework T)
    (setup : framework.EquivalenceSetup)
    (mechanics : framework.MechanicalEquivalenceCalculation) :
    framework.toAcceleratedFrameGravityContext
      |>.AcceleratedFrameGravityRouteApplicableAt
        framework.selectedAcceleratedFrameGravityModel :=
  framework.toAcceleratedFrameGravityContext
    |>.setup_free_fall_and_bridges_make_route_applicable
      framework.accelerated_frame_gravity_model_retains_paper_semantics
      (framework
        |>.equivalence_setup_realizes_shared_accelerated_comparison_setup
          setup)
      setup.2.2.2.2.2
      (framework
        |>.mechanical_equivalence_realizes_shared_gravitational_motion_bridge
          mechanics)
      (framework
        |>.mechanical_equivalence_realizes_shared_description_equivalence_bridge
          mechanics)

theorem einstein_1911_source_inputs_make_shared_accelerated_frame_gravity_route_applicable
    (framework : LightGravityFramework T)
    (source : framework.einstein1911AcceleratedFrameDerivationObtains
      .homogeneousFieldMatchedAccelerationMechanicalComparison) :
    framework.toAcceleratedFrameGravityContext
      |>.AcceleratedFrameGravityRouteApplicableAt
        framework.selectedAcceleratedFrameGravityModel :=
  framework.einstein_1911_inputs_make_shared_accelerated_frame_gravity_route_applicable
    source.1 source.2

theorem einstein_1911_source_inputs_realize_structural_accelerated_frame_gravity_explanation
    (framework : LightGravityFramework T)
    (source : framework.einstein1911AcceleratedFrameDerivationObtains
      .homogeneousFieldMatchedAccelerationMechanicalComparison) :
    framework.toAcceleratedFrameGravityContext
      |>.DirectStructuralAcceleratedFrameGravityExplanationAt
        framework.selectedAcceleratedFrameGravityModel :=
  framework.toAcceleratedFrameGravityContext
    |>.applicable_route_realizes_structural_accelerated_frame_gravity_explanation
      (framework
        |>.einstein_1911_source_inputs_make_shared_accelerated_frame_gravity_route_applicable
          source)

theorem einstein_1911_source_inputs_realize_source_structural_accelerated_frame_gravity_explanation
    (framework : LightGravityFramework T)
    (source : framework.einstein1911AcceleratedFrameDerivationObtains
      .homogeneousFieldMatchedAccelerationMechanicalComparison) :
    framework.toAcceleratedFrameGravityContext
      |>.DirectSourceStructuralAcceleratedFrameGravityExplanationAt
        framework.selectedAcceleratedFrameGravityModel
          .homogeneousFieldMatchedAccelerationMechanicalComparison
            framework.einstein1911AcceleratedFrameDerivationObtains :=
  framework.toAcceleratedFrameGravityContext
    |>.source_derivation_and_applicable_route_realize_source_structural_accelerated_frame_gravity_explanation
      .homogeneousFieldMatchedAccelerationMechanicalComparison
      framework.einstein1911AcceleratedFrameDerivationObtains source
      (framework
        |>.einstein_1911_source_inputs_make_shared_accelerated_frame_gravity_route_applicable
          source)

theorem einstein_1911_route_realizes_shared_accelerated_frame_gravity
    (framework : LightGravityFramework T)
    (setup : framework.EquivalenceSetup)
    (mechanics : framework.MechanicalEquivalenceCalculation) :
    framework.toAcceleratedFrameGravityContext
      |>.EstablishedAcceleratedFrameGravityAt
        framework.selectedAcceleratedFrameGravityModel :=
  framework.toAcceleratedFrameGravityContext
    |>.applicable_route_establishes_accelerated_frame_gravity
      (framework
        |>.einstein_1911_inputs_make_shared_accelerated_frame_gravity_route_applicable
          setup mechanics)

/--
The journal pp. 898-900 route reaches the model-native stopping point:
the selected comparison and universal free fall are both present, and the
mechanical calculation supplies reproduced gravitational motion plus scoped
description equivalence.
-/
theorem einstein_1911_route_exhibits_nonvacuous_shared_accelerated_frame_gravity
    (framework : LightGravityFramework T)
    (setup : framework.EquivalenceSetup)
    (mechanics : framework.MechanicalEquivalenceCalculation) :
    framework.selectedAcceleratedFrameGravityModel
      |>.NonvacuousAcceleratedFrameGravityAt :=
  framework.toAcceleratedFrameGravityContext
    |>.established_accelerated_frame_gravity_exhibits_nonvacuous_accelerated_frame_gravity
      (framework
        |>.einstein_1911_route_realizes_shared_accelerated_frame_gravity
          setup mechanics)

/--
The completed accelerated-frame route exports the weak-equivalence result
through the explicit foundation realization above. It does not export the
paper's separate all-process equivalence hypothesis.
-/
theorem einstein_1911_accelerated_frame_route_exports_nonvacuous_weak_equivalence
    (framework : LightGravityFramework T)
    (setup : framework.EquivalenceSetup)
    (mechanics : framework.MechanicalEquivalenceCalculation) :
    framework.selectedWeakEquivalenceContext
      |>.NonvacuousWeakEquivalencePrinciple :=
  framework.toAcceleratedFrameGravityContext
    |>.established_accelerated_frame_gravity_and_weak_equivalence_realization_establish_nonvacuous_weak_equivalence
      framework.selectedWeakEquivalenceContext
      (framework.einstein_1911_route_realizes_shared_accelerated_frame_gravity
        setup mechanics)
      framework.accelerated_frame_universal_free_fall_realizes_weak_equivalence

/--
The exact selected two-frame/body/regime model identifies the theory role and
represented situation. Grounding also requires the source-declared comparison
setup and universal free fall, but imports neither mechanical bridge nor
either output.

Primary-source anchors: journal pp. 898-900, especially p. 899 for the
homogeneous-field and uniformly accelerated-frame comparison.
-/
theorem einstein_1911_model_inputs_establish_theory_model_grounding
    (framework : LightGravityFramework T)
    (setup : framework.EquivalenceSetup) :
    framework.toAcceleratedFrameGravityContext
      |>.TheoryModelGroundingAt
        framework.toAcceleratedFrameGravityInterpretation
          .equivalenceBasedFirstOrderGravity
            framework.selectedAcceleratedFrameGravityWorld
              framework.selectedAcceleratedFrameGravityModel := by
  let model := framework.selectedAcceleratedFrameGravityModel
  have selected :=
    framework.accelerated_frame_gravity_model_retains_paper_semantics
  have theoryUse :
      framework.toAcceleratedFrameGravityInterpretation
        |>.theoryUsesAcceleratedFrameModel
          .equivalenceBasedFirstOrderGravity model :=
    ⟨rfl, rfl⟩
  have representation :
      framework.toAcceleratedFrameGravityInterpretation
        |>.acceleratedFrameModelRepresentsWorld
      model framework.selectedAcceleratedFrameGravityWorld :=
    ⟨rfl, rfl⟩
  apply
    framework.toAcceleratedFrameGravityContext
      |>.theory_model_inputs_establish_grounding
        framework.toAcceleratedFrameGravityInterpretation
  · exact selected
  · exact
      framework.equivalence_setup_realizes_shared_accelerated_comparison_setup
        setup
  · exact setup.2.2.2.2.2
  · exact theoryUse
  · exact representation
  · intro _claim modelConclusion
    exact ⟨rfl, modelConclusion⟩
  · intro _claim modelConclusion
    exact ⟨rfl, modelConclusion⟩

theorem einstein_1911_route_establishes_theory_model_grounded_accelerated_frame_gravity
    (framework : LightGravityFramework T)
    (setup : framework.EquivalenceSetup)
    (mechanics : framework.MechanicalEquivalenceCalculation) :
    framework.toAcceleratedFrameGravityContext
      |>.TheoryModelGroundedAcceleratedFrameGravityAt
        framework.toAcceleratedFrameGravityInterpretation
          .equivalenceBasedFirstOrderGravity
            framework.selectedAcceleratedFrameGravityWorld
              framework.selectedAcceleratedFrameGravityModel := by
  have established :=
    framework.einstein_1911_route_realizes_shared_accelerated_frame_gravity
      setup mechanics
  exact
    framework.toAcceleratedFrameGravityContext
      |>.established_accelerated_frame_gravity_and_grounding_establish_grounded_result
        established
        (framework
          |>.einstein_1911_model_inputs_establish_theory_model_grounding setup)

theorem grounded_einstein_1911_accelerated_frame_gravity_transfers_every_shared_claim
    (framework : LightGravityFramework T)
    (grounded :
      framework.toAcceleratedFrameGravityContext
        |>.TheoryModelGroundedAcceleratedFrameGravityAt
          framework.toAcceleratedFrameGravityInterpretation
          .equivalenceBasedFirstOrderGravity
          framework.selectedAcceleratedFrameGravityWorld
          framework.selectedAcceleratedFrameGravityModel) :
    ∀ claim : AcceleratedFrameGravityClaim,
      (framework.toAcceleratedFrameGravityContext.toTheoryModelContext
        framework.toAcceleratedFrameGravityInterpretation
        |>.theoryEntails
          (AcceleratedFrameGravityContext.acceleratedFrameGravityTheoryAt
            Einstein1911AcceleratedFrameTheory.equivalenceBasedFirstOrderGravity
            framework.selectedAcceleratedFrameGravityModel)
          claim ()) ∧
        (framework.toAcceleratedFrameGravityContext.toTheoryModelContext
          framework.toAcceleratedFrameGravityInterpretation
          |>.trueIn
            (AcceleratedFrameGravityContext.acceleratedFrameGravityWorldAt
              framework.selectedAcceleratedFrameGravityWorld
              framework.selectedAcceleratedFrameGravityModel)
            claim ()) :=
  framework.toAcceleratedFrameGravityContext
    |>.grounded_accelerated_frame_gravity_transfers_all_claims grounded

def EnergyTransferSetup
    (framework : LightGravityFramework T)
    (mass : T.Mass) (potential : T.PotentialDifference) : Prop :=
  framework.energySentByRadiation
      framework.selectedEnergy framework.lowerLocation
        framework.upperLocation framework.firstOrderRegime ∧
    framework.gravitationalPotentialDifference
      framework.lowerLocation framework.upperLocation potential
        framework.firstOrderRegime ∧
    framework.inertialMassOfEnergy framework.selectedEnergy mass

def EnergyWeightCalculation
    (framework : LightGravityFramework T)
    (mass : T.Mass) (potential : T.PotentialDifference) : Prop :=
  framework.physicallyEquivalentForAllProcesses
      framework.gravitationalFrame framework.acceleratedFrame
        framework.firstOrderRegime →
    framework.EnergyTransferSetup mass potential →
      framework.radiationEnergyChangesAcrossPotential
          framework.selectedEnergy framework.lowerLocation
            framework.upperLocation framework.firstOrderRegime ∧
        framework.cyclicEnergyBalanceSatisfied
          framework.selectedEnergy framework.lowerLocation
            framework.upperLocation framework.firstOrderRegime ∧
        framework.gravitationalMassOfEnergy
          framework.selectedEnergy mass ∧
        framework.inertialAndGravitationalMassEqualForEnergy
          framework.selectedEnergy

theorem equivalence_and_energy_balance_give_energy_equal_gravitational_mass
    (framework : LightGravityFramework T)
    (mass : T.Mass) (potential : T.PotentialDifference)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (setup : framework.EnergyTransferSetup mass potential)
    (calculation : framework.EnergyWeightCalculation mass potential) :
    framework.radiationEnergyChangesAcrossPotential
        framework.selectedEnergy framework.lowerLocation
          framework.upperLocation framework.firstOrderRegime ∧
      framework.cyclicEnergyBalanceSatisfied
        framework.selectedEnergy framework.lowerLocation
          framework.upperLocation framework.firstOrderRegime ∧
      framework.gravitationalMassOfEnergy
        framework.selectedEnergy mass ∧
      framework.inertialAndGravitationalMassEqualForEnergy
        framework.selectedEnergy :=
  calculation equivalence setup

/--
The selected comparison uses two distinct locations. In section 3 Einstein
first sends radiation from `S₂` to `S₁`, then specializes the comparison to
the solar surface and Earth (journal pp. 903-904).
-/
def FrequencyComparisonSetup
    (framework : LightGravityFramework T) : Prop :=
  framework.validity.validAt
      framework.firstOrderDescription framework.firstOrderRegime ∧
    framework.lowerLocation ≠ framework.upperLocation ∧
      framework.staticGravitationalComparison
        framework.lowerLocation framework.upperLocation
          framework.firstOrderRegime ∧
      framework.clockAt
        framework.lowerClock framework.lowerLocation
          framework.firstOrderRegime ∧
      framework.clockAt
        framework.upperClock framework.upperLocation
          framework.firstOrderRegime ∧
      framework.sameKindWhenCoLocated
        framework.lowerClock framework.upperClock ∧
      framework.signalTransferred
        framework.selectedSignal framework.lowerLocation
          framework.upperLocation framework.firstOrderRegime

theorem frequency_comparison_setup_uses_distinct_locations
    (framework : LightGravityFramework T)
    (setup : framework.FrequencyComparisonSetup) :
    framework.lowerLocation ≠ framework.upperLocation :=
  setup.2.1

/--
Equations (2)-(2a) and the solar relative-redshift number are tied to the
selected signal, distinct source/receiver locations, accelerated-frame
comparison, potential difference, first-order description, and phenomenon.
-/
def FrequencyFormulaPackageAt
    (framework : LightGravityFramework T) : Prop :=
  let readout := framework.firstOrderOpticalFormulaReadout
  framework.formulaEmittedFrequencyValueRepresentsAt
      readout.emittedFrequencyValue framework.selectedSignal
        framework.upperLocation framework.firstOrderRegime /\
    framework.formulaReceivedFrequencyValueRepresentsAt
        readout.receivedFrequencyValue framework.selectedSignal
          framework.lowerLocation framework.firstOrderRegime /\
      framework.formulaAccelerationHeightValuesRepresentComparisonAt
          readout.accelerationValue readout.heightDifferenceValue
            framework.gravitationalFrame framework.acceleratedFrame
              framework.lowerLocation framework.upperLocation
                framework.firstOrderRegime /\
        framework.formulaPotentialDifferenceValueRepresentsAt
            readout.potentialDifferenceValue framework.lowerLocation
              framework.upperLocation framework.firstOrderRegime /\
          framework.formulaReferenceLightSpeedValueRepresentsAt
              readout.referenceLightSpeedValue framework.firstOrderDescription
                framework.firstOrderRegime /\
            framework.formulaSolarRelativeRedshiftValueRepresentsAt
                readout.solarRelativeRedshiftValue framework.solarRedshift
                  framework.selectedSignal framework.firstOrderRegime /\
              readout.FrequencySourceFormulaAt

def FrequencyFormulaInputPackageAt
    (framework : LightGravityFramework T) : Prop :=
  let readout := framework.firstOrderOpticalFormulaReadout
  framework.formulaEmittedFrequencyValueRepresentsAt
      readout.emittedFrequencyValue framework.selectedSignal
        framework.upperLocation framework.firstOrderRegime /\
    framework.formulaReceivedFrequencyValueRepresentsAt
        readout.receivedFrequencyValue framework.selectedSignal
          framework.lowerLocation framework.firstOrderRegime /\
      framework.formulaAccelerationHeightValuesRepresentComparisonAt
          readout.accelerationValue readout.heightDifferenceValue
            framework.gravitationalFrame framework.acceleratedFrame
              framework.lowerLocation framework.upperLocation
                framework.firstOrderRegime /\
        framework.formulaPotentialDifferenceValueRepresentsAt
            readout.potentialDifferenceValue framework.lowerLocation
              framework.upperLocation framework.firstOrderRegime /\
          framework.formulaReferenceLightSpeedValueRepresentsAt
              readout.referenceLightSpeedValue framework.firstOrderDescription
                framework.firstOrderRegime /\
            framework.formulaSolarRelativeRedshiftValueRepresentsAt
                readout.solarRelativeRedshiftValue framework.solarRedshift
                  framework.selectedSignal framework.firstOrderRegime /\
              readout.FrequencySourceInputsAt

/--
Equation (3) is retained separately from the frequency route: it reuses the
same source potential and reference speed but represents the selected
coordinate light speed at the upper comparison location.
-/
def CoordinateLightSpeedFormulaPackageAt
    (framework : LightGravityFramework T) : Prop :=
  let readout := framework.firstOrderOpticalFormulaReadout
  framework.formulaPotentialDifferenceValueRepresentsAt
      readout.potentialDifferenceValue framework.lowerLocation
        framework.upperLocation framework.firstOrderRegime /\
    framework.formulaReferenceLightSpeedValueRepresentsAt
        readout.referenceLightSpeedValue framework.firstOrderDescription
          framework.firstOrderRegime /\
      framework.formulaCoordinateLightSpeedValueRepresentsAt
          readout.coordinateLightSpeedValue framework.upperLocation
            framework.firstOrderRegime /\
        readout.CoordinateLightSpeedSourceFormulaAt

def FrequencyShiftCalculation
    (framework : LightGravityFramework T) : Prop :=
  framework.physicallyEquivalentForAllProcesses
      framework.gravitationalFrame framework.acceleratedFrame
        framework.firstOrderRegime →
    framework.FrequencyComparisonSetup →
      framework.acceleratedFrameDopplerRelation
          framework.selectedSignal framework.lowerLocation
            framework.upperLocation framework.firstOrderRegime ∧
        framework.frequencyShiftRelativeToLocalClocks
          framework.selectedSignal framework.lowerLocation
            framework.upperLocation framework.firstOrderRegime ∧
        framework.localClockRatesDiffer
          framework.lowerLocation framework.upperLocation
            framework.firstOrderRegime ∧
        framework.spectralShiftPredicted
          framework.solarRedshift framework.selectedSignal
            framework.lowerLocation framework.upperLocation
              framework.firstOrderRegime ∧
          framework.FrequencyFormulaInputPackageAt

/-- Journal p. 905: an independent empirical assessment, not a Doppler-calculation output. -/
def SolarSpectralEvidenceStatus
    (framework : LightGravityFramework T) : Prop :=
  framework.pressureAndTemperatureCanShiftSpectralLines framework.solarRedshift ∧
    ¬framework.spectralTestConclusive framework.solarRedshift framework.firstOrderRegime

/-- Change only the empirical assessment relation, retaining every optical datum. -/
def withSolarSpectralAssessment
    (framework : LightGravityFramework T)
    (assessment : T.Phenomenon -> T.Regime -> Prop) : LightGravityFramework T :=
  { framework with spectralTestConclusive := assessment }

theorem optical_inputs_do_not_depend_on_the_solar_test_assessment
    (framework : LightGravityFramework T)
    (assessment : T.Phenomenon -> T.Regime -> Prop) :
    (framework.withSolarSpectralAssessment assessment).FrequencyComparisonSetup =
        framework.FrequencyComparisonSetup ∧
      (framework.withSolarSpectralAssessment assessment).FrequencyShiftCalculation =
        framework.FrequencyShiftCalculation := by
  exact ⟨rfl, rfl⟩

theorem accelerated_frame_frequency_comparison_yields_redshift_and_clock_rate
    (framework : LightGravityFramework T)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (setup : framework.FrequencyComparisonSetup)
    (calculation : framework.FrequencyShiftCalculation) :
    framework.frequencyShiftRelativeToLocalClocks
        framework.selectedSignal framework.lowerLocation
          framework.upperLocation framework.firstOrderRegime ∧
      framework.localClockRatesDiffer
        framework.lowerLocation framework.upperLocation
          framework.firstOrderRegime ∧
      framework.spectralShiftPredicted
        framework.solarRedshift framework.selectedSignal
          framework.lowerLocation framework.upperLocation
            framework.firstOrderRegime := by
  have result := calculation equivalence setup
  exact
    ⟨result.2.1, result.2.2.1, result.2.2.2.1⟩

/--
The checked frequency calculation retains the literal equations (2)-(2a)
and solar redshift package rather than only a named shift relation.
-/
theorem frequency_shift_calculation_retains_printed_formula_package
    (framework : LightGravityFramework T)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (setup : framework.FrequencyComparisonSetup)
    (calculation : framework.FrequencyShiftCalculation) :
    framework.FrequencyFormulaPackageAt := by
  obtain ⟨emitted, received, acceleration, potential, lightSpeed,
    solar, inputs⟩ :=
      (calculation equivalence setup).2.2.2.2
  exact
    ⟨emitted, received, acceleration, potential, lightSpeed, solar,
      framework.firstOrderOpticalFormulaReadout
        |>.frequency_source_inputs_derive_full_reported_redshift_formula
          inputs⟩

theorem frequency_shift_calculation_derives_fractional_redshift_identity
    (framework : LightGravityFramework T)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (setup : framework.FrequencyComparisonSetup)
    (calculation : framework.FrequencyShiftCalculation) :
    (framework.firstOrderOpticalFormulaReadout.emittedFrequencyValue -
        framework.firstOrderOpticalFormulaReadout.receivedFrequencyValue) /
        framework.firstOrderOpticalFormulaReadout.emittedFrequencyValue =
      -(framework.firstOrderOpticalFormulaReadout.potentialDifferenceValue /
        framework.firstOrderOpticalFormulaReadout.referenceLightSpeedValue ^ 2) := by
  have package :=
    framework.frequency_shift_calculation_retains_printed_formula_package
      equivalence setup calculation
  obtain ⟨_emitted, _received, _acceleration, _potential,
    _lightSpeed, _solar, domain, _equationTwo, equationTwoA,
    _reportedSolar⟩ := package
  exact
    framework.firstOrderOpticalFormulaReadout
      |>.equation_two_a_derives_fractional_gravitational_redshift
        domain equationTwoA

def toGravitationalFrequencyShiftContext
    (framework : LightGravityFramework T) :
    GravitationalFrequencyShiftContext
      T.Description T.Regime T.Location T.Signal T.Phenomenon where
  selectedDescription := framework.firstOrderDescription
  selectedRegime := framework.firstOrderRegime
  selectedEmitter := framework.lowerLocation
  selectedReceiver := framework.upperLocation
  selectedSignal := framework.selectedSignal
  selectedPhenomenon := framework.solarRedshift
  validity := framework.validity
  staticGravitationalComparison :=
    framework.staticGravitationalComparison
  sameKindLocalClocks := fun emitter receiver regime =>
    framework.clockAt framework.lowerClock emitter regime ∧
      framework.clockAt framework.upperClock receiver regime ∧
      framework.sameKindWhenCoLocated
        framework.lowerClock framework.upperClock
  signalTransferred := framework.signalTransferred
  frequencyShiftRelativeToLocalClocks :=
    framework.frequencyShiftRelativeToLocalClocks
  localClockRatesDiffer := framework.localClockRatesDiffer
  spectralShiftPredicted := framework.spectralShiftPredicted

def firstOrderFrequencyShiftModel
    (framework : LightGravityFramework T) :
    GravitationalFrequencyShiftModel
      T.Description T.Regime T.Location T.Signal T.Phenomenon :=
  framework.toGravitationalFrequencyShiftContext.selectedModel

theorem first_order_frequency_shift_model_retains_paper_semantics
    (framework : LightGravityFramework T) :
    framework.toGravitationalFrequencyShiftContext
      |>.SelectedGravitationalFrequencyShiftSemanticsAt
        framework.firstOrderFrequencyShiftModel :=
  rfl

/--
Einstein's stationary two-location clock comparison supplies exactly the
shared pre-output setup; no Doppler, clock-rate, or spectral conclusion is
used.
-/
theorem frequency_comparison_setup_realizes_shared_selected_setup
    (framework : LightGravityFramework T)
    (setup : framework.FrequencyComparisonSetup) :
    framework.toGravitationalFrequencyShiftContext
      |>.SelectedFrequencyComparisonSetupAt
        framework.firstOrderFrequencyShiftModel :=
  ⟨framework.first_order_frequency_shift_model_retains_paper_semantics,
    ⟨setup.1, setup.2.1, setup.2.2.1,
      ⟨setup.2.2.2.1, setup.2.2.2.2.1, setup.2.2.2.2.2.1⟩,
      setup.2.2.2.2.2.2⟩⟩

/--
The shared frequency-shift model retains Einstein's first-order description,
regime, lower and upper locations, transferred signal, and solar-redshift
phenomenon as six distinct physical indices.

Primary-source anchors: journal pp. 903-905, section 3, especially equations
(2)-(2a) and their clock and spectrum interpretation.
-/
theorem first_order_frequency_shift_model_retains_all_physical_indices
    (framework : LightGravityFramework T) :
    framework.firstOrderFrequencyShiftModel.description =
        framework.firstOrderDescription ∧
      framework.firstOrderFrequencyShiftModel.regime =
          framework.firstOrderRegime ∧
        framework.firstOrderFrequencyShiftModel.emitter =
            framework.lowerLocation ∧
          framework.firstOrderFrequencyShiftModel.receiver =
              framework.upperLocation ∧
            framework.firstOrderFrequencyShiftModel.signal =
                framework.selectedSignal ∧
              framework.firstOrderFrequencyShiftModel.phenomenon =
                  framework.solarRedshift := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def toGravitationalFrequencyShiftInterpretation
    (framework : LightGravityFramework T) :
    GravitationalFrequencyShiftInterpretation
      Einstein1911FrequencyTheory Einstein1911FrequencyWorld
        T.Description T.Regime T.Location T.Signal T.Phenomenon where
  theoryUsesFrequencyShiftModel := fun theory model =>
    theory = .equivalenceBasedFirstOrderGravity ∧
      model = framework.firstOrderFrequencyShiftModel ∧
        framework.physicallyEquivalentForAllProcesses
          framework.gravitationalFrame framework.acceleratedFrame
            framework.firstOrderRegime
  frequencyShiftModelRepresentsWorld := fun model world =>
    model = framework.firstOrderFrequencyShiftModel ∧
      world = .selectedStationaryClockComparison ∧
        framework.validity.validAt
          framework.firstOrderDescription framework.firstOrderRegime ∧
        framework.lowerLocation ≠ framework.upperLocation ∧
        framework.staticGravitationalComparison
          framework.lowerLocation framework.upperLocation
            framework.firstOrderRegime ∧
        framework.clockAt
          framework.lowerClock framework.lowerLocation
            framework.firstOrderRegime ∧
        framework.clockAt
          framework.upperClock framework.upperLocation
            framework.firstOrderRegime ∧
        framework.sameKindWhenCoLocated
          framework.lowerClock framework.upperClock ∧
        framework.signalTransferred
          framework.selectedSignal framework.lowerLocation
            framework.upperLocation framework.firstOrderRegime
  theoryClaim := fun _ model claim =>
    framework.toGravitationalFrequencyShiftContext
      |>.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toGravitationalFrequencyShiftContext
      |>.ClaimHoldsAt model claim

theorem doppler_and_equivalence_realize_shared_frequency_calculation
    (framework : LightGravityFramework T)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (calculation : framework.FrequencyShiftCalculation) :
    framework.toGravitationalFrequencyShiftContext
      |>.FrequencyShiftCalculationBridgeAt
        framework.firstOrderDescription framework.lowerLocation
          framework.upperLocation framework.selectedSignal
            framework.firstOrderRegime := by
  intro setup
  have localSetup : framework.FrequencyComparisonSetup :=
    ⟨setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1.1,
      setup.2.2.2.1.2.1, setup.2.2.2.1.2.2, setup.2.2.2.2⟩
  exact (calculation equivalence localSetup).2.1

theorem clock_interpretation_realizes_shared_clock_bridge
    (framework : LightGravityFramework T)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (calculation : framework.FrequencyShiftCalculation) :
    framework.toGravitationalFrequencyShiftContext
      |>.ClockRateInterpretationBridgeAt
        framework.firstOrderDescription framework.lowerLocation
          framework.upperLocation framework.selectedSignal
            framework.firstOrderRegime := by
  intro setup _
  have localSetup : framework.FrequencyComparisonSetup :=
    ⟨setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1.1,
      setup.2.2.2.1.2.1, setup.2.2.2.1.2.2, setup.2.2.2.2⟩
  exact (calculation equivalence localSetup).2.2.1

theorem solar_spectrum_realizes_shared_spectral_bridge
    (framework : LightGravityFramework T)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (calculation : framework.FrequencyShiftCalculation) :
    framework.toGravitationalFrequencyShiftContext
      |>.SpectralShiftInterpretationBridgeAt
        framework.firstOrderDescription framework.lowerLocation
          framework.upperLocation framework.selectedSignal
            framework.solarRedshift framework.firstOrderRegime := by
  intro setup _
  have localSetup : framework.FrequencyComparisonSetup :=
    ⟨setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1.1,
      setup.2.2.2.1.2.1, setup.2.2.2.1.2.2, setup.2.2.2.2⟩
  exact (calculation equivalence localSetup).2.2.2.1

theorem first_order_inputs_make_shared_frequency_route_applicable
    (framework : LightGravityFramework T)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (setup : framework.FrequencyComparisonSetup)
    (calculation : framework.FrequencyShiftCalculation) :
    framework.toGravitationalFrequencyShiftContext
      |>.FrequencyShiftRouteApplicableAt
        framework.firstOrderDescription framework.lowerLocation
          framework.upperLocation framework.selectedSignal
            framework.solarRedshift framework.firstOrderRegime :=
  let selectedSetup :=
    framework.frequency_comparison_setup_realizes_shared_selected_setup setup
  framework.toGravitationalFrequencyShiftContext
    |>.setup_and_bridges_make_frequency_shift_route_applicable
      selectedSetup.1 selectedSetup.2
      (framework.doppler_and_equivalence_realize_shared_frequency_calculation
        equivalence calculation)
      (framework.clock_interpretation_realizes_shared_clock_bridge
        equivalence calculation)
      (framework.solar_spectrum_realizes_shared_spectral_bridge
        equivalence calculation)

/--
The 1911 source derivation requires the equivalence transfer, the inhabited
two-location comparison, and the accelerated-frame Doppler calculation. It is
not identified with the later static-metric calculation.
-/
def einstein1911FrequencyShiftDerivationObtains
    (framework : LightGravityFramework T) :
    Einstein1911FrequencyShiftDerivation → Prop
  | .acceleratedFrameDopplerClockComparison =>
      framework.physicallyEquivalentForAllProcesses
          framework.gravitationalFrame framework.acceleratedFrame
            framework.firstOrderRegime ∧
        framework.FrequencyComparisonSetup ∧
          framework.FrequencyShiftCalculation

/--
Journal pp. 903-905, equations (2)-(2a): the accelerated-frame Doppler
calculation is transferred by equivalence to the stationary gravitational
comparison and then interpreted through equal local clocks and the solar
spectrum. These source inputs ordinarily realize the shared structural
explanation without accepting the established shift as a premise.
-/
theorem first_order_source_inputs_realize_structural_gravitational_frequency_shift
    (framework : LightGravityFramework T)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (setup : framework.FrequencyComparisonSetup)
    (calculation : framework.FrequencyShiftCalculation) :
    framework.toGravitationalFrequencyShiftContext
      |>.DirectStructuralGravitationalFrequencyShiftExplanationAt
        framework.firstOrderFrequencyShiftModel := by
  exact
    GravitationalFrequencyShiftContext.applicable_route_realizes_structural_explanation
        framework.toGravitationalFrequencyShiftContext
          framework.firstOrderFrequencyShiftModel
            framework.first_order_frequency_shift_model_retains_paper_semantics
              (framework.first_order_inputs_make_shared_frequency_route_applicable
                equivalence setup calculation)

/--
Journal pp. 903-905: the typed accelerated-frame Doppler derivation retains
its equivalence, stationary comparison, and calculation premises while
source-sensitively explaining the same selected phenomenon.
-/
theorem first_order_source_inputs_realize_source_structural_gravitational_frequency_shift
    (framework : LightGravityFramework T)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (setup : framework.FrequencyComparisonSetup)
    (calculation : framework.FrequencyShiftCalculation) :
    framework.toGravitationalFrequencyShiftContext
      |>.DirectSourceStructuralGravitationalFrequencyShiftExplanationAt
        framework.firstOrderFrequencyShiftModel
          .acceleratedFrameDopplerClockComparison
            framework.einstein1911FrequencyShiftDerivationObtains := by
  exact
    GravitationalFrequencyShiftContext.source_derivation_and_applicable_route_realize_source_structural_explanation
        framework.toGravitationalFrequencyShiftContext
          framework.firstOrderFrequencyShiftModel
            Einstein1911FrequencyShiftDerivation.acceleratedFrameDopplerClockComparison
              framework.einstein1911FrequencyShiftDerivationObtains
                framework.first_order_frequency_shift_model_retains_paper_semantics
                  ⟨equivalence, setup, calculation⟩
                    (framework.first_order_inputs_make_shared_frequency_route_applicable
                      equivalence setup calculation)

theorem first_order_frequency_route_realizes_shared_gravitational_shift
    (framework : LightGravityFramework T)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (setup : framework.FrequencyComparisonSetup)
    (calculation : framework.FrequencyShiftCalculation) :
    framework.toGravitationalFrequencyShiftContext
      |>.EstablishedGravitationalFrequencyShiftAt
        framework.firstOrderDescription framework.lowerLocation
          framework.upperLocation framework.selectedSignal
            framework.solarRedshift framework.firstOrderRegime := by
  exact
    framework.toGravitationalFrequencyShiftContext
      |>.applicable_route_establishes_gravitational_frequency_shift
        (framework.first_order_inputs_make_shared_frequency_route_applicable
          equivalence setup calculation)

/--
Einstein's section 3 route really supplies one selected local-clock
comparison, rather than merely three implications with a false setup.

Primary-source anchors: journal pp. 903-905, equations (2)-(2a), the
same-kind local-clock comparison, unequal clock-rate interpretation, and
solar spectral displacement.
-/
theorem first_order_frequency_route_exhibits_nonvacuous_shared_gravitational_shift
    (framework : LightGravityFramework T)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (setup : framework.FrequencyComparisonSetup)
    (calculation : framework.FrequencyShiftCalculation) :
    framework.firstOrderFrequencyShiftModel
      |>.NonvacuousGravitationalFrequencyShiftAt := by
  exact
    framework.toGravitationalFrequencyShiftContext
      |>.established_shift_exhibits_nonvacuous_gravitational_frequency_shift
        (framework.first_order_frequency_route_realizes_shared_gravitational_shift
          equivalence setup calculation)

theorem first_order_frequency_shift_model_inputs_establish_theory_model_grounding
    (framework : LightGravityFramework T)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (setup : framework.FrequencyComparisonSetup) :
    framework.toGravitationalFrequencyShiftContext
      |>.TheoryModelGroundingAt
        framework.toGravitationalFrequencyShiftInterpretation
          .equivalenceBasedFirstOrderGravity
            .selectedStationaryClockComparison
              framework.firstOrderFrequencyShiftModel := by
  apply
    framework.toGravitationalFrequencyShiftContext
      |>.theory_model_inputs_establish_grounding
        framework.toGravitationalFrequencyShiftInterpretation
  · exact
      framework.frequency_comparison_setup_realizes_shared_selected_setup
        setup
  · exact ⟨rfl, rfl, equivalence⟩
  · exact
      ⟨rfl, rfl, setup.1, setup.2.1, setup.2.2.1,
        setup.2.2.2.1, setup.2.2.2.2.1,
        setup.2.2.2.2.2.1, setup.2.2.2.2.2.2⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem first_order_frequency_route_establishes_theory_model_grounded_shift
    (framework : LightGravityFramework T)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (setup : framework.FrequencyComparisonSetup)
    (calculation : framework.FrequencyShiftCalculation) :
    framework.toGravitationalFrequencyShiftContext
      |>.TheoryModelGroundedGravitationalFrequencyShiftAt
        framework.toGravitationalFrequencyShiftInterpretation
          .equivalenceBasedFirstOrderGravity
            .selectedStationaryClockComparison
              framework.firstOrderFrequencyShiftModel := by
  let shared := framework.toGravitationalFrequencyShiftContext
  have established :=
    framework.first_order_frequency_route_realizes_shared_gravitational_shift
      equivalence setup calculation
  exact
    shared
      |>.established_shift_and_grounding_establish_theory_model_grounded_frequency_shift
        framework.toGravitationalFrequencyShiftInterpretation
        established
        (framework
          |>.first_order_frequency_shift_model_inputs_establish_theory_model_grounding
            equivalence setup)

theorem grounded_first_order_frequency_shift_transfers_every_shared_claim
    (framework : LightGravityFramework T)
    (grounded :
      framework.toGravitationalFrequencyShiftContext
        |>.TheoryModelGroundedGravitationalFrequencyShiftAt
          framework.toGravitationalFrequencyShiftInterpretation
          .equivalenceBasedFirstOrderGravity
          .selectedStationaryClockComparison
          framework.firstOrderFrequencyShiftModel) :
    ∀ claim,
      (framework.toGravitationalFrequencyShiftContext
        |>.toTheoryModelContext
          framework.toGravitationalFrequencyShiftInterpretation
        |>.theoryEntails
          (gravitationalFrequencyShiftTheoryAt
            Einstein1911FrequencyTheory.equivalenceBasedFirstOrderGravity
            framework.firstOrderFrequencyShiftModel)
          claim ()) ∧
        (framework.toGravitationalFrequencyShiftContext
          |>.toTheoryModelContext
            framework.toGravitationalFrequencyShiftInterpretation
          |>.trueIn
            (gravitationalFrequencyShiftWorldAt
              Einstein1911FrequencyWorld.selectedStationaryClockComparison
              framework.firstOrderFrequencyShiftModel)
            claim ()) :=
  framework.toGravitationalFrequencyShiftContext
    |>.grounded_shift_transfers_all_selected_claims_to_theory_and_world
      grounded

def CoordinateLightSpeedCalculation
    (framework : LightGravityFramework T) : Prop :=
  framework.localClockRatesDiffer
      framework.lowerLocation framework.upperLocation
        framework.firstOrderRegime →
    framework.coordinateLightSpeedDependsOnPotential
        framework.firstOrderRegime ∧
      ¬framework.constantCoordinateLightSpeedGlobally
        framework.firstOrderRegime ∧
        framework.CoordinateLightSpeedFormulaPackageAt

theorem unequal_local_clock_rates_make_coordinate_light_speed_position_dependent
    (framework : LightGravityFramework T)
    (clockRates :
      framework.localClockRatesDiffer
        framework.lowerLocation framework.upperLocation
          framework.firstOrderRegime)
    (calculation : framework.CoordinateLightSpeedCalculation) :
    framework.coordinateLightSpeedDependsOnPotential
        framework.firstOrderRegime ∧
      ¬framework.constantCoordinateLightSpeedGlobally
        framework.firstOrderRegime :=
  let result := calculation clockRates
  ⟨result.1, result.2.1⟩

/--
The coordinate-speed route retains printed equation (3), not merely the
claim that coordinate light speed depends on potential.
-/
theorem coordinate_light_speed_calculation_retains_printed_equation_three
    (framework : LightGravityFramework T)
    (clockRates :
      framework.localClockRatesDiffer
        framework.lowerLocation framework.upperLocation
          framework.firstOrderRegime)
    (calculation : framework.CoordinateLightSpeedCalculation) :
    framework.CoordinateLightSpeedFormulaPackageAt :=
  (calculation clockRates).2.2

/--
The pp. 907-908 Huygens and solar readouts are tied to the selected ray,
first-order regime, solar-deflection phenomenon, and the same reference-light
speed used by the earlier optical formulas before their source equations are
used.
-/
def DeflectionFormulaPackageAt
    (framework : LightGravityFramework T) : Prop :=
  let readout := framework.firstOrderDeflectionFormulaReadout
  readout.referenceLightSpeedValue =
      framework.firstOrderOpticalFormulaReadout.referenceLightSpeedValue /\
    framework.formulaReferenceLightSpeedValueRepresentsAt
        readout.referenceLightSpeedValue framework.firstOrderDescription
          framework.firstOrderRegime /\
      framework.formulaLocalWavefrontValuesRepresentAt
          readout.lowerPointLightSpeedValue readout.upperPointLightSpeedValue
            readout.phasePointSeparationValue readout.timeIncrementValue
              framework.selectedRay framework.firstOrderRegime /\
        framework.formulaNormalDerivativeValuesRepresentAt
            readout.normalCoordinateSpeedDerivativeValue
              readout.normalPotentialDerivativeValue
                readout.curvaturePerPathLengthValue framework.selectedRay
                  framework.firstOrderRegime /\
          framework.formulaPotentialGradientPathIntegralValueRepresentsAt
              readout.potentialGradientPathIntegralValue framework.selectedRay
                framework.firstOrderRegime /\
            framework.formulaDeflectionAngleValueRepresentsAt
                readout.deflectionAngleValue framework.solarDeflection
                  framework.selectedRay framework.firstOrderRegime /\
              framework.formulaSolarMassImpactValuesRepresentAt
                  readout.gravitationalConstantValue readout.sourceMassValue
                    readout.impactParameterValue framework.solarDeflection
                      framework.firstOrderRegime /\
                framework.formulaSolarRadialIntegralValueRepresentsAt
                    readout.solarRadialIntegralValue framework.selectedRay
                      framework.firstOrderRegime /\
                  framework.formulaReportedSolarRadianValueRepresentsAt
                      readout.reportedSolarDeflectionRadianValue
                        framework.solarDeflection framework.firstOrderRegime /\
                    framework.formulaReportedSolarHundredthsValueRepresentsAt
                        readout.reportedSolarDeflectionHundredthsValue
                          framework.solarDeflection solarDeflection1911
                            framework.firstOrderRegime /\
                      readout.SourceFormulaAt

def LightDeflectionCalculation
    (framework : LightGravityFramework T) : Prop :=
  framework.validity.validAt
      framework.firstOrderDescription framework.firstOrderRegime →
    framework.coordinateLightSpeedDependsOnPotential
        framework.firstOrderRegime →
    framework.transverseLightRayInField
        framework.selectedRay framework.firstOrderRegime →
    framework.huygensConstructionApplied
        framework.selectedRay framework.firstOrderRegime →
      framework.rayCurvesTowardLowerPotential
          framework.selectedRay framework.firstOrderRegime ∧
        framework.deflectionPredictedAt
          framework.solarDeflection framework.selectedRay
            solarDeflection1911 framework.firstOrderRegime ∧
        framework.eclipseObservationCanTest
          framework.solarDeflection framework.firstOrderRegime ∧
        ¬framework.fullTheoryEstablished framework.firstOrderRegime ∧
        framework.DeflectionFormulaPackageAt

theorem variable_coordinate_light_speed_and_huygens_yield_first_order_deflection
    (framework : LightGravityFramework T)
    (valid :
      framework.validity.validAt
        framework.firstOrderDescription framework.firstOrderRegime)
    (variableSpeed :
      framework.coordinateLightSpeedDependsOnPotential
        framework.firstOrderRegime)
    (transverse :
      framework.transverseLightRayInField
        framework.selectedRay framework.firstOrderRegime)
    (huygens :
      framework.huygensConstructionApplied
        framework.selectedRay framework.firstOrderRegime)
    (calculation : framework.LightDeflectionCalculation) :
    framework.rayCurvesTowardLowerPotential
        framework.selectedRay framework.firstOrderRegime ∧
      framework.deflectionPredictedAt
        framework.solarDeflection framework.selectedRay
          solarDeflection1911 framework.firstOrderRegime ∧
      framework.eclipseObservationCanTest
        framework.solarDeflection framework.firstOrderRegime ∧
      ¬framework.fullTheoryEstablished framework.firstOrderRegime :=
  let result := calculation valid variableSpeed transverse huygens
  ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1⟩

/--
The checked Huygens calculation retains the literal local-curvature,
equation-(4), point-mass, and reported solar formula package.
-/
theorem light_deflection_calculation_retains_printed_formula_package
    (framework : LightGravityFramework T)
    (valid :
      framework.validity.validAt
        framework.firstOrderDescription framework.firstOrderRegime)
    (variableSpeed :
      framework.coordinateLightSpeedDependsOnPotential
        framework.firstOrderRegime)
    (transverse :
      framework.transverseLightRayInField
        framework.selectedRay framework.firstOrderRegime)
    (huygens :
      framework.huygensConstructionApplied
        framework.selectedRay framework.firstOrderRegime)
    (calculation : framework.LightDeflectionCalculation) :
    framework.DeflectionFormulaPackageAt :=
  (calculation valid variableSpeed transverse huygens).2.2.2.2

def toGravitationalRayDeflectionContext
    (framework : LightGravityFramework T) :
    GravitationalRayDeflectionContext
      T.Description T.Regime T.LightRay ArcsecondHundredths where
  selectedDescription := framework.firstOrderDescription
  selectedRegime := framework.firstOrderRegime
  selectedPropagationSetup := framework.selectedRay
  selectedDeflection := solarDeflection1911
  validity := framework.validity
  gravitationalLightPropagationAt := fun ray regime =>
    framework.coordinateLightSpeedDependsOnPotential regime ∧
      framework.transverseLightRayInField ray regime
  deflectionCalculatedAt := fun description ray value regime =>
    description = framework.firstOrderDescription ∧
      framework.deflectionPredictedAt
        framework.solarDeflection ray value regime
  deflectionMagnitudeNonzero := ArcsecondHundredths.Nonzero

def gravitationalRayDeflectionModel
    (framework : LightGravityFramework T) :
    GravitationalRayDeflectionModel
      T.Description T.Regime T.LightRay ArcsecondHundredths :=
  framework.toGravitationalRayDeflectionContext.modelAt
    framework.firstOrderDescription framework.firstOrderRegime
      framework.selectedRay solarDeflection1911

theorem gravitational_ray_deflection_model_retains_paper_semantics
    (framework : LightGravityFramework T) :
    framework.toGravitationalRayDeflectionContext
      |>.SelectedRayDeflectionSemanticsAt
        framework.gravitationalRayDeflectionModel :=
  rfl

/--
The shared ray-deflection model retains the first-order description and
regime, selected transverse solar ray, and paper value of 0.83 arcseconds.

Primary-source anchors: journal pp. 906-908, section 4.
-/
theorem gravitational_ray_deflection_model_retains_all_physical_indices
    (framework : LightGravityFramework T) :
    framework.gravitationalRayDeflectionModel.description =
        framework.firstOrderDescription ∧
      framework.gravitationalRayDeflectionModel.regime =
          framework.firstOrderRegime ∧
        framework.gravitationalRayDeflectionModel.propagationSetup =
            framework.selectedRay ∧
          framework.gravitationalRayDeflectionModel.deflection =
              solarDeflection1911 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def toGravitationalRayDeflectionInterpretation
    (framework : LightGravityFramework T) :
    GravitationalRayDeflectionInterpretation
      Einstein1911DeflectionTheory Einstein1911DeflectionWorld
        T.Description T.Regime T.LightRay ArcsecondHundredths where
  theoryUsesRayDeflectionModel := fun theory model =>
    theory = .equivalenceBasedFirstOrderGravity ∧
      model = framework.gravitationalRayDeflectionModel
  rayDeflectionModelRepresentsWorld := fun model world =>
    world = .selectedSolarGrazingRay ∧
      model = framework.gravitationalRayDeflectionModel
  theoryClaim := fun theory model claim =>
    theory = .equivalenceBasedFirstOrderGravity ∧
      (framework.toGravitationalRayDeflectionContext
        |>.ClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .selectedSolarGrazingRay ∧
      (framework.toGravitationalRayDeflectionContext
        |>.ClaimHoldsAt model claim)

theorem huygens_calculation_realizes_shared_deflection_bridge
    (framework : LightGravityFramework T)
    (huygens :
      framework.huygensConstructionApplied
        framework.selectedRay framework.firstOrderRegime)
    (calculation : framework.LightDeflectionCalculation) :
    framework.toGravitationalRayDeflectionContext
      |>.DeflectionCalculationBridgeAt
        framework.firstOrderDescription framework.selectedRay
          solarDeflection1911 framework.firstOrderRegime := by
  intro setup
  exact
    ⟨rfl, (calculation setup.1 setup.2.1 setup.2.2 huygens).2.1⟩

theorem paper_value_realizes_shared_nonzero_deflection_assessment
    (framework : LightGravityFramework T) :
    framework.toGravitationalRayDeflectionContext
      |>.NonzeroDeflectionAssessmentBridgeAt
        framework.firstOrderDescription framework.selectedRay
          solarDeflection1911 framework.firstOrderRegime := by
  intro _
  exact solarDeflection1911_is_nonzero

theorem first_order_inputs_make_shared_ray_deflection_route_applicable
    (framework : LightGravityFramework T)
    (valid :
      framework.validity.validAt
        framework.firstOrderDescription framework.firstOrderRegime)
    (variableSpeed :
      framework.coordinateLightSpeedDependsOnPotential
        framework.firstOrderRegime)
    (transverse :
      framework.transverseLightRayInField
        framework.selectedRay framework.firstOrderRegime)
    (huygens :
      framework.huygensConstructionApplied
        framework.selectedRay framework.firstOrderRegime)
    (calculation : framework.LightDeflectionCalculation) :
    framework.toGravitationalRayDeflectionContext
      |>.GravitationalRayDeflectionRouteApplicableAt
        framework.gravitationalRayDeflectionModel :=
  framework.toGravitationalRayDeflectionContext
    |>.setup_and_bridges_make_ray_deflection_route_applicable
      framework.gravitational_ray_deflection_model_retains_paper_semantics
      ⟨valid, variableSpeed, transverse⟩
      (framework.huygens_calculation_realizes_shared_deflection_bridge
        huygens calculation)
      framework.paper_value_realizes_shared_nonzero_deflection_assessment

/--
The 1911 source derivation retains the valid first-order scope, variable
coordinate light speed, transverse solar ray, Huygens construction, and the
paper-local deflection calculation. It is not identified with the later
static-metric/null-ray derivation.
-/
def einstein1911RayDeflectionDerivationObtains
    (framework : LightGravityFramework T) :
    Einstein1911RayDeflectionDerivation → Prop
  | .coordinateLightSpeedHuygensSolarDeflection =>
      framework.validity.validAt
          framework.firstOrderDescription framework.firstOrderRegime ∧
        framework.coordinateLightSpeedDependsOnPotential
            framework.firstOrderRegime ∧
          framework.transverseLightRayInField
              framework.selectedRay framework.firstOrderRegime ∧
            framework.huygensConstructionApplied
                framework.selectedRay framework.firstOrderRegime ∧
              framework.LightDeflectionCalculation

/--
Journal pp. 906-908, equations (3)-(5): the coordinate-light-speed relation,
transverse-ray setup, and Huygens calculation yield the reported nonzero
solar bending. These raw inputs realize the ordinary shared structural
explanation without consuming the established deflection endpoint.
-/
theorem
    first_order_huygens_source_inputs_realize_structural_gravitational_ray_deflection
    (framework : LightGravityFramework T)
    (valid :
      framework.validity.validAt
        framework.firstOrderDescription framework.firstOrderRegime)
    (variableSpeed :
      framework.coordinateLightSpeedDependsOnPotential
        framework.firstOrderRegime)
    (transverse :
      framework.transverseLightRayInField
        framework.selectedRay framework.firstOrderRegime)
    (huygens :
      framework.huygensConstructionApplied
        framework.selectedRay framework.firstOrderRegime)
    (calculation : framework.LightDeflectionCalculation) :
    framework.toGravitationalRayDeflectionContext
      |>.DirectStructuralGravitationalRayDeflectionExplanationAt
        framework.gravitationalRayDeflectionModel := by
  exact
    GravitationalRayDeflectionContext.applicable_route_realizes_structural_gravitational_ray_deflection_explanation
        framework.toGravitationalRayDeflectionContext
        framework.gravitationalRayDeflectionModel
        (framework
          |>.first_order_inputs_make_shared_ray_deflection_route_applicable
            valid variableSpeed transverse huygens calculation)

/-- Einstein 1911's typed Huygens derivation reconstructs the shared route. -/
theorem
    einstein_1911_ray_deflection_source_derivation_makes_shared_route_applicable
    (framework : LightGravityFramework T)
    (source :
      framework.einstein1911RayDeflectionDerivationObtains
        .coordinateLightSpeedHuygensSolarDeflection) :
    framework.toGravitationalRayDeflectionContext
      |>.GravitationalRayDeflectionRouteApplicableAt
        framework.gravitationalRayDeflectionModel := by
  rcases source with
    ⟨valid, variableSpeed, transverse, huygens, calculation⟩
  exact
    framework.first_order_inputs_make_shared_ray_deflection_route_applicable
      valid variableSpeed transverse huygens calculation

/--
Journal pp. 906-908: the typed coordinate-light-speed/Huygens derivation
realizes the stronger source-sensitive explanation without consuming the
completed endpoint or ordinary explanation.
-/
theorem
    coordinate_light_speed_huygens_solar_deflection_realizes_source_structural_gravitational_ray_deflection_explanation
    (framework : LightGravityFramework T)
    (valid :
      framework.validity.validAt
        framework.firstOrderDescription framework.firstOrderRegime)
    (variableSpeed :
      framework.coordinateLightSpeedDependsOnPotential
        framework.firstOrderRegime)
    (transverse :
      framework.transverseLightRayInField
        framework.selectedRay framework.firstOrderRegime)
    (huygens :
      framework.huygensConstructionApplied
        framework.selectedRay framework.firstOrderRegime)
    (calculation : framework.LightDeflectionCalculation) :
    framework.toGravitationalRayDeflectionContext
      |>.DirectSourceStructuralGravitationalRayDeflectionExplanationAt
        framework.gravitationalRayDeflectionModel
          .coordinateLightSpeedHuygensSolarDeflection
            framework.einstein1911RayDeflectionDerivationObtains := by
  have source :
      framework.einstein1911RayDeflectionDerivationObtains
        .coordinateLightSpeedHuygensSolarDeflection :=
    ⟨valid, variableSpeed, transverse, huygens, calculation⟩
  exact
    GravitationalRayDeflectionContext.source_derivation_and_applicable_route_realize_source_structural_gravitational_ray_deflection_explanation
        framework.toGravitationalRayDeflectionContext
        framework.gravitationalRayDeflectionModel
        Einstein1911RayDeflectionDerivation.coordinateLightSpeedHuygensSolarDeflection
        framework.einstein1911RayDeflectionDerivationObtains
        source
        (framework
          |>.einstein_1911_ray_deflection_source_derivation_makes_shared_route_applicable
            source)

theorem first_order_route_realizes_shared_gravitational_ray_deflection
    (framework : LightGravityFramework T)
    (valid :
      framework.validity.validAt
        framework.firstOrderDescription framework.firstOrderRegime)
    (variableSpeed :
      framework.coordinateLightSpeedDependsOnPotential
        framework.firstOrderRegime)
    (transverse :
      framework.transverseLightRayInField
        framework.selectedRay framework.firstOrderRegime)
    (huygens :
      framework.huygensConstructionApplied
        framework.selectedRay framework.firstOrderRegime)
    (calculation : framework.LightDeflectionCalculation) :
    framework.toGravitationalRayDeflectionContext
      |>.EstablishedGravitationalRayDeflectionAt
        framework.gravitationalRayDeflectionModel :=
  framework.toGravitationalRayDeflectionContext
    |>.applicable_route_establishes_gravitational_ray_deflection
      (framework
        |>.first_order_inputs_make_shared_ray_deflection_route_applicable
          valid variableSpeed transverse huygens calculation)

/--
The selected first-order route directly realizes the shared ray-deflection
content at its named model: the valid description, transverse gravitational
light propagation, Huygens calculation, and nonzero 0.83-arcsecond result hold
together.

Primary-source anchors: journal pp. 906-908, section 4, especially equation
(3), the Huygens construction in equations (4)-(5), and the stated
0.83-arcsecond solar deflection.
-/
theorem
    first_order_route_exhibits_nonvacuous_shared_gravitational_ray_deflection
    (framework : LightGravityFramework T)
    (valid :
      framework.validity.validAt
        framework.firstOrderDescription framework.firstOrderRegime)
    (variableSpeed :
      framework.coordinateLightSpeedDependsOnPotential
        framework.firstOrderRegime)
    (transverse :
      framework.transverseLightRayInField
        framework.selectedRay framework.firstOrderRegime)
    (huygens :
      framework.huygensConstructionApplied
        framework.selectedRay framework.firstOrderRegime)
    (calculation : framework.LightDeflectionCalculation) :
    framework.gravitationalRayDeflectionModel
      |>.NonvacuousGravitationalRayDeflectionAt :=
  framework.toGravitationalRayDeflectionContext
    |>.established_deflection_exhibits_nonvacuous_gravitational_ray_deflection
      (framework
        |>.first_order_route_realizes_shared_gravitational_ray_deflection
          valid variableSpeed transverse huygens calculation)

/--
The original optical comparison retains the accelerated-frame clock argument,
printed frequency and coordinate-speed formulas, transverse Huygens
construction, separate deflection calculation, and exact 0.83-arcsecond
source value.
-/
def einstein1911OpticalHandoffDerivationObtains
    (framework : LightGravityFramework T) :
    Einstein1911OpticalHandoffDerivation -> Prop
  | .acceleratedClockCoordinateSpeedHuygensSolarOptics =>
      framework.physicallyEquivalentForAllProcesses
          framework.gravitationalFrame framework.acceleratedFrame
            framework.firstOrderRegime ∧
        framework.FrequencyComparisonSetup ∧
          framework.FrequencyShiftCalculation ∧
            framework.CoordinateLightSpeedCalculation ∧
              framework.FrequencyFormulaPackageAt ∧
                framework.CoordinateLightSpeedFormulaPackageAt ∧
                  framework.coordinateLightSpeedDependsOnPotential
                      framework.firstOrderRegime ∧
                    framework.transverseLightRayInField
                        framework.selectedRay framework.firstOrderRegime ∧
                      framework.huygensConstructionApplied
                          framework.selectedRay framework.firstOrderRegime ∧
                        framework.LightDeflectionCalculation ∧
                          framework.DeflectionFormulaPackageAt ∧
                            framework.gravitationalRayDeflectionModel.deflection.hundredths = 83

/--
Equations (2)-(4) connect accelerated-frame clock comparison, the distinct
coordinate-light-speed calculation, and the Huygens solar-ray prediction.
The original `0.83` arcseconds is retained exactly as 83 hundredths.
-/
def firstOrderOpticalFrequencyRayHandoff
    (framework : LightGravityFramework T) :
    GravitationalFrequencyRayHandoff
      T.Description T.Regime T.Location T.Signal T.Phenomenon
        T.LightRay ArcsecondHundredths where
  frequencyModel := framework.firstOrderFrequencyShiftModel
  rayModel := framework.gravitationalRayDeflectionModel
  derivationMode := .acceleratedCoordinateSpeedHuygens
  signalAndRayRepresentCommonPropagationAt :=
    fun signal ray description regime =>
      signal = framework.selectedSignal /\
        ray = framework.selectedRay /\
          description = framework.firstOrderDescription /\
            regime = framework.firstOrderRegime /\
              framework.coordinateLightSpeedDependsOnPotential regime /\
                framework.transverseLightRayInField ray regime
  deflectionHundredthsAt := fun value => value.hundredths
  reportedSolarDeflectionHundredths := 83
  paperLocalOpticalDerivationAt := fun frequency ray mode =>
    mode = .acceleratedCoordinateSpeedHuygens /\
      frequency.signal = framework.selectedSignal /\
        ray.propagationSetup = framework.selectedRay /\
          framework.physicallyEquivalentForAllProcesses
              framework.gravitationalFrame framework.acceleratedFrame
                framework.firstOrderRegime /\
            framework.FrequencyComparisonSetup /\
              framework.FrequencyShiftCalculation /\
                framework.CoordinateLightSpeedCalculation /\
                  framework.FrequencyFormulaPackageAt /\
                    framework.CoordinateLightSpeedFormulaPackageAt /\
                      framework.huygensConstructionApplied
                          framework.selectedRay framework.firstOrderRegime /\
                        framework.LightDeflectionCalculation /\
                          framework.DeflectionFormulaPackageAt /\
                            ray.deflection.hundredths = 83

/--
The original accelerated-frame frequency shift, equation-(3) optical bridge,
and Huygens calculation realize one actually inhabited optical composition
with Einstein's printed `0.83`-arcsecond prediction.
-/
theorem first_order_clock_and_huygens_routes_realize_composed_solar_optics
    (framework : LightGravityFramework T)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (comparison : framework.FrequencyComparisonSetup)
    (frequencyCalculation : framework.FrequencyShiftCalculation)
    (coordinateSpeedCalculation : framework.CoordinateLightSpeedCalculation)
    (valid :
      framework.validity.validAt
        framework.firstOrderDescription framework.firstOrderRegime)
    (variableSpeed :
      framework.coordinateLightSpeedDependsOnPotential
        framework.firstOrderRegime)
    (transverse :
      framework.transverseLightRayInField
        framework.selectedRay framework.firstOrderRegime)
    (huygens :
      framework.huygensConstructionApplied
        framework.selectedRay framework.firstOrderRegime)
    (deflectionCalculation : framework.LightDeflectionCalculation) :
    framework.firstOrderOpticalFrequencyRayHandoff
      |>.NonvacuousGravitationalFrequencyAndRayDeflectionAt := by
  have frequencyFormula :=
    framework.frequency_shift_calculation_retains_printed_formula_package
      equivalence comparison frequencyCalculation
  have clockRates :=
    (framework
      |>.accelerated_frame_frequency_comparison_yields_redshift_and_clock_rate
        equivalence comparison frequencyCalculation).2.1
  have coordinateFormula :=
    framework.coordinate_light_speed_calculation_retains_printed_equation_three
      clockRates coordinateSpeedCalculation
  have deflectionFormula :=
    framework.light_deflection_calculation_retains_printed_formula_package
      valid variableSpeed transverse huygens deflectionCalculation
  apply
    GravitationalFrequencyRayHandoff.frequency_handoff_and_ray_deflection_realize_composed_optical_prediction
      framework.firstOrderOpticalFrequencyRayHandoff
  · exact
      framework.first_order_frequency_route_exhibits_nonvacuous_shared_gravitational_shift
        equivalence comparison frequencyCalculation
  · refine ⟨⟨rfl, rfl, ?_, rfl, by change 0 < (83 : Nat); decide⟩, ?_⟩
    · exact ⟨rfl, rfl, rfl, rfl, variableSpeed, transverse⟩
    · exact ⟨rfl, rfl, rfl, equivalence, comparison, frequencyCalculation,
        coordinateSpeedCalculation, frequencyFormula, coordinateFormula,
        huygens, deflectionCalculation, deflectionFormula, rfl⟩
  · exact
      framework.first_order_route_exhibits_nonvacuous_shared_gravitational_ray_deflection
        valid variableSpeed transverse huygens deflectionCalculation

/--
Einstein's original 1911 optical composition retains its separately sourced
accelerated-clock and Huygens arguments together with the independent
coordinate-speed comparison and printed 0.83-arcsecond prediction.
-/
theorem
    first_order_clock_and_huygens_realize_source_sensitive_composed_solar_optics
    (framework : LightGravityFramework T)
    (equivalence :
      framework.physicallyEquivalentForAllProcesses
        framework.gravitationalFrame framework.acceleratedFrame
          framework.firstOrderRegime)
    (comparison : framework.FrequencyComparisonSetup)
    (frequencyCalculation : framework.FrequencyShiftCalculation)
    (coordinateSpeedCalculation : framework.CoordinateLightSpeedCalculation)
    (valid :
      framework.validity.validAt
        framework.firstOrderDescription framework.firstOrderRegime)
    (variableSpeed :
      framework.coordinateLightSpeedDependsOnPotential
        framework.firstOrderRegime)
    (transverse :
      framework.transverseLightRayInField
        framework.selectedRay framework.firstOrderRegime)
    (huygens :
      framework.huygensConstructionApplied
        framework.selectedRay framework.firstOrderRegime)
    (deflectionCalculation : framework.LightDeflectionCalculation) :
    framework.firstOrderOpticalFrequencyRayHandoff
      |>.SourceSensitiveGravitationalFrequencyAndRayDeflectionAt
        framework.toGravitationalFrequencyShiftContext
          framework.toGravitationalRayDeflectionContext
            .acceleratedFrameDopplerClockComparison
              framework.einstein1911FrequencyShiftDerivationObtains
              .coordinateLightSpeedHuygensSolarDeflection
                framework.einstein1911RayDeflectionDerivationObtains
                .acceleratedClockCoordinateSpeedHuygensSolarOptics
                  framework.einstein1911OpticalHandoffDerivationObtains := by
  have frequencyFormula :=
    framework.frequency_shift_calculation_retains_printed_formula_package
      equivalence comparison frequencyCalculation
  have clockRates :=
    (framework
      |>.accelerated_frame_frequency_comparison_yields_redshift_and_clock_rate
        equivalence comparison frequencyCalculation).2.1
  have coordinateFormula :=
    framework.coordinate_light_speed_calculation_retains_printed_equation_three
      clockRates coordinateSpeedCalculation
  have deflectionFormula :=
    framework.light_deflection_calculation_retains_printed_formula_package
      valid variableSpeed transverse huygens deflectionCalculation
  apply
    framework.firstOrderOpticalFrequencyRayHandoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_optical_composition
        framework.toGravitationalFrequencyShiftContext
          framework.toGravitationalRayDeflectionContext
  · exact
      framework.first_order_clock_and_huygens_routes_realize_composed_solar_optics
        equivalence comparison frequencyCalculation coordinateSpeedCalculation
          valid variableSpeed transverse huygens deflectionCalculation
  · exact framework.first_order_frequency_shift_model_retains_paper_semantics
  · exact framework.gravitational_ray_deflection_model_retains_paper_semantics
  · exact
      framework
        |>.first_order_source_inputs_realize_source_structural_gravitational_frequency_shift
          equivalence comparison frequencyCalculation
  · exact
      framework
        |>.coordinate_light_speed_huygens_solar_deflection_realizes_source_structural_gravitational_ray_deflection_explanation
          valid variableSpeed transverse huygens deflectionCalculation
  · exact
      ⟨equivalence, comparison, frequencyCalculation,
        coordinateSpeedCalculation, frequencyFormula, coordinateFormula,
          variableSpeed, transverse, huygens, deflectionCalculation,
            deflectionFormula, rfl⟩

theorem gravitational_ray_deflection_model_inputs_establish_theory_model_grounding
    (framework : LightGravityFramework T)
    (valid :
      framework.validity.validAt
        framework.firstOrderDescription framework.firstOrderRegime)
    (variableSpeed :
      framework.coordinateLightSpeedDependsOnPotential
        framework.firstOrderRegime)
    (transverse :
      framework.transverseLightRayInField
        framework.selectedRay framework.firstOrderRegime) :
    framework.toGravitationalRayDeflectionContext
      |>.TheoryModelGroundingAt
        framework.toGravitationalRayDeflectionInterpretation
          .equivalenceBasedFirstOrderGravity .selectedSolarGrazingRay
            framework.gravitationalRayDeflectionModel :=
  framework.toGravitationalRayDeflectionContext
    |>.theory_model_inputs_establish_grounding
      framework.toGravitationalRayDeflectionInterpretation
      ⟨framework.gravitational_ray_deflection_model_retains_paper_semantics,
        valid, variableSpeed, transverse⟩
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun _ modelClaim => ⟨rfl, modelClaim⟩)
      (fun _ modelClaim => ⟨rfl, modelClaim⟩)

theorem first_order_route_establishes_theory_model_grounded_ray_deflection
    (framework : LightGravityFramework T)
    (valid :
      framework.validity.validAt
        framework.firstOrderDescription framework.firstOrderRegime)
    (variableSpeed :
      framework.coordinateLightSpeedDependsOnPotential
        framework.firstOrderRegime)
    (transverse :
      framework.transverseLightRayInField
        framework.selectedRay framework.firstOrderRegime)
    (huygens :
      framework.huygensConstructionApplied
        framework.selectedRay framework.firstOrderRegime)
    (calculation : framework.LightDeflectionCalculation) :
    framework.toGravitationalRayDeflectionContext
      |>.TheoryModelGroundedGravitationalRayDeflectionAt
        framework.toGravitationalRayDeflectionInterpretation
          .equivalenceBasedFirstOrderGravity .selectedSolarGrazingRay
            framework.gravitationalRayDeflectionModel := by
  let shared := framework.toGravitationalRayDeflectionContext
  have established :=
    framework.first_order_route_realizes_shared_gravitational_ray_deflection
      valid variableSpeed transverse huygens calculation
  exact
    shared
      |>.established_deflection_and_grounding_establish_grounded_deflection
        framework.toGravitationalRayDeflectionInterpretation
        established
        (framework
          |>.gravitational_ray_deflection_model_inputs_establish_theory_model_grounding
            valid variableSpeed transverse)

theorem grounded_first_order_ray_deflection_transfers_every_shared_claim
    (framework : LightGravityFramework T)
    (grounded :
      framework.toGravitationalRayDeflectionContext
        |>.TheoryModelGroundedGravitationalRayDeflectionAt
          framework.toGravitationalRayDeflectionInterpretation
          .equivalenceBasedFirstOrderGravity .selectedSolarGrazingRay
          framework.gravitationalRayDeflectionModel) :
    ∀ claim,
      (framework.toGravitationalRayDeflectionContext
        |>.toTheoryModelContext
          framework.toGravitationalRayDeflectionInterpretation
        |>.theoryEntails
          (gravitationalRayDeflectionTheoryAt
            Einstein1911DeflectionTheory.equivalenceBasedFirstOrderGravity
            framework.gravitationalRayDeflectionModel)
          claim ()) ∧
        (framework.toGravitationalRayDeflectionContext
          |>.toTheoryModelContext
            framework.toGravitationalRayDeflectionInterpretation
          |>.trueIn
            (gravitationalRayDeflectionWorldAt
              Einstein1911DeflectionWorld.selectedSolarGrazingRay
              framework.gravitationalRayDeflectionModel)
            claim ()) :=
  framework.toGravitationalRayDeflectionContext
    |>.grounded_deflection_transfers_all_selected_claims_to_theory_and_world
      grounded

namespace Countermodels

structure ReducedEquivalenceReadout where
  gravitationalFrameIndex : Nat
  acceleratedFrameIndex : Nat
  firstBodyIndex : Nat
  secondBodyIndex : Nat
  freeBodyCount : Nat
  gravitationalAccelerationValue : Real
  acceleratedFrameAccelerationValue : Real
  firstFreeFallAccelerationValue : Real
  secondFreeFallAccelerationValue : Real
  mechanicallyMatchedProcessCount : Nat
  selectedPhysicalProcessCount : Nat
  physicallyMatchedProcessCount : Nat
  arbitraryFieldComponentCount : Nat
  eliminableFieldComponentCount : Nat

def ReducedEquivalenceReadout.HasUniversalFreeFallAndMechanicalEquivalence
    (readout : ReducedEquivalenceReadout) : Prop :=
  readout.gravitationalFrameIndex ≠ readout.acceleratedFrameIndex ∧
    readout.firstBodyIndex ≠ readout.secondBodyIndex ∧
      readout.firstBodyIndex < readout.freeBodyCount ∧
        readout.secondBodyIndex < readout.freeBodyCount ∧
          readout.gravitationalAccelerationValue =
            readout.acceleratedFrameAccelerationValue ∧
              readout.firstFreeFallAccelerationValue =
                readout.gravitationalAccelerationValue ∧
                  readout.secondFreeFallAccelerationValue =
                    readout.gravitationalAccelerationValue ∧
                      0 < readout.mechanicallyMatchedProcessCount

def ReducedEquivalenceReadout.HasFullProcessEquivalence
    (readout : ReducedEquivalenceReadout) : Prop :=
  0 < readout.selectedPhysicalProcessCount ∧
    readout.physicallyMatchedProcessCount =
      readout.selectedPhysicalProcessCount

def ReducedEquivalenceReadout.EliminatesArbitraryGravitationalField
    (readout : ReducedEquivalenceReadout) : Prop :=
  readout.arbitraryFieldComponentCount ≤
    readout.eliminableFieldComponentCount

def freeFallWithoutFullEquivalence : ReducedEquivalenceReadout where
  gravitationalFrameIndex := 0
  acceleratedFrameIndex := 1
  firstBodyIndex := 0
  secondBodyIndex := 1
  freeBodyCount := 2
  gravitationalAccelerationValue := 1
  acceleratedFrameAccelerationValue := 1
  firstFreeFallAccelerationValue := 1
  secondFreeFallAccelerationValue := 1
  mechanicallyMatchedProcessCount := 1
  selectedPhysicalProcessCount := 2
  physicallyMatchedProcessCount := 1
  arbitraryFieldComponentCount := 2
  eliminableFieldComponentCount := 1

theorem universal_free_fall_does_not_entail_full_process_equivalence :
    ReducedEquivalenceReadout.HasUniversalFreeFallAndMechanicalEquivalence
        freeFallWithoutFullEquivalence ∧
      ¬freeFallWithoutFullEquivalence.HasFullProcessEquivalence ∧
        ¬freeFallWithoutFullEquivalence.EliminatesArbitraryGravitationalField := by
  norm_num [ReducedEquivalenceReadout.HasUniversalFreeFallAndMechanicalEquivalence,
    ReducedEquivalenceReadout.HasFullProcessEquivalence,
    ReducedEquivalenceReadout.EliminatesArbitraryGravitationalField,
    freeFallWithoutFullEquivalence]

structure ReducedSpectralEvidenceReadout where
  emittedFrequencyValue : Real
  receivedFrequencyValue : Real
  predictedRelativeRedshiftValue : Real
  pressureShiftMagnitudeValue : Real
  temperatureShiftMagnitudeValue : Real
  unresolvedSystematicMagnitudeValue : Real
  observedSolarLineCount : Nat
  conclusiveSolarLineCount : Nat

def ReducedSpectralEvidenceReadout.HasPredictedSolarRedshift
    (readout : ReducedSpectralEvidenceReadout) : Prop :=
  0 < readout.emittedFrequencyValue ∧
    readout.predictedRelativeRedshiftValue =
      (readout.emittedFrequencyValue - readout.receivedFrequencyValue) /
        readout.emittedFrequencyValue ∧
          readout.predictedRelativeRedshiftValue =
            (2 : Real) / 10 ^ 6 ∧
              0 < readout.observedSolarLineCount

def ReducedSpectralEvidenceReadout.HasPressureTemperatureConfound
    (readout : ReducedSpectralEvidenceReadout) : Prop :=
  0 < readout.pressureShiftMagnitudeValue ∧
    0 < readout.temperatureShiftMagnitudeValue ∧
      readout.unresolvedSystematicMagnitudeValue =
        readout.pressureShiftMagnitudeValue +
          readout.temperatureShiftMagnitudeValue

def ReducedSpectralEvidenceReadout.HasConclusiveSpectralTest
    (readout : ReducedSpectralEvidenceReadout) : Prop :=
  readout.unresolvedSystematicMagnitudeValue <
      readout.predictedRelativeRedshiftValue ∧
    readout.observedSolarLineCount ≤ readout.conclusiveSolarLineCount

noncomputable def predictedShiftWithoutConclusiveEvidence :
    ReducedSpectralEvidenceReadout where
  emittedFrequencyValue := 1
  receivedFrequencyValue := 1 - (2 : Real) / 10 ^ 6
  predictedRelativeRedshiftValue := (2 : Real) / 10 ^ 6
  pressureShiftMagnitudeValue := (1 : Real) / 10 ^ 6
  temperatureShiftMagnitudeValue := (1 : Real) / 10 ^ 6
  unresolvedSystematicMagnitudeValue := (2 : Real) / 10 ^ 6
  observedSolarLineCount := 1
  conclusiveSolarLineCount := 0

theorem predicted_spectral_shift_need_not_be_empirically_conclusive :
    predictedShiftWithoutConclusiveEvidence.HasPredictedSolarRedshift ∧
      predictedShiftWithoutConclusiveEvidence.HasPressureTemperatureConfound ∧
        ¬predictedShiftWithoutConclusiveEvidence.HasConclusiveSpectralTest := by
  norm_num [ReducedSpectralEvidenceReadout.HasPredictedSolarRedshift,
    ReducedSpectralEvidenceReadout.HasPressureTemperatureConfound,
    ReducedSpectralEvidenceReadout.HasConclusiveSpectralTest,
    predictedShiftWithoutConclusiveEvidence]

structure ReducedHuygensReadout where
  referenceLightSpeedValue : Real
  potentialDifferenceValue : Real
  lowerPointLightSpeedValue : Real
  upperPointLightSpeedValue : Real
  phasePointSeparationValue : Real
  timeIncrementValue : Real
  normalCoordinateSpeedDerivativeValue : Real
  normalPotentialDerivativeValue : Real
  curvaturePerPathLengthValue : Real
  potentialGradientPathIntegralValue : Real
  deflectionAngleValue : Real

def ReducedHuygensReadout.HasPositionDependentCoordinateLightSpeed
    (readout : ReducedHuygensReadout) : Prop :=
  0 < readout.referenceLightSpeedValue ∧
    readout.potentialDifferenceValue ≠ 0 ∧
      readout.lowerPointLightSpeedValue ≠
        readout.upperPointLightSpeedValue ∧
          readout.lowerPointLightSpeedValue -
              readout.upperPointLightSpeedValue =
            readout.potentialDifferenceValue /
              readout.referenceLightSpeedValue

def ReducedHuygensReadout.HasHuygensDeflectionCalculation
    (readout : ReducedHuygensReadout) : Prop :=
  readout.phasePointSeparationValue ≠ 0 ∧
    0 < readout.timeIncrementValue ∧
      ((readout.lowerPointLightSpeedValue -
          readout.upperPointLightSpeedValue) *
          readout.timeIncrementValue) /
          readout.phasePointSeparationValue =
        -readout.normalCoordinateSpeedDerivativeValue *
          readout.timeIncrementValue ∧
            readout.curvaturePerPathLengthValue =
              -(1 / readout.referenceLightSpeedValue) *
                readout.normalCoordinateSpeedDerivativeValue ∧
                  readout.curvaturePerPathLengthValue =
                    -(1 / readout.referenceLightSpeedValue ^ 2) *
                      readout.normalPotentialDerivativeValue ∧
                        readout.deflectionAngleValue =
                          -(1 / readout.referenceLightSpeedValue ^ 2) *
                            readout.potentialGradientPathIntegralValue

noncomputable def variableSpeedWithoutHuygensCalculation :
    ReducedHuygensReadout where
  referenceLightSpeedValue := 1
  potentialDifferenceValue := -(2 : Real) / 10 ^ 6
  lowerPointLightSpeedValue := 1 - (2 : Real) / 10 ^ 6
  upperPointLightSpeedValue := 1
  phasePointSeparationValue := 1
  timeIncrementValue := 1
  normalCoordinateSpeedDerivativeValue := 0
  normalPotentialDerivativeValue := 0
  curvaturePerPathLengthValue := 0
  potentialGradientPathIntegralValue := 0
  deflectionAngleValue := 0

theorem position_dependent_light_speed_does_not_perform_huygens_calculation :
    ReducedHuygensReadout.HasPositionDependentCoordinateLightSpeed
        variableSpeedWithoutHuygensCalculation ∧
      ¬variableSpeedWithoutHuygensCalculation.HasHuygensDeflectionCalculation := by
  norm_num [ReducedHuygensReadout.HasPositionDependentCoordinateLightSpeed,
    ReducedHuygensReadout.HasHuygensDeflectionCalculation,
    variableSpeedWithoutHuygensCalculation]

end Countermodels

end LightGravityFramework

end PhysicsLogic.Papers.Einstein1911
