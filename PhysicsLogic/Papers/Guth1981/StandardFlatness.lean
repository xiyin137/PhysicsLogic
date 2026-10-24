import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! Paper-local inputs of Guth's pp. 6-7 calculation, isolated from diagnostic
examples. These are explicit formula obligations, not proved cosmology. -/

set_option autoImplicit false
namespace PhysicsLogic.Papers.Guth1981

/--
Selected real-valued content of Guth's standard-cosmology flatness
calculation. The readout keeps preprint pp. 6-7 equations (2.10)-(2.16)
paper-local: the temperature-form Friedmann equation, conserved curvature,
current observational bounds, entropy estimate, and relative-density
fine-tuning bound remain visible before the named flatness diagnosis is used.
-/
structure StandardFlatnessFormulaReadout where
  newtonConstantValue : Real
  planckMassValue : Real
  curvatureSignValue : Real
  totalEntropyValue : Real
  presentCurvatureRadiusValue : Real
  presentHubbleValue : Real
  photonEntropyValue : Real
  neutrinoEntropyValue : Real
  temperatureDerivativeValueAtTemperature : Real -> Real
  effectiveRelativisticDegreesValueAtTemperature : Real -> Real
  curvatureParameterValueAtTemperature : Real -> Real
  scaleFactorValueAtTemperature : Real -> Real
  entropyDensityValueAtTemperature : Real -> Real
  energyDensityValueAtTemperature : Real -> Real
  criticalDensityValueAtTemperature : Real -> Real

namespace StandardFlatnessFormulaReadout

/--
The positive real domain needed by the temperature, entropy, curvature-radius,
and density ratios. The selected curvature normalization retains Guth's
`k = plus or minus 1` choice together with the separately mentioned flat limit
`k = 0`.
-/
def FormulaDomainAt
    (readout : StandardFlatnessFormulaReadout) : Prop :=
  0 < readout.newtonConstantValue /\
    0 < readout.planckMassValue /\
      0 < readout.totalEntropyValue /\
        0 < readout.presentCurvatureRadiusValue /\
          0 < readout.presentHubbleValue /\
            0 < readout.photonEntropyValue /\
              0 < readout.neutrinoEntropyValue /\
                forall temperature, 0 < temperature ->
                  0 <
                    readout.effectiveRelativisticDegreesValueAtTemperature
                      temperature /\
                    0 < readout.scaleFactorValueAtTemperature temperature /\
                      0 <
                        readout.entropyDensityValueAtTemperature
                          temperature /\
                        0 <
                          readout.energyDensityValueAtTemperature
                            temperature

/-- Guth's normalized curvature sign, with the flat case retained as the
`R -> infinity` limit discussed after equation (2.12). -/
def CurvatureSignNormalizationAt
    (readout : StandardFlatnessFormulaReadout) : Prop :=
  readout.curvatureSignValue = -1 \/
    readout.curvatureSignValue = 0 \/
      readout.curvatureSignValue = 1

/-- The Planck-mass convention used to rewrite equation (2.16). -/
def PlanckMassNormalizationAt
    (readout : StandardFlatnessFormulaReadout) : Prop :=
  readout.planckMassValue ^ 2 = 1 / readout.newtonConstantValue

/--
Preprint p. 6, equation (2.10): away from mass thresholds, the
temperature-form Friedmann equation keeps the expansion and conserved
curvature terms separate.
-/
def EquationTwoTenTemperatureFriedmannAt
    (readout : StandardFlatnessFormulaReadout)
    (temperature : Real) : Prop :=
  0 < temperature /\
    (readout.temperatureDerivativeValueAtTemperature temperature /
          temperature) ^ 2 +
        readout.curvatureParameterValueAtTemperature temperature *
          temperature ^ 2 =
      4 * Real.pi ^ 3 / 45 * readout.newtonConstantValue *
        readout.effectiveRelativisticDegreesValueAtTemperature temperature *
          temperature ^ 4

/--
Preprint p. 7, equation (2.11): the conserved curvature parameter is both
`k/(R^2 T^2)` and the entropy-rewritten expression. The equation-(2.6)
entropy density and `S = R^3 s` relation used in that rewrite are retained
instead of being hidden in a name.
-/
def EquationTwoElevenConservedCurvatureAt
    (readout : StandardFlatnessFormulaReadout)
    (temperature : Real) : Prop :=
  0 < temperature /\
    readout.entropyDensityValueAtTemperature temperature =
        2 * Real.pi ^ 2 / 45 *
          readout.effectiveRelativisticDegreesValueAtTemperature temperature *
            temperature ^ 3 /\
      readout.totalEntropyValue =
        readout.scaleFactorValueAtTemperature temperature ^ 3 *
          readout.entropyDensityValueAtTemperature temperature /\
        readout.curvatureParameterValueAtTemperature temperature =
          readout.curvatureSignValue /
            (readout.scaleFactorValueAtTemperature temperature ^ 2 *
              temperature ^ 2) /\
          readout.curvatureParameterValueAtTemperature temperature =
            readout.curvatureSignValue *
              Real.rpow
                (2 * Real.pi ^ 2 / 45 *
                  readout.effectiveRelativisticDegreesValueAtTemperature
                    temperature /
                    readout.totalEntropyValue)
                (-(2 : Real) / 3)

/-- Preprint p. 7, equation (2.12): present observations bound the current
curvature term by `9 H^2`. -/
def EquationTwoTwelvePresentCurvatureBoundAt
    (readout : StandardFlatnessFormulaReadout) : Prop :=
  abs
      (readout.curvatureSignValue /
        readout.presentCurvatureRadiusValue ^ 2) <
    9 * readout.presentHubbleValue ^ 2

/-- Preprint p. 7, equation (2.13): the photon contribution to the conserved
entropy is bounded below by `3 x 10^85`. -/
def EquationTwoThirteenPhotonEntropyAt
    (readout : StandardFlatnessFormulaReadout) : Prop :=
  readout.photonEntropyValue > 3 * (10 : Real) ^ 85

/--
Preprint p. 7, equation (2.14): three massless neutrino species give
`S_nu = (21/22) S_gamma`, and photon plus neutrino entropy contributes to the
printed total bound `S > 10^86`.
-/
def EquationTwoFourteenTotalEntropyAt
    (readout : StandardFlatnessFormulaReadout) : Prop :=
  readout.neutrinoEntropyValue =
      (21 : Real) / 22 * readout.photonEntropyValue /\
    readout.photonEntropyValue + readout.neutrinoEntropyValue <=
      readout.totalEntropyValue /\
      readout.totalEntropyValue > (10 : Real) ^ 86

/-- Preprint p. 7, equation (2.15): the conserved curvature parameter is
bounded by the entropy estimate at every selected high temperature. -/
def EquationTwoFifteenCurvatureBoundAt
    (readout : StandardFlatnessFormulaReadout)
    (temperature : Real) : Prop :=
  0 < temperature /\
    abs (readout.curvatureParameterValueAtTemperature temperature) <
      1 / (10 : Real) ^ 58 *
        Real.rpow
          (readout.effectiveRelativisticDegreesValueAtTemperature
            temperature)
          ((2 : Real) / 3)

noncomputable def RelativeDensityDeviationAt
    (readout : StandardFlatnessFormulaReadout)
    (temperature : Real) : Real :=
  (readout.energyDensityValueAtTemperature temperature -
      readout.criticalDensityValueAtTemperature temperature) /
    readout.energyDensityValueAtTemperature temperature

noncomputable def PrintedEquationTwoSixteenBoundAt
    (readout : StandardFlatnessFormulaReadout)
    (temperature : Real) : Real :=
  3 / (10 : Real) ^ 59 *
    Real.rpow
      (readout.effectiveRelativisticDegreesValueAtTemperature temperature)
      (-(1 : Real) / 3) *
      (readout.planckMassValue / temperature) ^ 2

/--
Preprint p. 7, equation (2.16): the relative deviation from critical density
is the curvature contribution rewritten with `M_p`, and it is bounded by
the printed `3 x 10^(-59)` expression.
-/
def EquationTwoSixteenRelativeDensityDeviationAt
    (readout : StandardFlatnessFormulaReadout)
    (temperature : Real) : Prop :=
  0 < temperature /\
    0 < readout.energyDensityValueAtTemperature temperature /\
      abs (readout.RelativeDensityDeviationAt temperature) =
        45 / (4 * Real.pi ^ 3) *
          (readout.planckMassValue ^ 2 /
            (readout.effectiveRelativisticDegreesValueAtTemperature
                temperature *
              temperature ^ 2)) *
            abs
              (readout.curvatureParameterValueAtTemperature temperature) /\
        abs (readout.RelativeDensityDeviationAt temperature) <
          readout.PrintedEquationTwoSixteenBoundAt temperature

/--
The source-level flatness calculation retains equations (2.10)-(2.16), their
present observational entropy inputs, and the universal high-temperature
curvature and density-deviation bounds.
-/
def SourceFormulaAt
    (readout : StandardFlatnessFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.CurvatureSignNormalizationAt /\
      readout.PlanckMassNormalizationAt /\
        (forall temperature, 0 < temperature ->
          readout.EquationTwoTenTemperatureFriedmannAt temperature) /\
          (forall temperature, 0 < temperature ->
            readout.EquationTwoElevenConservedCurvatureAt temperature) /\
            readout.EquationTwoTwelvePresentCurvatureBoundAt /\
              readout.EquationTwoThirteenPhotonEntropyAt /\
                readout.EquationTwoFourteenTotalEntropyAt /\
                  (forall temperature, 0 < temperature ->
                    readout.EquationTwoFifteenCurvatureBoundAt temperature) /\
                    forall temperature, 0 < temperature ->
                      readout.EquationTwoSixteenRelativeDensityDeviationAt
                        temperature

theorem equation_two_sixteen_bounds_signed_density_deviation
    (readout : StandardFlatnessFormulaReadout)
    (temperature : Real)
    (equation :
      readout.EquationTwoSixteenRelativeDensityDeviationAt temperature) :
    readout.RelativeDensityDeviationAt temperature <
      readout.PrintedEquationTwoSixteenBoundAt temperature := by
  have absoluteBound := equation.2.2.2
  have lower :=
    le_abs_self (readout.RelativeDensityDeviationAt temperature)
  linarith

end StandardFlatnessFormulaReadout
end PhysicsLogic.Papers.Guth1981
