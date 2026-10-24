import PhysicsLogic.Papers.Guth1981.RadiationHorizon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Standard-Cosmology Horizon Readout

The causal geometry has a smaller independent review core in
RadiationHorizon/Definitions.lean. This module attaches it to the thermal and
numerical formula obligations of Guth's preprint p. 8. Those obligations are
not silently inferred from the radiation geometry. Diagnostic models live in
the main paper and are not dependencies of this module.
-/

set_option autoImplicit false
namespace PhysicsLogic.Papers.Guth1981

/--
Selected real-valued content of the radiation-era horizon calculation in
Guth's standard cosmology. The readout keeps preprint p. 8 equations
(2.17)-(2.20) paper-local: temperature-time evolution, physical horizon
distance, entropy-rescaled observed-region size, and the resulting
horizon-volume ratio are retained before the named horizon diagnosis is used.
The horizon radius and light-cone integral are computed from the actual scale
factor. The selected radiation scaling and the finite integration domain
remain explicit physical requirements.
-/
structure StandardHorizonFormulaReadout where
  planckMassValue : Real
  gammaValue : Real
  effectiveRelativisticDegreesValue : Real
  presentEntropyDensityValue : Real
  presentPhotonTemperatureValue : Real
  presentObservedRadiusValue : Real
  temperatureValueAt : Real -> Real
  scaleFactorValueAt : Real -> Real
  entropyDensityValueAtTemperature : Real -> Real
  observedRegionRadiusValueAt : Real -> Real

namespace StandardHorizonFormulaReadout

noncomputable def lightConeIntegralFromZeroValueAt
    (_readout : StandardHorizonFormulaReadout) (time : Real) (integrand : Real → Real) : Real :=
  ∫ earlier in 0..time, integrand earlier

noncomputable def horizonDistanceValueAt (readout : StandardHorizonFormulaReadout) (time : Real) : Real :=
  readout.scaleFactorValueAt time * readout.lightConeIntegralFromZeroValueAt time
    (fun earlier => (readout.scaleFactorValueAt earlier)⁻¹)

/-- The flat radiation approximation on nonnegative times, with an arbitrary
positive normalization of the comoving coordinates. -/
def RadiationScalingAt (readout : StandardHorizonFormulaReadout) : Prop :=
  ∃ normalization : Real, 0 < normalization ∧ ∀ time : Real, 0 ≤ time →
    readout.scaleFactorValueAt time = RadiationHorizon.scaleFactor normalization time

/--
The positive real domain needed by Guth's displayed fractional powers, inverse
scale factor, entropy ratio, and volume ratio. Positivity is retained for
every selected positive time rather than only at the numerical example.
-/
def FormulaDomainAt
    (readout : StandardHorizonFormulaReadout) : Prop :=
  0 < readout.planckMassValue /\
    0 < readout.gammaValue /\
      0 < readout.effectiveRelativisticDegreesValue /\
        0 < readout.presentEntropyDensityValue /\
          0 < readout.presentPhotonTemperatureValue /\
            0 < readout.presentObservedRadiusValue /\
              forall time, 0 < time ->
                0 < readout.temperatureValueAt time /\
                  0 < readout.scaleFactorValueAt time /\
                    0 <
                      readout.entropyDensityValueAtTemperature
                        (readout.temperatureValueAt time) /\
                      0 < readout.observedRegionRadiusValueAt time

/--
Preprint p. 8, equation (2.17): in the radiation-dominated era,
`T^2 = M_p / (2 gamma t)` with
`gamma^2 = (4 pi^3 / 45) N`.
-/
def EquationTwoSeventeenTemperatureAt
    (readout : StandardHorizonFormulaReadout) (time : Real) : Prop :=
  0 < time /\
    readout.gammaValue ^ 2 =
        4 * Real.pi ^ 3 / 45 *
          readout.effectiveRelativisticDegreesValue /\
      readout.temperatureValueAt time ^ 2 =
        readout.planckMassValue /
          (2 * readout.gammaValue * time)

/--
Preprint p. 8, equation (2.18): the physical horizon is the scale factor
times the actual, integrable light-cone integral and equals `2t` in the
radiation approximation.
-/
def EquationTwoEighteenHorizonDistanceAt
    (readout : StandardHorizonFormulaReadout) (time : Real) : Prop :=
  0 < time /\
    (IntervalIntegrable (fun earlier => (readout.scaleFactorValueAt earlier)⁻¹)
      MeasureTheory.volume 0 time ∧
    readout.horizonDistanceValueAt time =
        readout.scaleFactorValueAt time *
          readout.lightConeIntegralFromZeroValueAt time
            (fun earlier => (readout.scaleFactorValueAt earlier)⁻¹)) /\
      readout.horizonDistanceValueAt time = 2 * time

set_option backward.isDefEq.respectTransparency false in
theorem radiation_scaling_derives_the_actual_integral_and_horizon_formula
    (readout : StandardHorizonFormulaReadout) (scaling : readout.RadiationScalingAt)
    (time : Real) (positive : 0 < time) : readout.EquationTwoEighteenHorizonDistanceAt time := by
  obtain ⟨normalization, normalizationPositive, scale⟩ := scaling
  have agrees : Set.EqOn (fun earlier => (readout.scaleFactorValueAt earlier)⁻¹)
      (fun earlier => (RadiationHorizon.scaleFactor normalization earlier)⁻¹) (Set.uIcc 0 time) := by
    intro earlier inside
    rw [Set.uIcc_of_le positive.le] at inside
    change (readout.scaleFactorValueAt earlier)⁻¹ =
      (RadiationHorizon.scaleFactor normalization earlier)⁻¹
    rw [scale earlier inside.1]
  refine ⟨positive, ⟨?_, rfl⟩, ?_⟩
  · apply (RadiationHorizon.the_origin_light_cone_integral_is_finite normalization time positive.le).congr
    intro earlier inside
    exact (agrees (Set.uIoc_subset_uIcc inside)).symm
  · unfold horizonDistanceValueAt lightConeIntegralFromZeroValueAt
    rw [scale time positive.le, intervalIntegral.integral_congr agrees]
    exact RadiationHorizon.the_computed_physical_horizon_is_two_times_age
      normalization time normalizationPositive positive.le

/--
Preprint p. 8, equation (2.19): adiabatic entropy conservation rescales the
present observed radius `L_p` back to time `t` by
`[s_p / s(t)]^(1/3)`.
-/
def EquationTwoNineteenObservedRegionAt
    (readout : StandardHorizonFormulaReadout) (time : Real) : Prop :=
  0 < time /\
    readout.observedRegionRadiusValueAt time =
      Real.rpow
          (readout.presentEntropyDensityValue /
            readout.entropyDensityValueAtTemperature
              (readout.temperatureValueAt time))
          ((1 : Real) / 3) *
        readout.presentObservedRadiusValue

/--
Preprint p. 8, equation (2.20): the horizon-to-observed-region volume ratio
is retained both in the source expression and in Guth's printed numerical
normalization. The later choice `N approximately 10^2`, `T = 10^17 GeV`
remains a separate numerical interpretation rather than being smuggled into
the universal formula.
-/
def EquationTwoTwentyVolumeRatioAt
    (readout : StandardHorizonFormulaReadout) (time : Real) : Prop :=
  let volumeRatio :=
    readout.horizonDistanceValueAt time ^ 3 /
      readout.observedRegionRadiusValueAt time ^ 3
  let printedSourceExpression :=
    (11 : Real) / 43 *
      Real.rpow (45 / (4 * Real.pi ^ 3)) ((3 : Real) / 2) *
        Real.rpow readout.effectiveRelativisticDegreesValue
          (-(1 : Real) / 2) *
          (readout.planckMassValue /
              (readout.presentObservedRadiusValue *
                readout.presentPhotonTemperatureValue *
                  readout.temperatureValueAt time)) ^ 3
  let printedNumericalExpression :=
    4 / (10 : Real) ^ 89 *
      Real.rpow readout.effectiveRelativisticDegreesValue
        (-(1 : Real) / 2) *
        (readout.planckMassValue /
          readout.temperatureValueAt time) ^ 3
  0 < time /\
    volumeRatio = printedSourceExpression /\
      volumeRatio = printedNumericalExpression

/--
The source-level standard-horizon calculation retains all four displayed
equations and the scale-factor law for every selected positive radiation-era
time. Thermal and numerical calibration inputs remain separate obligations.
-/
def SourceFormulaAt
    (readout : StandardHorizonFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    (forall time, 0 < time ->
      readout.EquationTwoSeventeenTemperatureAt time) /\
      (forall time, 0 < time ->
        readout.EquationTwoEighteenHorizonDistanceAt time) /\
        (forall time, 0 < time ->
          readout.EquationTwoNineteenObservedRegionAt time) /\
          (forall time, 0 < time ->
            readout.EquationTwoTwentyVolumeRatioAt time) /\
            readout.RadiationScalingAt

theorem source_formulas_determine_the_actual_radial_causal_region
    (readout : StandardHorizonFormulaReadout) (source : readout.SourceFormulaAt) :
    ∃ normalization : Real, 0 < normalization ∧ ∀ time : Real, 0 < time →
      readout.horizonDistanceValueAt time = 2 * time ∧
      ∀ coordinate : Real, RadiationHorizon.Reachable normalization time coordinate ↔
        readout.scaleFactorValueAt time * |coordinate| < readout.horizonDistanceValueAt time := by
  have scaling := source.2.2.2.2.2
  obtain ⟨normalization, normalizationPositive, scale⟩ := scaling
  refine ⟨normalization, normalizationPositive, ?_⟩
  intro time positive
  have horizon := readout.radiation_scaling_derives_the_actual_integral_and_horizon_formula
    ⟨normalization, normalizationPositive, scale⟩ time positive
  refine ⟨horizon.2.2, ?_⟩
  intro coordinate
  rw [horizon.2.2, scale time positive.le]
  exact RadiationHorizon.the_actual_physical_horizon_bounds_all_regular_radial_signals
    normalization time coordinate normalizationPositive positive

theorem equation_two_eighteen_makes_positive_time_horizon_positive
    (readout : StandardHorizonFormulaReadout)
    (time : Real)
    (source : readout.SourceFormulaAt)
    (positiveTime : 0 < time) :
    0 < readout.horizonDistanceValueAt time := by
  have horizonEquation := source.2.2.1 time positiveTime
  rw [horizonEquation.2.2]
  linarith

end StandardHorizonFormulaReadout
end PhysicsLogic.Papers.Guth1981
