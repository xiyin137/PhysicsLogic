import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Evans-Coleman Similarity Semantics

Paper-local source distinctions for the original gr-qc/9402041v1 author TeX.
The paragraph introducing the perfect fluid calls rho total energy density,
but prints T^{mu nu}=rho U^mu U^nu+p g^{mu nu}. In a normalized comoving
orthonormal frame this gives energy rho-p, not rho. The subsequent fluid
equations instead contain rho+p. Both expressions are retained here without
silently using the printed expression as a consistent radiation-fluid input.

The similarity paragraph reports n approximately 1.1485, exterior metric
approximately 1.07, mass ratio approaching 0.0596, and scaled density
approaching 0.00956. The closing paragraph reports lapse exponent
approximately 0.129. These are report labels, not exact physical parameters.
The explicit examples below test calibration, not Einstein-fluid solutions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EvansColeman1994.Similarity

noncomputable section

open Filter Topology

structure RestFrameStress where
  density : Real
  pressure : Real

namespace RestFrameStress

def Radiation (fluid : RestFrameStress) : Prop :=
  0 < fluid.density /\ fluid.pressure = fluid.density / 3

/-- Contraction of the printed tensor with the unit comoving observer. -/
def printedEnergy (fluid : RestFrameStress) : Real :=
  fluid.density - fluid.pressure

/-- The enthalpy coefficient used by the subsequent fluid equations. -/
def operativeEnergy (fluid : RestFrameStress) : Real :=
  (fluid.density + fluid.pressure) - fluid.pressure

def printedTrace (fluid : RestFrameStress) : Real :=
  -fluid.density + 4 * fluid.pressure

def operativeTrace (fluid : RestFrameStress) : Real :=
  -(fluid.density + fluid.pressure) + 4 * fluid.pressure

theorem printed_radiation_energy_is_not_the_stated_total_density
    (fluid : RestFrameStress) (radiation : fluid.Radiation) :
    fluid.printedEnergy ≠ fluid.density := by
  unfold printedEnergy
  rw [radiation.2]
  linarith [radiation.1]

theorem printed_radiation_stress_is_not_traceless
    (fluid : RestFrameStress) (radiation : fluid.Radiation) :
    fluid.printedTrace ≠ 0 := by
  unfold printedTrace
  rw [radiation.2]
  linarith [radiation.1]

theorem operative_stress_measures_the_total_density
    (fluid : RestFrameStress) : fluid.operativeEnergy = fluid.density := by
  unfold operativeEnergy
  ring

theorem operative_radiation_stress_is_traceless
    (fluid : RestFrameStress) (radiation : fluid.Radiation) :
    fluid.operativeTrace = 0 := by
  unfold operativeTrace
  rw [radiation.2]
  ring

end RestFrameStress

/- The actual constitutive expressions in the two printed fluid equations.
The acoustic calculation differentiates these same functions, with p=rho/3
and W=sqrt(1+U^2), while freezing the metric at a spacetime point. -/
namespace FluidFlux

def energyContent (a density lorentz : Real) : Real := a * density * lorentz
def energyFlux (lapse density velocity : Real) : Real := lapse * density * velocity
def volumeContent (a lorentz : Real) : Real := a * lorentz
def volumeFlux (lapse velocity : Real) : Real := lapse * velocity
def momentumContent (a density pressure lorentz velocity : Real) : Real :=
  a ^ 2 * (density + pressure) * lorentz * velocity
def momentumFlux (lapse a density pressure velocity : Real) : Real :=
  lapse * a * (density + pressure) * velocity ^ 2

end FluidFlux

structure NumericalReport where
  similarityIndex : Real
  exteriorRadialMetric : Real
  exteriorMassRatio : Real
  exteriorScaledDensity : Real
  lapseExponent : Real

def originalReport : NumericalReport where
  similarityIndex := 2297 / 2000
  exteriorRadialMetric := 107 / 100
  exteriorMassRatio := 149 / 2500
  exteriorScaledDensity := 239 / 25000
  lapseExponent := 129 / 1000

/-- Actual geometric mass ratio in G=c=1, not an independent fit label. -/
def massRatioFromMetric (radialMetric : Real) : Real :=
  (1 - (1 / radialMetric) ^ 2) / 2

def lapseExponentFromIndex (index : Real) : Real := 1 - 1 / index

def Within (tolerance actual reported : Real) : Prop :=
  0 ≤ tolerance /\ |actual - reported| ≤ tolerance

theorem rounded_exterior_labels_are_not_an_exact_mass_identity :
    originalReport.exteriorMassRatio ≠
      massRatioFromMetric originalReport.exteriorRadialMetric := by
  norm_num [originalReport, massRatioFromMetric]

theorem rounded_similarity_and_lapse_labels_are_not_exactly_identical :
    lapseExponentFromIndex originalReport.similarityIndex ≠
      originalReport.lapseExponent := by
  norm_num [originalReport, lapseExponentFromIndex]

theorem rounded_lapse_label_agrees_with_the_index_readout_to_one_thousandth :
    Within (1 / 1000) (lapseExponentFromIndex originalReport.similarityIndex)
      originalReport.lapseExponent := by
  norm_num [Within, originalReport, lapseExponentFromIndex]

theorem calibration_with_a_margin_keeps_the_actual_index_above_one
    (index reported tolerance : Real)
    (calibration : Within tolerance index reported)
    (margin : tolerance < reported - 1) : 1 < index := by
  have bounds := abs_le.mp calibration.2
  linarith [bounds.1]

theorem an_index_above_one_has_a_positive_lapse_exponent
    (index : Real) (aboveOne : 1 < index) :
    0 < lapseExponentFromIndex index := by
  have positive : 0 < index := lt_trans zero_lt_one aboveOne
  have inverseSmall : 1 / index < (1 : Real) :=
    (div_lt_one positive).mpr aboveOne
  unfold lapseExponentFromIndex
  linarith

theorem a_calibrated_index_need_not_equal_the_printed_label :
    Within (1 / 500) (23 / 20) originalReport.similarityIndex /\
      (23 / 20 : Real) ≠ originalReport.similarityIndex /\
      lapseExponentFromIndex (23 / 20) = 3 / 23 := by
  norm_num [Within, originalReport, lapseExponentFromIndex]

theorem actual_metric_and_mass_can_satisfy_separate_nonzero_report_budgets :
    Within (1 / 250) (16 / 15) originalReport.exteriorRadialMetric /\
      Within (1 / 1000) (massRatioFromMetric (16 / 15))
        originalReport.exteriorMassRatio /\
      massRatioFromMetric (16 / 15) = 31 / 512 := by
  norm_num [Within, originalReport, massRatioFromMetric]

theorem zero_budgets_cannot_make_both_exterior_labels_exact
    (metric massRatio : Real)
    (metricCalibration : Within 0 metric originalReport.exteriorRadialMetric)
    (massCalibration : Within 0 massRatio originalReport.exteriorMassRatio) :
    massRatio ≠ massRatioFromMetric metric := by
  have metricBounds := abs_le.mp metricCalibration.2
  have massBounds := abs_le.mp massCalibration.2
  have metricExact : metric = originalReport.exteriorRadialMetric := by
    linarith [metricBounds.1, metricBounds.2]
  have massExact : massRatio = originalReport.exteriorMassRatio := by
    linarith [massBounds.1, massBounds.2]
  rw [metricExact, massExact]
  exact rounded_exterior_labels_are_not_an_exact_mass_identity

/-- The author's four profile functions; radialVelocity is the coordinate U^r. -/
structure Profile where
  index : Real
  scale : Real
  radialMetric : Real -> Real
  radialVelocity : Real -> Real
  scaledDensity : Real -> Real
  lapseProfile : Real -> Real

namespace Profile

def ParameterDomain (profile : Profile) : Prop :=
  0 < profile.index /\ 0 < profile.scale

def CollapsePoint (time radius : Real) : Prop := time < 0 /\ 0 < radius

def coordinate (profile : Profile) (time radius : Real) : Real :=
  radius / (profile.scale * (-time) ^ profile.index)

def density (profile : Profile) (time radius : Real) : Real :=
  profile.scaledDensity (profile.coordinate time radius) / (4 * Real.pi * radius ^ 2)

def pressure (profile : Profile) (time radius : Real) : Real :=
  profile.density time radius / 3

def lapse (profile : Profile) (time radius : Real) : Real :=
  profile.index * radius * profile.lapseProfile (profile.coordinate time radius) / time

def orthonormalVelocity (profile : Profile) (coordinate : Real) : Real :=
  profile.radialMetric coordinate * profile.radialVelocity coordinate

def lorentzFactor (profile : Profile) (coordinate : Real) : Real :=
  Real.sqrt (1 + profile.orthonormalVelocity coordinate ^ 2)

def timeMetric (profile : Profile) (time radius : Real) : Real :=
  -(profile.lapse time radius ^ 2)

def radialMetricAt (profile : Profile) (time radius : Real) : Real :=
  profile.radialMetric (profile.coordinate time radius) ^ 2

def angularMetric (_profile : Profile) (_time radius : Real) : Real := radius ^ 2

def Dilation (profile : Profile) (factor time radius : Real) : Real × Real :=
  (factor ^ (1 / profile.index) * time, factor * radius)

def PositiveFields (profile : Profile) : Prop :=
  forall coordinate, 0 < coordinate ->
    0 < profile.radialMetric coordinate /\
      0 < profile.scaledDensity coordinate /\ profile.lapseProfile coordinate < 0

theorem collapse_coordinates_are_positive
    (profile : Profile) (parameters : profile.ParameterDomain)
    (time radius : Real) (point : CollapsePoint time radius) :
    0 < profile.coordinate time radius := by
  have timePositive : 0 < -time := by linarith [point.1]
  exact div_pos point.2 (mul_pos parameters.2 (Real.rpow_pos_of_pos timePositive _))

theorem the_ansatz_uses_the_local_density_profile
    (profile : Profile) (time radius : Real) (positiveRadius : 0 < radius) :
    profile.density time radius * (4 * Real.pi * radius ^ 2) =
      profile.scaledDensity (profile.coordinate time radius) := by
  have denominator : 4 * Real.pi * radius ^ 2 ≠ 0 := by positivity
  exact div_mul_cancel₀ _ denominator

theorem positive_profile_fields_give_positive_density_and_lapse
    (profile : Profile) (parameters : profile.ParameterDomain)
    (fields : profile.PositiveFields) (time radius : Real)
    (point : CollapsePoint time radius) :
    0 < profile.density time radius /\ 0 < profile.lapse time radius := by
  have selected := fields _ (profile.collapse_coordinates_are_positive parameters time radius point)
  have positiveRadius : 0 < radius := point.2
  constructor
  · exact div_pos selected.2.1 (by positivity)
  · have numerator : profile.index * radius *
        profile.lapseProfile (profile.coordinate time radius) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos parameters.1 point.2) selected.2.2
    exact div_pos_of_neg_of_neg numerator point.1

theorem the_profile_lorentz_factor_has_the_actual_velocity_normalization
    (profile : Profile) (coordinate : Real) :
    profile.lorentzFactor coordinate ^ 2 = 1 + profile.orthonormalVelocity coordinate ^ 2 := by
  unfold lorentzFactor
  exact Real.sq_sqrt (by positivity)

theorem dilation_preserves_collapse_points
    (profile : Profile) (factor time radius : Real)
    (positiveFactor : 0 < factor) (point : CollapsePoint time radius) :
    CollapsePoint (profile.Dilation factor time radius).1
      (profile.Dilation factor time radius).2 := by
  exact ⟨mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos positiveFactor _) point.1,
    mul_pos positiveFactor point.2⟩

theorem dilation_preserves_the_similarity_coordinate
    (profile : Profile) (parameters : profile.ParameterDomain)
    (factor time radius : Real) (positiveFactor : 0 < factor)
    (point : CollapsePoint time radius) :
    profile.coordinate (profile.Dilation factor time radius).1
      (profile.Dilation factor time radius).2 = profile.coordinate time radius := by
  have timePositive : 0 < -time := by linarith [point.1]
  have scalePositive : 0 < factor ^ (1 / profile.index) := Real.rpow_pos_of_pos positiveFactor _
  have cancelExponent : (1 / profile.index : Real) * profile.index = 1 := by
    field_simp [parameters.1.ne']
  have power : (-(factor ^ (1 / profile.index) * time)) ^ profile.index =
      factor * (-time) ^ profile.index := by
    have negProduct : -(factor ^ (1 / profile.index) * time) =
        factor ^ (1 / profile.index) * (-time) := by ring
    rw [negProduct, Real.mul_rpow scalePositive.le timePositive.le,
      ← Real.rpow_mul positiveFactor.le, cancelExponent, Real.rpow_one]
  dsimp [coordinate, Dilation]
  rw [power]
  field_simp [positiveFactor.ne', parameters.2.ne',
    (Real.rpow_pos_of_pos timePositive profile.index).ne']

theorem density_has_inverse_square_scaling_weight
    (profile : Profile) (parameters : profile.ParameterDomain)
    (factor time radius : Real) (positiveFactor : 0 < factor)
    (point : CollapsePoint time radius) :
    factor ^ 2 * profile.density (profile.Dilation factor time radius).1
      (profile.Dilation factor time radius).2 = profile.density time radius := by
  unfold density
  rw [profile.dilation_preserves_the_similarity_coordinate parameters factor time radius positiveFactor point]
  dsimp [Dilation]
  field_simp [positiveFactor.ne', point.2.ne', Real.pi_ne_zero]

theorem lapse_times_time_scale_has_length_weight
    (profile : Profile) (parameters : profile.ParameterDomain)
    (factor time radius : Real) (positiveFactor : 0 < factor)
    (point : CollapsePoint time radius) :
    profile.lapse (profile.Dilation factor time radius).1
        (profile.Dilation factor time radius).2 * factor ^ (1 / profile.index) =
      factor * profile.lapse time radius := by
  unfold lapse
  rw [profile.dilation_preserves_the_similarity_coordinate parameters factor time radius positiveFactor point]
  dsimp [Dilation]
  field_simp [point.1.ne, (Real.rpow_pos_of_pos positiveFactor (1 / profile.index)).ne']

/-- Finite pullback form of L_w g=2g; the angular phi coefficient adds sin(theta)^2. -/
def MetricHomothety (profile : Profile) : Prop :=
  forall factor time radius, 0 < factor -> CollapsePoint time radius ->
    let scaled := profile.Dilation factor time radius
    profile.timeMetric scaled.1 scaled.2 * (factor ^ (1 / profile.index)) ^ 2 =
        factor ^ 2 * profile.timeMetric time radius /\
      profile.radialMetricAt scaled.1 scaled.2 * factor ^ 2 =
        factor ^ 2 * profile.radialMetricAt time radius /\
      profile.angularMetric scaled.1 scaled.2 = factor ^ 2 * profile.angularMetric time radius

theorem the_profile_ansatz_derives_metric_homothety
    (profile : Profile) (parameters : profile.ParameterDomain) : profile.MetricHomothety := by
  intro factor time radius positiveFactor point
  have lapseWeight := profile.lapse_times_time_scale_has_length_weight
    parameters factor time radius positiveFactor point
  have coordinate := profile.dilation_preserves_the_similarity_coordinate
    parameters factor time radius positiveFactor point
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [timeMetric]
    calc
      -(profile.lapse (profile.Dilation factor time radius).1
          (profile.Dilation factor time radius).2 ^ 2) * (factor ^ (1 / profile.index)) ^ 2 =
        -(profile.lapse (profile.Dilation factor time radius).1
          (profile.Dilation factor time radius).2 * factor ^ (1 / profile.index)) ^ 2 := by ring
      _ = -(factor * profile.lapse time radius) ^ 2 := by rw [lapseWeight]
      _ = factor ^ 2 * -(profile.lapse time radius ^ 2) := by ring
  · dsimp only [radialMetricAt]
    rw [coordinate]
    ring
  · dsimp [angularMetric, Dilation]
    ring

/-- Future-directed coordinate velocity, with W = alpha U^t as in the PDE paragraph. -/
def timeVelocity (profile : Profile) (time radius : Real) : Real :=
  profile.lorentzFactor (profile.coordinate time radius) / profile.lapse time radius

theorem the_four_velocity_is_unit_timelike
    (profile : Profile) (parameters : profile.ParameterDomain)
    (fields : profile.PositiveFields) (time radius : Real)
    (point : CollapsePoint time radius) :
    profile.timeMetric time radius * profile.timeVelocity time radius ^ 2 +
      profile.radialMetricAt time radius *
        profile.radialVelocity (profile.coordinate time radius) ^ 2 = -1 := by
  have nonzeroLapse := (profile.positive_profile_fields_give_positive_density_and_lapse
    parameters fields time radius point).2.ne'
  have normalization := profile.the_profile_lorentz_factor_has_the_actual_velocity_normalization
    (profile.coordinate time radius)
  dsimp [timeMetric, timeVelocity, radialMetricAt]
  dsimp [orthonormalVelocity] at normalization
  field_simp [nonzeroLapse]
  nlinarith [normalization]

/- Covariant components of the operative enthalpy-form perfect-fluid tensor.
The angular entry is theta-theta; phi-phi adds sin(theta)^2. These formulas
use the actual metric and normalized velocity, not separately assigned data. -/
def stressTT (profile : Profile) (time radius : Real) : Real :=
  profile.lapse time radius ^ 2 *
    ((profile.density time radius + profile.pressure time radius) *
      profile.lorentzFactor (profile.coordinate time radius) ^ 2 -
      profile.pressure time radius)

def stressTR (profile : Profile) (time radius : Real) : Real :=
  -(profile.density time radius + profile.pressure time radius) *
    profile.lorentzFactor (profile.coordinate time radius) *
    profile.orthonormalVelocity (profile.coordinate time radius) *
    profile.radialMetric (profile.coordinate time radius) * profile.lapse time radius

def stressRR (profile : Profile) (time radius : Real) : Real :=
  profile.radialMetric (profile.coordinate time radius) ^ 2 *
    ((profile.density time radius + profile.pressure time radius) *
      profile.orthonormalVelocity (profile.coordinate time radius) ^ 2 +
      profile.pressure time radius)

def stressAngular (profile : Profile) (time radius : Real) : Real :=
  profile.pressure time radius * radius ^ 2

/-- Finite covariant pullback form of L_w T=0 for the source's similarity ansatz. -/
def MatterHomothety (profile : Profile) : Prop :=
  forall factor time radius, 0 < factor -> CollapsePoint time radius ->
    let scaled := profile.Dilation factor time radius
    profile.stressTT scaled.1 scaled.2 * (factor ^ (1 / profile.index)) ^ 2 =
        profile.stressTT time radius /\
      profile.stressTR scaled.1 scaled.2 * factor ^ (1 / profile.index) * factor =
        profile.stressTR time radius /\
      profile.stressRR scaled.1 scaled.2 * factor ^ 2 = profile.stressRR time radius /\
      profile.stressAngular scaled.1 scaled.2 = profile.stressAngular time radius

theorem the_operative_stress_tensor_inherits_similarity
    (profile : Profile) (parameters : profile.ParameterDomain) : profile.MatterHomothety := by
  intro factor time radius positiveFactor point
  have coordinate := profile.dilation_preserves_the_similarity_coordinate
    parameters factor time radius positiveFactor point
  have densityWeight := profile.density_has_inverse_square_scaling_weight
    parameters factor time radius positiveFactor point
  have lapseWeight := profile.lapse_times_time_scale_has_length_weight
    parameters factor time radius positiveFactor point
  have scaledDensity : profile.density (profile.Dilation factor time radius).1
      (profile.Dilation factor time radius).2 = profile.density time radius / factor ^ 2 := by
    apply (eq_div_iff (pow_ne_zero _ positiveFactor.ne')).mpr
    simpa only [mul_comm] using densityWeight
  have timeScaleNonzero := (Real.rpow_pos_of_pos positiveFactor (1 / profile.index)).ne'
  have scaledLapse : profile.lapse (profile.Dilation factor time radius).1
      (profile.Dilation factor time radius).2 =
        factor * profile.lapse time radius / factor ^ (1 / profile.index) :=
    (eq_div_iff timeScaleNonzero).mpr lapseWeight
  dsimp only [stressTT, stressTR, stressRR, stressAngular, pressure]
  rw [coordinate, scaledDensity, scaledLapse]
  dsimp only [Dilation]
  constructor
  · field_simp [positiveFactor.ne', timeScaleNonzero]
  constructor
  · field_simp [positiveFactor.ne', timeScaleNonzero]
  constructor
  · field_simp [positiveFactor.ne']
  · field_simp [positiveFactor.ne']

/-- Necessary exterior readouts, not a definition of full asymptotic flatness. -/
def ExteriorTail (profile : Profile) (radialMetric scaledDensity : Real) : Prop :=
  Tendsto profile.radialMetric atTop (nhds radialMetric) /\
    Tendsto profile.scaledDensity atTop (nhds scaledDensity)

def RadialMetricApproachesUnity (profile : Profile) : Prop :=
  Tendsto profile.radialMetric atTop (nhds 1)

theorem a_nonunit_exterior_tail_rejects_the_flat_radial_metric_condition
    (profile : Profile) (radialMetric scaledDensity : Real)
    (tail : profile.ExteriorTail radialMetric scaledDensity)
    (nonunit : radialMetric ≠ 1) : ¬ profile.RadialMetricApproachesUnity := by
  intro flat
  exact nonunit (tendsto_nhds_unique tail.1 flat)

theorem a_calibrated_exterior_metric_rejects_asymptotic_flatness
    (profile : Profile) (radialMetric scaledDensity tolerance : Real)
    (tail : profile.ExteriorTail radialMetric scaledDensity)
    (calibration : Within tolerance radialMetric originalReport.exteriorRadialMetric)
    (margin : tolerance < originalReport.exteriorRadialMetric - 1)
    (asymptoticallyFlat : Prop)
    (necessaryRadialCondition : asymptoticallyFlat -> profile.RadialMetricApproachesUnity) :
    ¬ asymptoticallyFlat := by
  have greater := calibration_with_a_margin_keeps_the_actual_index_above_one
    radialMetric originalReport.exteriorRadialMetric tolerance calibration margin
  intro flat
  exact profile.a_nonunit_exterior_tail_rejects_the_flat_radial_metric_condition
    radialMetric scaledDensity tail (ne_of_gt greater) (necessaryRadialCondition flat)

/-- The mass ratio is calculated from a, as in the mass-function paragraph. -/
def massRatio (profile : Profile) (coordinate : Real) : Real :=
  massRatioFromMetric (profile.radialMetric coordinate)

theorem the_exterior_mass_ratio_is_fixed_by_the_actual_metric_tail
    (profile : Profile) (radialMetric scaledDensity : Real)
    (tail : profile.ExteriorTail radialMetric scaledDensity)
    (nonzeroMetric : radialMetric ≠ 0) :
    Tendsto profile.massRatio atTop (nhds (massRatioFromMetric radialMetric)) := by
  exact (tendsto_const_nhds.sub ((tendsto_const_nhds.div tail.1 nonzeroMetric).pow 2)).div_const 2

def radialField (profile : Profile) (time radius : Real) : Real :=
  profile.radialMetric (profile.coordinate time radius)

def velocityField (profile : Profile) (time radius : Real) : Real :=
  profile.orthonormalVelocity (profile.coordinate time radius)

def lorentzField (profile : Profile) (time radius : Real) : Real :=
  profile.lorentzFactor (profile.coordinate time radius)

/-- Regularity is required separately: Lean's total derivative is not evidence of smoothness. -/
def SmoothInterior (profile : Profile) : Prop :=
  ContDiffOn Real 1 (fun point : Real × Real => profile.radialField point.1 point.2)
      {point | CollapsePoint point.1 point.2} /\
    ContDiffOn Real 1 (fun point : Real × Real => profile.density point.1 point.2)
      {point | CollapsePoint point.1 point.2} /\
    ContDiffOn Real 1 (fun point : Real × Real => profile.lapse point.1 point.2)
      {point | CollapsePoint point.1 point.2} /\
    ContDiffOn Real 1 (fun point : Real × Real => profile.velocityField point.1 point.2)
      {point | CollapsePoint point.1 point.2}

/-- First fluid equation in the paragraph defining W and U, with p=rho/3. -/
def EnergyEquationAt (profile : Profile) (time radius : Real) : Prop :=
  deriv (fun t => FluidFlux.energyContent (profile.radialField t radius)
      (profile.density t radius) (profile.lorentzField t radius)) time +
    deriv (fun r => r ^ 2 * FluidFlux.energyFlux (profile.lapse time r)
      (profile.density time r) (profile.velocityField time r)) radius / radius ^ 2 +
    profile.pressure time radius *
      (deriv (fun t => FluidFlux.volumeContent (profile.radialField t radius)
          (profile.lorentzField t radius)) time +
        deriv (fun r => r ^ 2 * FluidFlux.volumeFlux (profile.lapse time r) (profile.velocityField time r))
          radius / radius ^ 2) = 0

/-- Second printed fluid equation. Neither it nor its ODE reduction is assumed by the ansatz. -/
def MomentumEquationAt (profile : Profile) (time radius : Real) : Prop :=
  deriv (fun t => FluidFlux.momentumContent (profile.radialField t radius)
      (profile.density t radius) (profile.pressure t radius)
      (profile.lorentzField t radius) (profile.velocityField t radius)) time +
    deriv (fun r => r ^ 2 * FluidFlux.momentumFlux (profile.lapse time r) (profile.radialField time r)
      (profile.density time r) (profile.pressure time r) (profile.velocityField time r)) radius / radius ^ 2 +
    profile.lapse time radius * profile.radialField time radius *
      (profile.density time radius + profile.pressure time radius) *
      (profile.lorentzField time radius ^ 2 *
          deriv (profile.lapse time) radius / profile.lapse time radius -
        profile.velocityField time radius ^ 2 *
          deriv (profile.radialField time) radius / profile.radialField time radius) +
    profile.lapse time radius * profile.radialField time radius *
      deriv (profile.pressure time) radius = 0

/-- Printed equation labelled hamcon, specialized to gamma=4/3. -/
def RadialEinsteinConstraintAt (profile : Profile) (time radius : Real) : Prop :=
  deriv (profile.radialField time) radius / profile.radialField time radius +
    (profile.radialField time radius ^ 2 - 1) / (2 * radius) =
      4 * Real.pi * radius * profile.radialField time radius ^ 2 *
        profile.density time radius * ((4 / 3 : Real) * profile.lorentzField time radius ^ 2 -
          4 / 3 + 1)

/-- Printed equation labelled lapseeq, with the same lapse and matter fields. -/
def LapseEinsteinConstraintAt (profile : Profile) (time radius : Real) : Prop :=
  deriv (profile.lapse time) radius / profile.lapse time radius -
    (profile.radialField time radius ^ 2 - 1) / (2 * radius) =
      4 * Real.pi * radius * profile.radialField time radius ^ 2 *
        profile.density time radius * ((4 / 3 : Real) * profile.velocityField time radius ^ 2 +
          4 / 3 - 1)

def RadiationFieldEquations (profile : Profile) : Prop :=
  profile.SmoothInterior /\
    forall time radius, CollapsePoint time radius ->
      profile.EnergyEquationAt time radius /\ profile.MomentumEquationAt time radius /\
        profile.RadialEinsteinConstraintAt time radius /\
        profile.LapseEinsteinConstraintAt time radius

/-- Necessary center limits reconstructed from finite density/lapse and a regular center.
They do not replace full smooth extendibility through r=0. -/
def CenterLimits (profile : Profile) (densityCoefficient lapseCoefficient : Real) : Prop :=
  0 < densityCoefficient /\ lapseCoefficient < 0 /\
    Tendsto profile.radialMetric (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) /\
    Tendsto profile.radialVelocity (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) /\
    Tendsto (fun coordinate => profile.scaledDensity coordinate / coordinate ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds densityCoefficient) /\
    Tendsto (fun coordinate => coordinate * profile.lapseProfile coordinate)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds lapseCoefficient)

/-- Actual continuity and differentiability across xi=1, not an assigned zero residual.
The sonic characteristic and regular solution of the reduced equations remain additional inputs. -/
def SmoothAtSonicCoordinate (profile : Profile) : Prop :=
  ContDiffAt Real 1 profile.radialMetric 1 /\
    ContDiffAt Real 1 profile.radialVelocity 1 /\
    ContDiffAt Real 1 profile.scaledDensity 1 /\
    ContDiffAt Real 1 profile.lapseProfile 1

def radiationSoundSpeed : Real := Real.sqrt (1 / 3)

def threeVelocity (profile : Profile) (coordinate : Real) : Real :=
  profile.orthonormalVelocity coordinate / profile.lorentzFactor coordinate

theorem the_radiation_sound_speed_is_positive_and_subluminal :
    0 < radiationSoundSpeed /\ radiationSoundSpeed < 1 := by
  have positive : 0 < radiationSoundSpeed := by
    exact Real.sqrt_pos.2 (by norm_num)
  have squared : radiationSoundSpeed ^ 2 = (1 / 3 : Real) :=
    Real.sq_sqrt (by norm_num)
  exact ⟨positive, by nlinarith⟩

theorem the_normalized_fluid_three_velocity_is_subluminal
    (profile : Profile) (coordinate : Real) :
    -1 < profile.threeVelocity coordinate /\ profile.threeVelocity coordinate < 1 := by
  have positive : 0 < profile.lorentzFactor coordinate := by
    apply Real.sqrt_pos.2
    positivity
  have normalization :=
    profile.the_profile_lorentz_factor_has_the_actual_velocity_normalization coordinate
  dsimp only [threeVelocity]
  constructor
  · apply (lt_div_iff₀ positive).mpr
    nlinarith [sq_nonneg (profile.lorentzFactor coordinate + profile.orthonormalVelocity coordinate)]
  · apply (div_lt_iff₀ positive).mpr
    nlinarith [sq_nonneg (profile.lorentzFactor coordinate - profile.orthonormalVelocity coordinate)]

theorem the_ingoing_acoustic_velocity_denominator_is_positive
    (profile : Profile) (coordinate : Real) :
    0 < 1 - profile.threeVelocity coordinate * radiationSoundSpeed := by
  have speed := the_radiation_sound_speed_is_positive_and_subluminal
  have velocity := profile.the_normalized_fluid_three_velocity_is_subluminal coordinate
  have product := mul_pos (sub_pos.mpr velocity.2) speed.1
  nlinarith [speed.2]

/-- Reconstructed local-frame acoustic speed addition, not an equation printed in the Letter.
AcousticCharacteristics derives its identification with the printed fluid flux principal block. -/
def ingoingAcousticVelocity (profile : Profile) (time radius : Real) : Real :=
  profile.lapse time radius / profile.radialField time radius *
    (profile.threeVelocity (profile.coordinate time radius) - radiationSoundSpeed) /
      (1 - profile.threeVelocity (profile.coordinate time radius) * radiationSoundSpeed)

/-- Actual alignment of the ingoing acoustic speed with the xi=1 similarity surface. -/
def SonicAtOne (profile : Profile) : Prop :=
  profile.lapseProfile 1 * (profile.threeVelocity 1 - radiationSoundSpeed) =
    profile.radialMetric 1 * (1 - profile.threeVelocity 1 * radiationSoundSpeed)

theorem the_sonic_condition_matches_the_similarity_surface_velocity
    (profile : Profile) (fields : profile.PositiveFields) (sonic : profile.SonicAtOne)
    (time radius : Real) (point : CollapsePoint time radius)
    (selectedCoordinate : profile.coordinate time radius = 1) :
    profile.ingoingAcousticVelocity time radius = profile.index * radius / time := by
  have radialNonzero : profile.radialMetric 1 ≠ 0 := (fields 1 (by norm_num)).1.ne'
  have denominator := (profile.the_ingoing_acoustic_velocity_denominator_is_positive 1).ne'
  dsimp only [ingoingAcousticVelocity, radialField, lapse]
  rw [selectedCoordinate]
  calc
    profile.index * radius * profile.lapseProfile 1 / time / profile.radialMetric 1 *
        (profile.threeVelocity 1 - radiationSoundSpeed) /
        (1 - profile.threeVelocity 1 * radiationSoundSpeed) =
      profile.index * radius / time *
        (profile.lapseProfile 1 * (profile.threeVelocity 1 - radiationSoundSpeed) /
          (profile.radialMetric 1 * (1 - profile.threeVelocity 1 * radiationSoundSpeed))) := by
            field_simp [point.1.ne, radialNonzero, denominator]
    _ = profile.index * radius / time := by
      rw [sonic]
      field_simp [radialNonzero, denominator]

/-- A kinematic radiation profile, deliberately not an Einstein-fluid solution. -/
def homotheticNonSolution : Profile where
  index := 1
  scale := 1
  radialMetric := fun _ => 1
  radialVelocity := fun _ => 0
  scaledDensity := fun _ => 1
  lapseProfile := fun _ => -1

theorem exact_metric_and_matter_similarity_does_not_solve_the_field_equations :
    homotheticNonSolution.ParameterDomain /\
      homotheticNonSolution.PositiveFields /\
      homotheticNonSolution.MetricHomothety /\
      homotheticNonSolution.MatterHomothety /\
      ¬ homotheticNonSolution.RadiationFieldEquations := by
  have parameters : homotheticNonSolution.ParameterDomain := by
    norm_num [ParameterDomain, homotheticNonSolution]
  refine ⟨parameters, ?_, the_profile_ansatz_derives_metric_homothety _ parameters,
    the_operative_stress_tensor_inherits_similarity _ parameters, ?_⟩
  · intro coordinate positive
    norm_num [homotheticNonSolution]
  · intro equations
    have constraint := (equations.2 (-1) 1 (by norm_num [CollapsePoint])).2.2.1
    have derivative : deriv (homotheticNonSolution.radialField (-1)) 1 = 0 := by
      change deriv (fun _ : Real => 1) 1 = 0
      simp
    dsimp only [RadialEinsteinConstraintAt] at constraint
    rw [derivative] at constraint
    norm_num [RadialEinsteinConstraintAt, radialField, density, lorentzField,
      lorentzFactor, orthonormalVelocity, homotheticNonSolution, Real.pi_ne_zero] at constraint

theorem smooth_profiles_at_coordinate_one_do_not_make_it_an_acoustic_sonic_point :
    homotheticNonSolution.SmoothAtSonicCoordinate /\ ¬ homotheticNonSolution.SonicAtOne := by
  constructor
  · exact ⟨contDiffAt_const, contDiffAt_const, contDiffAt_const, contDiffAt_const⟩
  · intro sonic
    have subluminal := the_radiation_sound_speed_is_positive_and_subluminal.2
    norm_num [SonicAtOne, threeVelocity, orthonormalVelocity, lorentzFactor,
      homotheticNonSolution] at sonic
    linarith

end Profile

end
end PhysicsLogic.Papers.EvansColeman1994.Similarity
