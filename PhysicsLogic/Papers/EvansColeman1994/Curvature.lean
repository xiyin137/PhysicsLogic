import PhysicsLogic.Framework.MetricConnectionCurvature
import PhysicsLogic.Papers.EvansColeman1994.SingularityFields

/-!
# Evans-Coleman Curvature Of The Actual Metric

Original gr-qc/9402041v1, the line element and the curvature paragraph.
We use Cartesian spatial coordinates on the punctured interior, as in the
paper-local regular-center reconstruction. The first and second derivatives
below are derivatives of the metric functions, not independent supplied data.
Both Ricci indices are raised with the inverse metric.

C2 regularity and coherent metric jets are explicit geometric calculation
conditions. The radiation identity is a separate pointwise calculation input,
not inferred from the ansatz or from a density limit. Central scalar values
are radial limits at the inverse proper clock; polar formulas are never
evaluated at the singular center.
-/

set_option autoImplicit false
namespace PhysicsLogic.Papers.EvansColeman1994.Curvature
noncomputable section
open Filter Topology
open Singularity (positiveApproach radiationRicciCoefficient)
open PhysicsLogic.Framework.FiniteMetricGeometry

abbrev Point := CoordinateIndex -> Real

def radius (point : Point) : Real :=
  Regularity.arealRadius (fun index => point index.succ)

def PhysicalPoint (point : Point) : Prop := point 0 < 0 /\ 0 < radius point

def axisPoint (time radial : Real) : Point := ![time, radial, 0, 0]

/-- The spatial part is delta_ij + (a^2-1) x_i x_j/r^2.
Index zero is time, with signature (-,+,+,+). -/
def metric (profile : Similarity.Profile) (point : Point) : MetricComponents Real :=
  fun first second =>
    if first = 0 then
      if second = 0 then -(profile.lapse (point 0) (radius point)) ^ 2 else 0
    else if second = 0 then 0
    else (if first = second then 1 else 0) +
      (profile.radialField (point 0) (radius point) ^ 2 - 1) /
        radius point ^ 2 * point first * point second

def inverseMetric (profile : Similarity.Profile) (point : Point) : MetricComponents Real :=
  fun first second =>
    if first = 0 then
      if second = 0 then -1 / (profile.lapse (point 0) (radius point)) ^ 2 else 0
    else if second = 0 then 0
    else (if first = second then 1 else 0) +
      (1 / profile.radialField (point 0) (radius point) ^ 2 - 1) /
        radius point ^ 2 * point first * point second

def coordinateDerivative (field : Point -> Real) (direction : CoordinateIndex) (point : Point) : Real :=
  fderiv Real field point (Pi.single direction 1)

def metricJet (profile : Similarity.Profile) (point : Point) : MetricTwoJet Real where
  metric := metric profile point
  inverseMetric := inverseMetric profile point
  firstDerivative := fun direction first second =>
    coordinateDerivative (fun position => metric profile position first second) direction point
  secondDerivative := fun firstDirection secondDirection first second =>
    coordinateDerivative (coordinateDerivative (fun position => metric profile position first second) secondDirection)
      firstDirection point

/-- C2 is the same disclosed reconstruction convention used for regularity.
Coherence exposes the actual inverse and mixed-derivative conditions. -/
def InteriorGeometryRegular (profile : Similarity.Profile) : Prop :=
  ∀ point, PhysicalPoint point ->
    0 < profile.lapse (point 0) (radius point) /\
    0 < profile.radialField (point 0) (radius point) /\
    (∀ first second, ContDiffAt Real 2
      (fun position => metric profile position first second) point) /\
    (metricJet profile point).Coherent

def ricciSquare (profile : Similarity.Profile) (time radial : Real) : Real :=
  (metricJet profile (axisPoint time radial)).ricciSquare

/-- This is the geometric radiation-fluid calculation, not a claim about
a freely chosen scalar readout. It is not supplied by homothety alone. -/
def RadiationIdentity (profile : Similarity.Profile) : Prop :=
  ∀ time radial, time < 0 -> 0 < radial ->
    ricciSquare profile time radial =
      radiationRicciCoefficient * profile.density time radial ^ 2

def ReadoutMatches (readout : Singularity.Readout) (profile : Similarity.Profile)
    (clock : SingularityFields.CentralClock) : Prop :=
  ∀ᶠ properTime in positiveApproach,
    Tendsto (fun radial => ricciSquare profile (-clock.coordinateTime properTime) radial)
      positiveApproach (nhds (readout.ricciSquare properTime))

theorem geometric_radiation_identity_passes_to_the_bound_central_readout
    (readout : Singularity.Readout) (profile : Similarity.Profile)
    (trace : SingularityFields.CentralTrace) (clock : SingularityFields.CentralClock)
    (traceMatches : trace.MatchesProfile profile)
    (proper : clock.IsProperFor trace)
    (densityMatches : SingularityFields.DensityMatches readout trace clock)
    (curvatureMatches : ReadoutMatches readout profile clock)
    (identity : RadiationIdentity profile) : readout.RadiationCurvatureIdentity := by
  have coordinatePositive : ∀ᶠ properTime in positiveApproach, 0 < clock.coordinateTime properTime :=
    proper.1.eventually self_mem_nhdsWithin
  filter_upwards [coordinatePositive, densityMatches, curvatureMatches]
    with properTime positive densityEquality curvatureLimit
  have densityLimit := ((traceMatches (clock.coordinateTime properTime) positive).1.pow 2)
    |>.const_mul radiationRicciCoefficient
  have geometricLimit : Tendsto
      (fun radial => ricciSquare profile (-clock.coordinateTime properTime) radial)
      positiveApproach
      (nhds (radiationRicciCoefficient * trace.density (clock.coordinateTime properTime) ^ 2)) := by
    apply densityLimit.congr'
    filter_upwards [self_mem_nhdsWithin] with radial positiveRadius
    exact (identity _ radial (neg_neg_of_pos positive) positiveRadius).symm
  rw [densityEquality]
  exact tendsto_nhds_unique curvatureLimit geometricLimit

theorem matched_central_curvature_is_unique
    (first second : Singularity.Readout) (profile : Similarity.Profile)
    (clock : SingularityFields.CentralClock)
    (firstMatches : ReadoutMatches first profile clock)
    (secondMatches : ReadoutMatches second profile clock) :
    ∀ᶠ properTime in positiveApproach,
      first.ricciSquare properTime = second.ricciSquare properTime := by
  filter_upwards [firstMatches, secondMatches] with properTime firstLimit secondLimit
  exact tendsto_nhds_unique firstLimit secondLimit

def flatMetric : MetricComponents Real :=
  fun first second => if first = second then (if first = 0 then -1 else 1) else 0

theorem physical_points_form_a_neighborhood (point : Point) (physical : PhysicalPoint point) :
    ∀ᶠ position in nhds point, PhysicalPoint position := by
  have radialContinuous : Continuous radius := by
    unfold radius Regularity.arealRadius
    fun_prop
  exact ((continuous_apply 0).continuousAt.eventually
    (eventually_lt_nhds physical.1)).and
      (radialContinuous.continuousAt.eventually (eventually_gt_nhds physical.2))

theorem flat_profile_metric_is_locally_constant
    (shape : Real -> Real) (point : Point) (physical : PhysicalPoint point) :
    ∀ᶠ position in nhds point,
      metric (Regularity.flatKinematicProfile shape) position = flatMetric /\
      inverseMetric (Regularity.flatKinematicProfile shape) position = flatMetric := by
  filter_upwards [physical_points_form_a_neighborhood point physical] with position h
  have lapse := Regularity.flat_kinematic_profile_has_unit_lapse shape (position 0) (radius position) h
  have radialUnit : (Regularity.flatKinematicProfile shape).radialField (position 0) (radius position) = 1 := rfl
  constructor
  all_goals
    funext first second
    simp only [metric, inverseMetric, lapse, radialUnit, flatMetric]
    split_ifs <;> simp_all

theorem flat_profile_metric_derivatives_vanish
    (shape : Real -> Real) (point : Point) (physical : PhysicalPoint point) :
    (∀ direction first second,
      (metricJet (Regularity.flatKinematicProfile shape) point).firstDerivative
        direction first second = 0) /\
    (∀ firstDirection secondDirection first second,
      (metricJet (Regularity.flatKinematicProfile shape) point).secondDerivative
        firstDirection secondDirection first second = 0) := by
  have localMetric := flat_profile_metric_is_locally_constant shape point physical
  have firstZero : ∀ direction first second,
      coordinateDerivative (fun position => metric (Regularity.flatKinematicProfile shape) position first second)
        direction =ᶠ[nhds point] fun _ => 0 := by
    intro direction first second
    have component : (fun position =>
        metric (Regularity.flatKinematicProfile shape) position first second) =ᶠ[nhds point]
        (fun _ => flatMetric first second) :=
      localMetric.mono fun position h => congrFun (congrFun h.1 first) second
    filter_upwards [component.fderiv (𝕜 := Real)] with position h
    simp [coordinateDerivative, h]
  constructor
  · intro direction first second
    exact (firstZero direction first second).eq_of_nhds
  · intro firstDirection secondDirection first second
    have derivative := (firstZero secondDirection first second).fderiv_eq (𝕜 := Real)
    simp only [metricJet]
    change coordinateDerivative _ firstDirection point = 0
    simp only [coordinateDerivative, derivative, fderiv_const_apply, ContinuousLinearMap.zero_apply]

theorem zero_metric_derivatives_give_zero_ricci_square
    (jet : MetricTwoJet Real)
    (firstZero : ∀ direction first second, jet.firstDerivative direction first second = 0)
    (secondZero : ∀ d e first second, jet.secondDerivative d e first second = 0) :
    jet.ricciSquare = 0 := by
  simp [MetricTwoJet.ricciSquare, MetricTwoJet.modernRicci, MetricTwoJet.riemann,
    MetricTwoJet.christoffelDerivative, MetricTwoJet.christoffel,
    MetricTwoJet.inverseDerivative, firstZero, secondZero, coordinateSum]

theorem axis_radius (time radial : Real) (positive : 0 < radial) :
    radius (axisPoint time radial) = radial := by
  simp [radius, Regularity.arealRadius, axisPoint, Fin.sum_univ_succ, Real.sqrt_sq positive.le]

theorem flat_profile_has_zero_geometric_curvature
    (shape : Real -> Real) (time radial : Real) (negativeTime : time < 0) (positiveRadius : 0 < radial) :
    ricciSquare (Regularity.flatKinematicProfile shape) time radial = 0 := by
  apply zero_metric_derivatives_give_zero_ricci_square
  all_goals
    have physical : PhysicalPoint (axisPoint time radial) := by
      refine ⟨negativeTime, ?_⟩
      rw [axis_radius time radial positiveRadius]
      exact positiveRadius
    have derivatives := flat_profile_metric_derivatives_vanish shape (axisPoint time radial) physical
  · exact derivatives.1
  · exact derivatives.2

theorem flat_profile_has_regular_geometry (shape : Real -> Real) :
    InteriorGeometryRegular (Regularity.flatKinematicProfile shape) := by
  intro point physical
  have lapse := Regularity.flat_kinematic_profile_has_unit_lapse shape (point 0) (radius point) physical
  have localMetric := flat_profile_metric_is_locally_constant shape point physical
  have values := localMetric.self_of_nhds
  have derivatives := flat_profile_metric_derivatives_vanish shape point physical
  refine ⟨by rw [lapse]; norm_num, by norm_num [Similarity.Profile.radialField, Regularity.flatKinematicProfile], ?_, ?_⟩
  · intro first second
    apply contDiffAt_const.congr_of_eventuallyEq
    exact localMetric.mono fun position h => congrFun (congrFun h.1 first) second
  · dsimp only [MetricTwoJet.Coherent]
    change (∀ a b, metric _ point a b = metric _ point b a) /\
      (∀ a b, inverseMetric _ point a b = inverseMetric _ point b a) /\
      (∀ a b, coordinateSum (fun c => metric _ point a c * inverseMetric _ point c b) = kronecker a b) /\ _
    rw [values.1, values.2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      fin_cases a <;> fin_cases b <;> norm_num [flatMetric]
    · intro a b
      fin_cases a <;> fin_cases b <;> norm_num [flatMetric]
    · intro a b
      fin_cases a <;> fin_cases b <;> norm_num [coordinateSum, flatMetric, kronecker, Fin.ext_iff] <;> rfl
    · intro d a b
      rw [derivatives.1, derivatives.1]
    · intro d e a b
      rw [derivatives.2, derivatives.2]
    · intro d e a b
      rw [derivatives.2, derivatives.2]

def flatTrace : SingularityFields.CentralTrace where
  density := fun time => 1 / (4 * Real.pi * time ^ 2)
  lapse := fun _ => 1

def flatReadout : Singularity.Readout where
  centralDensity := flatTrace.density
  ricciSquare := fun _ => 0
  boundaryLapse := fun _ => 1
  similarityIndex := 1

def unboundCurvatureReadout : Singularity.Readout :=
  { flatReadout with ricciSquare := fun time =>
      radiationRicciCoefficient * flatReadout.centralDensity time ^ 2 }

theorem flat_trace_matches_the_center_regular_profile :
    flatTrace.MatchesProfile Regularity.centerRegularProfile := by
  intro time positiveTime
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with radial positiveRadius
    rw [Regularity.center_profile_density_is_regular_before_the_critical_time (-time) radial
      ⟨neg_neg_of_pos positiveTime, positiveRadius⟩]
    simp [flatTrace]
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with radial positiveRadius
    exact (Regularity.flat_kinematic_profile_has_unit_lapse _
      (-time) radial ⟨neg_neg_of_pos positiveTime, positiveRadius⟩).symm

theorem the_identity_clock_is_proper_for_the_flat_trace :
    SingularityFields.identityClock.IsProperFor flatTrace := by
  refine ⟨tendsto_id, tendsto_id, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun time =>
      ⟨by norm_num [flatTrace], hasDerivAt_id time, rfl⟩
  · exact Filter.Eventually.of_forall fun _ => rfl

theorem flat_readout_matches_geometric_curvature :
    ReadoutMatches flatReadout Regularity.centerRegularProfile SingularityFields.identityClock := by
  filter_upwards [self_mem_nhdsWithin] with time positiveTime
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with radial positiveRadius
  exact (flat_profile_has_zero_geometric_curvature _ (-time) radial
    (neg_neg_of_pos positiveTime) positiveRadius).symm

theorem the_unbound_readout_has_the_same_density_scaling_and_radiation_formula :
    SingularityFields.DensityMatches unboundCurvatureReadout flatTrace SingularityFields.identityClock /\
    unboundCurvatureReadout.DensityScaling (1 / (4 * Real.pi)) /\
    unboundCurvatureReadout.RadiationCurvatureIdentity /\
    unboundCurvatureReadout.CurvatureDiverges := by
  have scaling : unboundCurvatureReadout.DensityScaling (1 / (4 * Real.pi)) := by
    refine ⟨by positivity, ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with time positiveTime
    change 0 < time at positiveTime
    dsimp [unboundCurvatureReadout, flatReadout, flatTrace]
    field_simp [positiveTime.ne', Real.pi_ne_zero]
  have identity : unboundCurvatureReadout.RadiationCurvatureIdentity :=
    Filter.Eventually.of_forall fun _ => rfl
  exact ⟨Filter.Eventually.of_forall fun _ => rfl, scaling, identity,
    unboundCurvatureReadout.density_scaling_and_the_curvature_identity_force_divergence
      _ scaling identity⟩

theorem a_divergent_radiation_readout_need_not_be_the_geometric_curvature :
    InteriorGeometryRegular Regularity.centerRegularProfile /\
    flatTrace.MatchesProfile Regularity.centerRegularProfile /\
    SingularityFields.identityClock.IsProperFor flatTrace /\
    ReadoutMatches flatReadout Regularity.centerRegularProfile SingularityFields.identityClock /\
    unboundCurvatureReadout.CurvatureDiverges /\
    ¬ ReadoutMatches unboundCurvatureReadout Regularity.centerRegularProfile SingularityFields.identityClock := by
  refine ⟨flat_profile_has_regular_geometry _, flat_trace_matches_the_center_regular_profile,
    the_identity_clock_is_proper_for_the_flat_trace, flat_readout_matches_geometric_curvature,
    the_unbound_readout_has_the_same_density_scaling_and_radiation_formula.2.2.2, ?_⟩
  intro matched
  have equal := matched_central_curvature_is_unique unboundCurvatureReadout flatReadout
    Regularity.centerRegularProfile SingularityFields.identityClock matched flat_readout_matches_geometric_curvature
  obtain ⟨time, equality, positiveTime⟩ := (equal.and self_mem_nhdsWithin).exists
  have densityPositive : 0 < flatReadout.centralDensity time := by
    change 0 < time at positiveTime
    dsimp [flatReadout, flatTrace]
    positivity
  have positive := mul_pos Singularity.radiation_ricci_coefficient_is_positive (sq_pos_of_pos densityPositive)
  change radiationRicciCoefficient * flatReadout.centralDensity time ^ 2 = 0 at equality
  linarith

theorem radiation_matter_without_the_field_equations_does_not_give_the_geometric_identity :
    InteriorGeometryRegular Regularity.centerRegularProfile /\
    (∀ time radial, Regularity.centerRegularProfile.pressure time radial =
      Regularity.centerRegularProfile.density time radial / 3) /\
    ¬ RadiationIdentity Regularity.centerRegularProfile := by
  refine ⟨flat_profile_has_regular_geometry _, fun _ _ => rfl, ?_⟩
  intro identity
  have equality := identity (-1) 1 (by norm_num) (by norm_num)
  have flat : ricciSquare Regularity.centerRegularProfile (-1) 1 = 0 :=
    flat_profile_has_zero_geometric_curvature (fun coordinate => coordinate ^ 2)
      (-1) 1 (by norm_num) (by norm_num)
  rw [flat] at equality
  have density : 0 < Regularity.centerRegularProfile.density (-1) 1 := by
    rw [Regularity.center_profile_density_is_regular_before_the_critical_time
      (-1) 1 (by norm_num [Similarity.Profile.CollapsePoint])]
    positivity
  have positive := mul_pos Singularity.radiation_ricci_coefficient_is_positive (sq_pos_of_pos density)
  linarith

end
end PhysicsLogic.Papers.EvansColeman1994.Curvature
