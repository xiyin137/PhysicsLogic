import PhysicsLogic.Papers.EvansColeman1994.Regularity

set_option autoImplicit false

namespace PhysicsLogic.Papers.EvansColeman1994.Construction

noncomputable section
open Filter Topology

/-- Reconstructed from the printed radiation-fluid PDEs, with U=a U^r and
W=sqrt(1+U^2). Primes below are actual derivatives in xi. -/
def ReducedEnergyAt (p : Similarity.Profile) (x : Real) : Prop :=
  -x * deriv (fun y => p.radialMetric y * p.scaledDensity y * p.lorentzFactor y) x +
    p.lapseProfile x * p.scaledDensity x * p.orthonormalVelocity x +
    x * deriv (fun y => p.lapseProfile y * p.scaledDensity y * p.orthonormalVelocity y) x +
    p.scaledDensity x / 3 *
      (-x * deriv (fun y => p.radialMetric y * p.lorentzFactor y) x +
        3 * p.lapseProfile x * p.orthonormalVelocity x +
        x * deriv (fun y => p.lapseProfile y * p.orthonormalVelocity y) x) = 0

def ReducedMomentumAt (p : Similarity.Profile) (x : Real) : Prop :=
  -(4 / 3 : Real) * x * deriv (fun y => p.radialMetric y ^ 2 *
      p.scaledDensity y * p.lorentzFactor y * p.orthonormalVelocity y) x +
    (4 / 3 : Real) *
      (p.lapseProfile x * p.radialMetric x * p.scaledDensity x * p.orthonormalVelocity x ^ 2 +
        x * deriv (fun y => p.lapseProfile y * p.radialMetric y * p.scaledDensity y *
          p.orthonormalVelocity y ^ 2) x) +
    (4 / 3 : Real) *
      (p.radialMetric x * p.scaledDensity x * p.lorentzFactor x ^ 2 *
          (p.lapseProfile x + x * deriv p.lapseProfile x) -
        p.lapseProfile x * p.scaledDensity x * p.orthonormalVelocity x ^ 2 *
          x * deriv p.radialMetric x) +
    p.lapseProfile x * p.radialMetric x / 3 *
      (x * deriv p.scaledDensity x - 2 * p.scaledDensity x) = 0

def ReducedRadialAt (p : Similarity.Profile) (x : Real) : Prop :=
  x * deriv p.radialMetric x / p.radialMetric x +
    (p.radialMetric x ^ 2 - 1) / 2 =
      p.radialMetric x ^ 2 * p.scaledDensity x *
        ((4 / 3 : Real) * p.lorentzFactor x ^ 2 - 4 / 3 + 1)

def ReducedLapseAt (p : Similarity.Profile) (x : Real) : Prop :=
  1 + x * deriv p.lapseProfile x / p.lapseProfile x -
    (p.radialMetric x ^ 2 - 1) / 2 =
      p.radialMetric x ^ 2 * p.scaledDensity x *
        ((4 / 3 : Real) * p.orthonormalVelocity x ^ 2 + 4 / 3 - 1)

def ReducedSystem (p : Similarity.Profile) : Prop :=
  ContDiffOn Real 1 p.radialMetric (Set.Ioi 0) /\
    ContDiffOn Real 1 p.radialVelocity (Set.Ioi 0) /\
    ContDiffOn Real 1 p.scaledDensity (Set.Ioi 0) /\
    ContDiffOn Real 1 p.lapseProfile (Set.Ioi 0) /\
    ∀ x, 0 < x -> ReducedEnergyAt p x /\ ReducedMomentumAt p x /\
      ReducedRadialAt p x /\ ReducedLapseAt p x

/-- Exact chain-rule equivalence is an explicit calculation obligation. The
Letter describes the reduction but does not print its ODEs or a proof. -/
def ReductionCalculation (p : Similarity.Profile) : Prop :=
  p.ParameterDomain -> p.PositiveFields ->
    (p.RadiationFieldEquations ↔ ReducedSystem p)

def BoundaryRegularity (p : Similarity.Profile) : Prop :=
  Regularity.RegularCenter p /\ Regularity.RegularSimilarityBoundary p /\
    Regularity.RegularSonicPoint p

def BoundaryValueSolution (p : Similarity.Profile) : Prop :=
  p.ParameterDomain /\ p.PositiveFields /\ p.RadiationFieldEquations /\ BoundaryRegularity p

/-- Admissibility is existence, not a uniqueness theorem or an exact reported numeral. -/
def AdmissibleIndex (index : Real) : Prop :=
  ∃ p : Similarity.Profile, p.index = index /\ BoundaryValueSolution p

theorem reduced_solution_and_boundary_conditions_give_a_physical_solution
    (p : Similarity.Profile) (parameters : p.ParameterDomain)
    (positive : p.PositiveFields) (reduction : ReductionCalculation p)
    (equations : ReducedSystem p) (regularity : BoundaryRegularity p) :
    BoundaryValueSolution p :=
  ⟨parameters, positive, (reduction parameters positive).mpr equations, regularity⟩

theorem a_boundary_value_solution_has_an_admissible_index
    (p : Similarity.Profile) (solution : BoundaryValueSolution p) :
    AdmissibleIndex p.index := ⟨p, rfl, solution⟩

/-- Estimates of actual exterior limits and explicit error budgets. No mass
ratio is stored independently: it is calculated from the metric limit. -/
structure GeometryEstimates where
  exteriorRadialMetric : Real
  exteriorScaledDensity : Real
  indexTolerance : Real
  metricTolerance : Real
  massRatioTolerance : Real
  densityTolerance : Real

def GeometryEstimates.Calibrated (e : GeometryEstimates) (p : Similarity.Profile) : Prop :=
  Similarity.Within e.indexTolerance p.index Similarity.originalReport.similarityIndex /\
    Similarity.Within e.metricTolerance e.exteriorRadialMetric
      Similarity.originalReport.exteriorRadialMetric /\
    Similarity.Within e.massRatioTolerance (Similarity.massRatioFromMetric e.exteriorRadialMetric)
      Similarity.originalReport.exteriorMassRatio /\
    Similarity.Within e.densityTolerance e.exteriorScaledDensity
      Similarity.originalReport.exteriorScaledDensity /\
    e.indexTolerance < Similarity.originalReport.similarityIndex - 1 /\
    e.metricTolerance < Similarity.originalReport.exteriorRadialMetric - 1

def GeometryEstimates.ActualTail (e : GeometryEstimates) (p : Similarity.Profile) : Prop :=
  p.ExteriorTail e.exteriorRadialMetric e.exteriorScaledDensity

def CalibratedGeometry (p : Similarity.Profile) (e : GeometryEstimates) : Prop :=
  p.ParameterDomain /\ p.PositiveFields /\ p.MetricHomothety /\ p.MatterHomothety /\
    e.ActualTail p /\ e.Calibrated p

theorem actual_profile_and_calibrated_tail_give_the_geometry
    (p : Similarity.Profile) (e : GeometryEstimates) (parameters : p.ParameterDomain)
    (positive : p.PositiveFields) (tail : e.ActualTail p) (calibration : e.Calibrated p) :
    CalibratedGeometry p e :=
  ⟨parameters, positive, p.the_profile_ansatz_derives_metric_homothety parameters,
    p.the_operative_stress_tensor_inherits_similarity parameters, tail, calibration⟩

theorem calibrated_geometry_has_index_above_one
    (p : Similarity.Profile) (e : GeometryEstimates) (geometry : CalibratedGeometry p e) :
    1 < p.index :=
  Similarity.calibration_with_a_margin_keeps_the_actual_index_above_one
    _ _ _ geometry.2.2.2.2.2.1 geometry.2.2.2.2.2.2.2.2.2.1

theorem calibrated_geometry_rejects_the_flat_radial_tail
    (p : Similarity.Profile) (e : GeometryEstimates) (geometry : CalibratedGeometry p e) :
    ¬ p.RadialMetricApproachesUnity := by
  have greater : 1 < e.exteriorRadialMetric :=
    Similarity.calibration_with_a_margin_keeps_the_actual_index_above_one
      _ _ _ geometry.2.2.2.2.2.2.1 geometry.2.2.2.2.2.2.2.2.2.2
  exact p.a_nonunit_exterior_tail_rejects_the_flat_radial_metric_condition
    _ _ geometry.2.2.2.2.1 greater.ne'

theorem calibrated_geometry_retains_the_metric_derived_mass_tail
    (p : Similarity.Profile) (e : GeometryEstimates) (geometry : CalibratedGeometry p e) :
    Tendsto p.massRatio atTop (nhds (Similarity.massRatioFromMetric e.exteriorRadialMetric)) := by
  have greater : 1 < e.exteriorRadialMetric :=
    Similarity.calibration_with_a_margin_keeps_the_actual_index_above_one
      _ _ _ geometry.2.2.2.2.2.2.1 geometry.2.2.2.2.2.2.2.2.2.2
  exact p.the_exterior_mass_ratio_is_fixed_by_the_actual_metric_tail _ _
    geometry.2.2.2.2.1 (lt_trans zero_lt_one greater).ne'

def calibratedKinematicProfile : Similarity.Profile where
  index := 23 / 20
  scale := 3
  radialMetric := fun _ => 16 / 15
  radialVelocity := fun _ => 0
  scaledDensity := fun _ => 239 / 25000
  lapseProfile := fun _ => -1

def sampleEstimates : GeometryEstimates :=
  ⟨16 / 15, 239 / 25000, 1 / 500, 1 / 250, 1 / 1000, 1 / 100000⟩

theorem nonexact_geometry_calibration_is_inhabited :
    CalibratedGeometry calibratedKinematicProfile sampleEstimates := by
  apply actual_profile_and_calibrated_tail_give_the_geometry
  · norm_num [Similarity.Profile.ParameterDomain, calibratedKinematicProfile]
  · intro x positive
    norm_num [calibratedKinematicProfile]
  · exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  · norm_num [GeometryEstimates.Calibrated, sampleEstimates, calibratedKinematicProfile,
      Similarity.Within, Similarity.originalReport, Similarity.massRatioFromMetric]

theorem calibrated_geometry_does_not_make_the_index_exact :
    CalibratedGeometry calibratedKinematicProfile sampleEstimates /\
      calibratedKinematicProfile.index ≠ Similarity.originalReport.similarityIndex := by
  exact ⟨nonexact_geometry_calibration_is_inhabited, by
    norm_num [calibratedKinematicProfile, Similarity.originalReport]⟩

theorem calibrated_geometry_does_not_solve_the_field_equations :
    CalibratedGeometry calibratedKinematicProfile sampleEstimates /\
      ¬ calibratedKinematicProfile.RadiationFieldEquations := by
  refine ⟨nonexact_geometry_calibration_is_inhabited, ?_⟩
  intro equations
  have constraint := (equations.2 (-1) 1 (by norm_num [Similarity.Profile.CollapsePoint])).2.2.1
  have derivative : deriv (calibratedKinematicProfile.radialField (-1)) 1 = 0 := by
    change deriv (fun _ : Real => 16 / 15) 1 = 0
    simp
  dsimp only [Similarity.Profile.RadialEinsteinConstraintAt] at constraint
  rw [derivative] at constraint
  norm_num [Similarity.Profile.radialField, Similarity.Profile.density,
    Similarity.Profile.lorentzField, Similarity.Profile.lorentzFactor,
    Similarity.Profile.orthonormalVelocity, calibratedKinematicProfile, Real.pi_ne_zero] at constraint
  field_simp [Real.pi_ne_zero] at constraint
  norm_num at constraint

theorem the_profile_geometry_rejects_a_flat_radial_tail :
    CalibratedGeometry calibratedKinematicProfile sampleEstimates /\
      ¬ calibratedKinematicProfile.RadialMetricApproachesUnity :=
  ⟨nonexact_geometry_calibration_is_inhabited,
    calibrated_geometry_rejects_the_flat_radial_tail _ _ nonexact_geometry_calibration_is_inhabited⟩

theorem the_metric_derived_mass_tail_is_not_zero :
    CalibratedGeometry calibratedKinematicProfile sampleEstimates /\
      ¬ Tendsto calibratedKinematicProfile.massRatio atTop (nhds 0) := by
  refine ⟨nonexact_geometry_calibration_is_inhabited, ?_⟩
  intro zeroTail
  have actual := calibrated_geometry_retains_the_metric_derived_mass_tail _ _
    nonexact_geometry_calibration_is_inhabited
  have impossible := tendsto_nhds_unique actual zeroTail
  norm_num [sampleEstimates, Similarity.massRatioFromMetric] at impossible


end
end PhysicsLogic.Papers.EvansColeman1994.Construction
