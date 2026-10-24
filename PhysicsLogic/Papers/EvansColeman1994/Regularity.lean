import PhysicsLogic.Papers.EvansColeman1994.Similarity

/-!
# Evans-Coleman Regularity Of Actual Fields

Original gr-qc/9402041v1, the self-similar-construction paragraph: regularity
at the center, the t=0 boundary at positive radius, and the acoustic sonic
point are distinct conditions. We reconstruct regularity using C2 metric
and C1 fluid extensions. This is an explicit differentiability convention,
not a regularity theorem supplied by the Letter.

The extensions must match the selected profile's actual fields on physical
neighborhoods. Cartesian coordinates remove the polar-coordinate singularity
at the center. No extension through (t,r)=(0,0), Einstein-fluid equation,
or nonlinear eigenvalue calculation is supplied by these conditions alone.
All example profiles are kinematic diagnostics, not claimed field solutions.
-/

set_option autoImplicit false
namespace PhysicsLogic.Papers.EvansColeman1994.Regularity
open Filter Topology
open scoped BigOperators
noncomputable section

abbrev SpatialPoint := Fin 3 -> Real
abbrev CartesianPoint := Real × SpatialPoint

def arealRadius (position : SpatialPoint) : Real :=
  Real.sqrt (∑ index, position index ^ 2)

def euclideanMetric (first second : Fin 3) : Real := if first = second then 1 else 0

def cartesianSpatialMetric (profile : Similarity.Profile) (point : CartesianPoint)
    (first second : Fin 3) : Real :=
  let radius := arealRadius point.2
  euclideanMetric first second +
    (profile.radialField point.1 radius ^ 2 - 1) / radius ^ 2 *
      point.2 first * point.2 second

def cartesianFluidVelocity (profile : Similarity.Profile) (point : CartesianPoint)
    (index : Fin 3) : Real :=
  let radius := arealRadius point.2
  profile.radialVelocity (profile.coordinate point.1 radius) * point.2 index / radius

structure CartesianExtension where
  lapse : CartesianPoint -> Real
  spatialMetric : CartesianPoint -> Fin 3 -> Fin 3 -> Real
  density : CartesianPoint -> Real
  fluidVelocity : CartesianPoint -> Fin 3 -> Real

def CartesianExtension.MatchesProfileAt (extension : CartesianExtension)
    (profile : Similarity.Profile) (point : CartesianPoint) : Prop :=
  extension.lapse point = profile.lapse point.1 (arealRadius point.2) /\
    extension.spatialMetric point = cartesianSpatialMetric profile point /\
    extension.density point = profile.density point.1 (arealRadius point.2) /\
    extension.fluidVelocity point = cartesianFluidVelocity profile point

/-- C2 metric and C1 fluid extensions in nonsingular Cartesian coordinates.
Matching is required on an actual punctured physical neighborhood. -/
def RegularCenterAt (profile : Similarity.Profile) (time : Real) : Prop :=
  ∃ extension : CartesianExtension,
    ContDiffAt Real 2 extension.lapse (time, 0) /\
    (∀ first second, ContDiffAt Real 2
      (fun point => extension.spatialMetric point first second) (time, 0)) /\
    ContDiffAt Real 1 extension.density (time, 0) /\
    (∀ index, ContDiffAt Real 1 (fun point => extension.fluidVelocity point index) (time, 0)) /\
    0 < extension.lapse (time, 0) /\ 0 ≤ extension.density (time, 0) /\
    extension.spatialMetric (time, 0) = euclideanMetric /\
    extension.fluidVelocity (time, 0) = 0 /\
    ∀ᶠ point in nhds (time, 0),
      Similarity.Profile.CollapsePoint point.1 (arealRadius point.2) ->
        extension.MatchesProfileAt profile point

def RegularCenter (profile : Similarity.Profile) : Prop :=
  ∀ time, time < 0 -> RegularCenterAt profile time

structure BoundaryExtension where
  radialMetric : Real × Real -> Real
  lapse : Real × Real -> Real
  density : Real × Real -> Real
  radialVelocity : Real × Real -> Real

def BoundaryExtension.MatchesProfileAt (extension : BoundaryExtension)
    (profile : Similarity.Profile) (point : Real × Real) : Prop :=
  extension.radialMetric point = profile.radialField point.1 point.2 /\
    extension.lapse point = profile.lapse point.1 point.2 /\
    extension.density point = profile.density point.1 point.2 /\
    extension.radialVelocity point = profile.radialVelocity (profile.coordinate point.1 point.2)

/-- Extend the actual fields through t=0 at each positive areal radius,
not through the singular endpoint (t,r)=(0,0). -/
def RegularSimilarityBoundaryAt (profile : Similarity.Profile) (radius : Real) : Prop :=
  ∃ extension : BoundaryExtension,
    ContDiffAt Real 2 extension.radialMetric (0, radius) /\
    ContDiffAt Real 2 extension.lapse (0, radius) /\
    ContDiffAt Real 1 extension.density (0, radius) /\
    ContDiffAt Real 1 extension.radialVelocity (0, radius) /\
    0 < extension.radialMetric (0, radius) /\
    0 < extension.lapse (0, radius) /\ 0 ≤ extension.density (0, radius) /\
    ∀ᶠ point in nhds (0, radius), Similarity.Profile.CollapsePoint point.1 point.2 ->
      extension.MatchesProfileAt profile point

def RegularSimilarityBoundary (profile : Similarity.Profile) : Prop :=
  ∀ radius, 0 < radius -> RegularSimilarityBoundaryAt profile radius

/-- Acoustic alignment and profile smoothness are both required. The fluid
principal-symbol identification is derived in AcousticCharacteristics; it does
not supply a smooth solution across the characteristic or an eigenvalue. -/
def RegularSonicPoint (profile : Similarity.Profile) : Prop :=
  profile.ParameterDomain /\ 0 < profile.radialMetric 1 /\
    0 < profile.scaledDensity 1 /\ profile.lapseProfile 1 < 0 /\
    profile.SmoothAtSonicCoordinate /\ profile.SonicAtOne

def flatKinematicProfile (scaledDensity : Real -> Real) : Similarity.Profile where
  index := 1
  scale := 1
  radialMetric := fun _ => 1
  radialVelocity := fun _ => 0
  scaledDensity := scaledDensity
  lapseProfile := fun coordinate => -1 / coordinate

def centerRegularProfile : Similarity.Profile := flatKinematicProfile (fun coordinate => coordinate ^ 2)
def boundaryRegularProfile : Similarity.Profile := flatKinematicProfile (fun _ => 1)

theorem flat_kinematic_profile_has_unit_lapse
    (shape : Real -> Real) (time radius : Real)
    (physical : Similarity.Profile.CollapsePoint time radius) :
    (flatKinematicProfile shape).lapse time radius = 1 := by
  dsimp [Similarity.Profile.lapse, Similarity.Profile.coordinate, flatKinematicProfile]
  rw [Real.rpow_one]
  field_simp [physical.1.ne, physical.2.ne']

theorem center_profile_density_is_regular_before_the_critical_time
    (time radius : Real) (physical : Similarity.Profile.CollapsePoint time radius) :
    centerRegularProfile.density time radius = 1 / (4 * Real.pi * time ^ 2) := by
  dsimp [Similarity.Profile.density, Similarity.Profile.coordinate, centerRegularProfile,
    flatKinematicProfile]
  rw [Real.rpow_one]
  field_simp [physical.1.ne, physical.2.ne', Real.pi_ne_zero]

def centerExtension : CartesianExtension where
  lapse := fun _ => 1
  spatialMetric := fun _ => euclideanMetric
  density := fun point => 1 / (4 * Real.pi * point.1 ^ 2)
  fluidVelocity := fun _ => 0

theorem center_extension_matches_the_actual_polar_fields
    (point : CartesianPoint)
    (physical : Similarity.Profile.CollapsePoint point.1 (arealRadius point.2)) :
    centerExtension.MatchesProfileAt centerRegularProfile point := by
  refine ⟨(flat_kinematic_profile_has_unit_lapse _ _ _ physical).symm, ?_,
    (center_profile_density_is_regular_before_the_critical_time _ _ physical).symm, ?_⟩
  · funext first second
    simp [centerExtension, cartesianSpatialMetric, centerRegularProfile, flatKinematicProfile,
      Similarity.Profile.radialField]
  · funext index
    simp [centerExtension, cartesianFluidVelocity, centerRegularProfile, flatKinematicProfile]

theorem the_cartesian_center_regularity_contract_is_inhabited :
    RegularCenter centerRegularProfile := by
  intro time negative
  have nonzero : time ≠ 0 := negative.ne
  refine ⟨centerExtension, contDiffAt_const, fun _ _ => contDiffAt_const, ?_,
    fun _ => contDiffAt_const, by norm_num [centerExtension], ?_, rfl, rfl, ?_⟩
  · change ContDiffAt Real 1 (fun point : CartesianPoint => 1 / (4 * Real.pi * point.1 ^ 2)) (time, 0)
    fun_prop (disch := positivity)
  · dsimp [centerExtension]
    positivity
  · exact Filter.Eventually.of_forall (fun point physical =>
      center_extension_matches_the_actual_polar_fields point physical)

def boundaryExtension : BoundaryExtension where
  radialMetric := fun _ => 1
  lapse := fun _ => 1
  density := fun point => 1 / (4 * Real.pi * point.2 ^ 2)
  radialVelocity := fun _ => 0

theorem boundary_extension_matches_the_actual_polar_fields
    (point : Real × Real) (physical : Similarity.Profile.CollapsePoint point.1 point.2) :
    boundaryExtension.MatchesProfileAt boundaryRegularProfile point := by
  exact ⟨rfl, (flat_kinematic_profile_has_unit_lapse _ _ _ physical).symm, rfl, rfl⟩

theorem the_similarity_boundary_regularity_contract_is_inhabited :
    RegularSimilarityBoundary boundaryRegularProfile := by
  intro radius positive
  refine ⟨boundaryExtension, contDiffAt_const, contDiffAt_const, ?_, contDiffAt_const,
    by norm_num [boundaryExtension], by norm_num [boundaryExtension], ?_, ?_⟩
  · change ContDiffAt Real 1 (fun point : Real × Real => 1 / (4 * Real.pi * point.2 ^ 2)) (0, radius)
    fun_prop (disch := positivity)
  · dsimp [boundaryExtension]
    positivity
  · exact Filter.Eventually.of_forall (fun point physical =>
      boundary_extension_matches_the_actual_polar_fields point physical)

theorem center_profile_has_actual_radiation_kinematics :
    centerRegularProfile.ParameterDomain /\ centerRegularProfile.PositiveFields /\
      ∀ time radius, centerRegularProfile.pressure time radius =
        centerRegularProfile.density time radius / 3 := by
  refine ⟨by norm_num [Similarity.Profile.ParameterDomain, centerRegularProfile, flatKinematicProfile],
    ?_, fun _ _ => rfl⟩
  intro coordinate positive
  dsimp [centerRegularProfile, flatKinematicProfile]
  exact ⟨by norm_num, sq_pos_of_pos positive, div_neg_of_neg_of_pos (by norm_num) positive⟩

theorem regular_boundary_has_a_finite_density_limit
    (profile : Similarity.Profile) (radius : Real) (positiveRadius : 0 < radius)
    (regular : RegularSimilarityBoundaryAt profile radius) :
    ∃ value, Tendsto (fun parameter => profile.density (-parameter) radius)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds value) := by
  obtain ⟨extension, _metric, _lapse, density, _velocity, _positiveMetric,
    _positiveLapse, _nonnegativeDensity, matching⟩ := regular
  have continuousPath : Continuous (fun parameter : Real => (-parameter, radius)) := by fun_prop
  have path : Tendsto (fun parameter : Real => (-parameter, radius))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0, radius)) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (continuousPath.tendsto 0)
  have limit := density.continuousAt.tendsto.comp path
  refine ⟨extension.density (0, radius), limit.congr' ?_⟩
  filter_upwards [path.eventually matching, self_mem_nhdsWithin] with parameter matchAt positive
  have positiveParameter : 0 < parameter := Set.mem_Ioi.mp positive
  exact (matchAt ⟨neg_neg_of_pos positiveParameter, positiveRadius⟩).2.2.1

theorem the_center_regular_model_has_divergent_boundary_density :
    Tendsto (fun parameter => centerRegularProfile.density (-parameter) 1)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have inverseSquare : Tendsto (fun parameter : Real => parameter⁻¹ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (tendsto_pow_atTop (by decide : (2 : Nat) ≠ 0)).comp tendsto_inv_nhdsGT_zero
  have coefficient : Tendsto (fun _ : Real => 1 / (4 * Real.pi))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (4 * Real.pi))) := tendsto_const_nhds
  apply (coefficient.pos_mul_atTop (by positivity) inverseSquare).congr'
  filter_upwards [self_mem_nhdsWithin] with parameter positive
  have positiveParameter : 0 < parameter := Set.mem_Ioi.mp positive
  rw [center_profile_density_is_regular_before_the_critical_time _ _
    ⟨neg_neg_of_pos positiveParameter, by norm_num⟩]
  field_simp [positiveParameter.ne', Real.pi_ne_zero]

theorem a_regular_center_does_not_impose_similarity_boundary_regularity :
    RegularCenter centerRegularProfile /\ ¬ RegularSimilarityBoundary centerRegularProfile := by
  refine ⟨the_cartesian_center_regularity_contract_is_inhabited, ?_⟩
  intro boundary
  obtain ⟨value, finite⟩ := regular_boundary_has_a_finite_density_limit
    centerRegularProfile 1 (by norm_num) (boundary 1 (by norm_num))
  exact not_tendsto_atTop_of_tendsto_nhds finite
    the_center_regular_model_has_divergent_boundary_density

theorem a_regular_center_does_not_impose_the_sonic_condition :
    RegularCenter centerRegularProfile /\ ¬ RegularSonicPoint centerRegularProfile := by
  refine ⟨the_cartesian_center_regularity_contract_is_inhabited, ?_⟩
  intro regular
  have sonic := regular.2.2.2.2.2
  have speed := Similarity.Profile.the_radiation_sound_speed_is_positive_and_subluminal.2
  norm_num [Similarity.Profile.SonicAtOne, Similarity.Profile.threeVelocity,
    Similarity.Profile.orthonormalVelocity, Similarity.Profile.lorentzFactor,
    centerRegularProfile, flatKinematicProfile] at sonic
  linarith

def sonicButUncalibratedProfile : Similarity.Profile where
  index := 2
  scale := 1
  radialMetric := fun _ => 1
  radialVelocity := fun _ => 0
  scaledDensity := fun _ => 1
  lapseProfile := fun _ => -1 / Similarity.Profile.radiationSoundSpeed

theorem acoustic_sonic_regularity_does_not_select_the_reported_index :
    RegularSonicPoint sonicButUncalibratedProfile /\
      ¬ Similarity.Within (1 / 1000) sonicButUncalibratedProfile.index
        Similarity.originalReport.similarityIndex := by
  have positiveSpeed := Similarity.Profile.the_radiation_sound_speed_is_positive_and_subluminal.1
  refine ⟨⟨by norm_num [Similarity.Profile.ParameterDomain, sonicButUncalibratedProfile],
    by norm_num [sonicButUncalibratedProfile], by norm_num [sonicButUncalibratedProfile],
    div_neg_of_neg_of_pos (by norm_num) positiveSpeed,
    ⟨contDiffAt_const, contDiffAt_const, contDiffAt_const, contDiffAt_const⟩, ?_⟩, ?_⟩
  · have nonzero := Similarity.Profile.the_radiation_sound_speed_is_positive_and_subluminal.1.ne'
    norm_num [Similarity.Profile.SonicAtOne, Similarity.Profile.threeVelocity,
      Similarity.Profile.orthonormalVelocity, Similarity.Profile.lorentzFactor,
      sonicButUncalibratedProfile, nonzero]
  · norm_num [Similarity.Within, sonicButUncalibratedProfile, Similarity.originalReport]


theorem a_regular_center_does_not_solve_the_radiation_field_equations :
    RegularCenter centerRegularProfile /\
      ¬ centerRegularProfile.RadiationFieldEquations := by
  refine ⟨the_cartesian_center_regularity_contract_is_inhabited, ?_⟩
  intro equations
  have constraint := (equations.2 (-1) 1 (by norm_num [Similarity.Profile.CollapsePoint])).2.2.1
  have derivative : deriv (centerRegularProfile.radialField (-1)) 1 = 0 := by
    change deriv (fun _ : Real => 1) 1 = 0
    simp
  dsimp only [Similarity.Profile.RadialEinsteinConstraintAt] at constraint
  rw [derivative] at constraint
  norm_num [Similarity.Profile.radialField, Similarity.Profile.density,
    Similarity.Profile.coordinate, Similarity.Profile.lorentzField,
    Similarity.Profile.lorentzFactor, Similarity.Profile.orthonormalVelocity,
    centerRegularProfile, flatKinematicProfile, Real.pi_ne_zero] at constraint
  exact (one_ne_zero : (1 : Real) ≠ 0) constraint

end
end PhysicsLogic.Papers.EvansColeman1994.Regularity
