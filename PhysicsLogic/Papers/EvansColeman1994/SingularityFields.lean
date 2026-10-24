import PhysicsLogic.Papers.EvansColeman1994.Singularity
import PhysicsLogic.Papers.EvansColeman1994.Regularity

/-!
# Evans-Coleman Central Fields And Proper Time

Original gr-qc/9402041v1, the construction paragraph and its following
curvature paragraph: rho=Omega(xi)/(4*pi*r^2), alpha=n*r*N(xi)/t,
xi=r/[C(-t)^n], and central proper time scales as (-t)^n.
The closing paragraph takes the lapse along t=0 at positive radius.

Central values below are radial limits, not evaluations of the singular
polar expressions at r=0. A local inverse clock obeys d tau/ds=alpha_center,
where s=-t and tau is remaining proper time. Its power scaling and the
coordinate-density scaling are explicit calculation inputs; Lean checks
their proper-time consequence and the required field substitutions.

The examples test field/clock consistency only. They do not solve the
Einstein-fluid equations or certify the radiation Ricci identity. Curvature
geometry and photon propagation remain separate calculation obligations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EvansColeman1994.SingularityFields

noncomputable section
open Filter Topology
open Singularity (positiveApproach)

/-- Central traces are functions of remaining coordinate time s=-t, not proper time. -/
structure CentralTrace where
  density : Real -> Real
  lapse : Real -> Real

def CentralTrace.MatchesProfile (trace : CentralTrace) (profile : Similarity.Profile) : Prop :=
  ∀ remainingTime, 0 < remainingTime ->
    Tendsto (fun radius => profile.density (-remainingTime) radius)
      positiveApproach (nhds (trace.density remainingTime)) /\
    Tendsto (fun radius => profile.lapse (-remainingTime) radius)
      positiveApproach (nhds (trace.lapse remainingTime))

def CentralTrace.CoordinateDensityScaling (trace : CentralTrace) (index amplitude : Real) : Prop :=
  0 < amplitude /\ Tendsto (fun remainingTime =>
    (remainingTime ^ index) ^ 2 * trace.density remainingTime)
    positiveApproach (nhds amplitude)

structure CentralClock where
  properTime : Real -> Real
  coordinateTime : Real -> Real

/-- Local inverse clocks and d tau/ds=alpha_center(-s). Both clocks approach
zero from the physical side. No identification of s with proper time is made. -/
def CentralClock.IsProperFor (clock : CentralClock) (trace : CentralTrace) : Prop :=
  Tendsto clock.coordinateTime positiveApproach positiveApproach /\
    Tendsto clock.properTime positiveApproach positiveApproach /\
    (∀ᶠ remainingTime in positiveApproach,
      0 < trace.lapse remainingTime /\
        HasDerivAt clock.properTime (trace.lapse remainingTime) remainingTime /\
        clock.coordinateTime (clock.properTime remainingTime) = remainingTime) /\
    ∀ᶠ properTime in positiveApproach,
      clock.properTime (clock.coordinateTime properTime) = properTime

def CentralClock.PowerScaling (clock : CentralClock) (index amplitude : Real) : Prop :=
  0 < amplitude /\ Tendsto (fun remainingTime => clock.properTime remainingTime / remainingTime ^ index)
    positiveApproach (nhds amplitude)

def DensityMatches (readout : Singularity.Readout) (trace : CentralTrace) (clock : CentralClock) : Prop :=
  ∀ᶠ properTime in positiveApproach,
    readout.centralDensity properTime = trace.density (clock.coordinateTime properTime)

/-- At each fixed r>0, take the precritical time limit of the actual lapse.
Direct evaluation of the singular polar ansatz at t=0 is not used. -/
def BoundaryLapseMatches (readout : Singularity.Readout) (profile : Similarity.Profile) : Prop :=
  ∀ radius, 0 < radius -> Tendsto (fun remainingTime => profile.lapse (-remainingTime) radius)
    positiveApproach (nhds (readout.boundaryLapse radius))

theorem a_proper_clock_and_coordinate_density_scaling_give_the_proper_density_limit
    (readout : Singularity.Readout) (trace : CentralTrace) (clock : CentralClock)
    (index clockAmplitude densityAmplitude : Real)
    (proper : clock.IsProperFor trace)
    (clockScaling : clock.PowerScaling index clockAmplitude)
    (densityScaling : trace.CoordinateDensityScaling index densityAmplitude)
    (matched : DensityMatches readout trace clock) :
    readout.DensityScaling (clockAmplitude ^ 2 * densityAmplitude) := by
  refine ⟨mul_pos (sq_pos_of_pos clockScaling.1) densityScaling.1, ?_⟩
  have productLimit := (clockScaling.2.pow 2).mul densityScaling.2
  have composed := productLimit.comp proper.1
  apply composed.congr'
  have coordinatePositive : ∀ᶠ properTime in positiveApproach, 0 < clock.coordinateTime properTime :=
    proper.1.eventually self_mem_nhdsWithin
  filter_upwards [proper.2.2.2, matched, coordinatePositive]
    with properTime inverse density positive
  dsimp only [Function.comp_apply]
  rw [density, inverse]
  field_simp [(Real.rpow_pos_of_pos positive index).ne']

def quadraticProfile : Similarity.Profile where
  index := 2
  scale := 1
  radialMetric := fun _ => 1
  radialVelocity := fun _ => 0
  scaledDensity := fun coordinate => coordinate ^ 2
  lapseProfile := fun coordinate => -1 / coordinate

def quadraticTrace : CentralTrace where
  density := fun remainingTime => 1 / (4 * Real.pi * remainingTime ^ 4)
  lapse := fun remainingTime => 2 * remainingTime

def quadraticClock : CentralClock where
  properTime := fun remainingTime => remainingTime ^ 2
  coordinateTime := Real.sqrt

theorem quadratic_profile_has_the_actual_central_fields
    (remainingTime radius : Real) (positiveTime : 0 < remainingTime) (positiveRadius : 0 < radius) :
    quadraticProfile.density (-remainingTime) radius = quadraticTrace.density remainingTime /\
      quadraticProfile.lapse (-remainingTime) radius = quadraticTrace.lapse remainingTime := by
  constructor
  all_goals dsimp [Similarity.Profile.density, Similarity.Profile.lapse,
    Similarity.Profile.coordinate, quadraticProfile, quadraticTrace]
  all_goals rw [Real.rpow_two]
  all_goals field_simp [positiveTime.ne', positiveRadius.ne', Real.pi_ne_zero]

theorem quadratic_trace_is_bound_to_the_profile : quadraticTrace.MatchesProfile quadraticProfile := by
  intro remainingTime positiveTime
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with radius positiveRadius
    exact (quadratic_profile_has_the_actual_central_fields
      remainingTime radius positiveTime positiveRadius).1.symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with radius positiveRadius
    exact (quadratic_profile_has_the_actual_central_fields
      remainingTime radius positiveTime positiveRadius).2.symm

theorem the_quadratic_clock_is_proper_for_the_actual_central_lapse :
    quadraticClock.IsProperFor quadraticTrace := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [quadraticClock] using
        (tendsto_nhdsWithin_of_tendsto_nhds (Real.continuous_sqrt.tendsto (0 : Real)))
    · filter_upwards [self_mem_nhdsWithin] with properTime positive
      exact Real.sqrt_pos.2 positive
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [quadraticClock] using
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow 2 :
          Tendsto (fun remainingTime : Real => remainingTime ^ 2) positiveApproach (nhds (0 ^ 2)))
    · filter_upwards [self_mem_nhdsWithin] with remainingTime positive
      change 0 < remainingTime at positive
      exact sq_pos_of_pos positive
  · filter_upwards [self_mem_nhdsWithin] with remainingTime positive
    change 0 < remainingTime at positive
    refine ⟨by dsimp [quadraticTrace]; positivity, ?_, ?_⟩
    · simpa [quadraticClock, quadraticTrace] using (hasDerivAt_id remainingTime).pow 2
    · exact Real.sqrt_sq positive.le
  · filter_upwards [self_mem_nhdsWithin] with properTime positive
    exact Real.sq_sqrt positive.le

theorem quadratic_clock_and_density_have_the_coordinate_scalings :
    quadraticClock.PowerScaling 2 1 /\
      quadraticTrace.CoordinateDensityScaling 2 (1 / (4 * Real.pi)) := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with remainingTime positive
    change 0 < remainingTime at positive
    dsimp [quadraticClock]
    rw [Real.rpow_two]
    field_simp [positive.ne']
  · refine ⟨by positivity, ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with remainingTime positive
    change 0 < remainingTime at positive
    dsimp [quadraticTrace]
    rw [Real.rpow_two]
    field_simp [positive.ne', Real.pi_ne_zero]

def quadraticReadout : Singularity.Readout where
  centralDensity := fun properTime => 1 / (4 * Real.pi * properTime ^ 2)
  ricciSquare := fun _ => 0
  boundaryLapse := fun _ => 0
  similarityIndex := 2

theorem quadratic_readout_uses_the_correct_clock :
    DensityMatches quadraticReadout quadraticTrace quadraticClock := by
  filter_upwards [self_mem_nhdsWithin] with properTime positive
  dsimp [quadraticReadout, quadraticTrace, quadraticClock]
  rw [show Real.sqrt properTime ^ 4 = properTime ^ 2 by
    rw [show (4 : Nat) = 2 * 2 by decide, pow_mul, Real.sq_sqrt positive.le]]

theorem the_bound_density_has_proper_time_inverse_square_scaling :
    quadraticReadout.DensityScaling (1 / (4 * Real.pi)) := by
  simpa using a_proper_clock_and_coordinate_density_scaling_give_the_proper_density_limit
    quadraticReadout quadraticTrace quadraticClock 2 1 (1 / (4 * Real.pi))
    the_quadratic_clock_is_proper_for_the_actual_central_lapse
    quadratic_clock_and_density_have_the_coordinate_scalings.1
    quadratic_clock_and_density_have_the_coordinate_scalings.2
    quadratic_readout_uses_the_correct_clock

def identityClock : CentralClock where
  properTime := id
  coordinateTime := id

theorem coordinate_time_cannot_replace_proper_time_for_the_same_lapse :
    quadraticTrace.MatchesProfile quadraticProfile /\
      quadraticClock.IsProperFor quadraticTrace /\
      ¬ identityClock.IsProperFor quadraticTrace := by
  refine ⟨quadratic_trace_is_bound_to_the_profile,
    the_quadratic_clock_is_proper_for_the_actual_central_lapse, ?_⟩
  intro purported
  have derivative := purported.2.2.1
  have small : ∀ᶠ remainingTime : Real in positiveApproach, remainingTime < 1 / 4 :=
    (eventually_lt_nhds (by norm_num : (0 : Real) < 1 / 4)).filter_mono nhdsWithin_le_nhds
  obtain ⟨remainingTime, physical, bound⟩ := (derivative.and small).exists
  have unequal := physical.2.1.unique (hasDerivAt_id remainingTime)
  dsimp [quadraticTrace] at unequal
  linarith

theorem lapse_asymptotics_alone_do_not_bind_the_boundary_field :
    Singularity.nonunitLapseNormalization.LapseAsymptotics 2 /\
      ¬ BoundaryLapseMatches Singularity.nonunitLapseNormalization Regularity.boundaryRegularProfile := by
  refine ⟨Singularity.calibrated_lapse_scaling_does_not_fix_the_normalization_to_one.2.1, ?_⟩
  intro matched
  have bound := matched 1 (by norm_num)
  have actual : Tendsto (fun remainingTime => Regularity.boundaryRegularProfile.lapse (-remainingTime) 1)
      positiveApproach (nhds 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with remainingTime positive
    exact (Regularity.flat_kinematic_profile_has_unit_lapse _ _ _
      ⟨neg_neg_of_pos positive, by norm_num⟩).symm
  have impossible := tendsto_nhds_unique actual bound
  norm_num [Singularity.nonunitLapseNormalization] at impossible

def doubledDensityReadout : Singularity.Readout :=
  { quadraticReadout with centralDensity := fun properTime => 2 * quadraticReadout.centralDensity properTime }

theorem a_proper_time_density_limit_does_not_supply_the_same_field_binding :
    doubledDensityReadout.DensityScaling (2 * (1 / (4 * Real.pi))) /\
      ¬ DensityMatches doubledDensityReadout quadraticTrace quadraticClock := by
  have scaling : doubledDensityReadout.DensityScaling (2 * (1 / (4 * Real.pi))) := by
    refine ⟨by positivity, ?_⟩
    have limit := (tendsto_const_nhds (x := (2 : Real))).mul
      the_bound_density_has_proper_time_inverse_square_scaling.2
    apply limit.congr'
    exact Eventually.of_forall (fun properTime => by dsimp [doubledDensityReadout]; ring)
  refine ⟨scaling, ?_⟩
  intro matched
  have actual := a_proper_clock_and_coordinate_density_scaling_give_the_proper_density_limit
    doubledDensityReadout quadraticTrace quadraticClock 2 1 (1 / (4 * Real.pi))
    the_quadratic_clock_is_proper_for_the_actual_central_lapse
    quadratic_clock_and_density_have_the_coordinate_scalings.1
    quadratic_clock_and_density_have_the_coordinate_scalings.2 matched
  have impossible := tendsto_nhds_unique scaling.2 actual.2
  norm_num at impossible


end
end PhysicsLogic.Papers.EvansColeman1994.SingularityFields
