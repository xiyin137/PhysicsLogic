import PhysicsLogic.Papers.EvansColeman1994.SingularityFields
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Evans-Coleman Radial Photon Propagation

The original gr-qc/9402041v1 closing paragraph uses the lapse along t=0.
It does not construct a future continuation, integrate photon trajectories,
or calculate the energy-transfer condition. These remain explicit inputs.

The reconstruction below uses the radial metric -alpha^2 dt^2+a^2 dr^2.
Position derivatives equal the actual outgoing null tangent. Both covector
components obey dp_mu/dlambda=(1/2) partial_mu g_ab k^a k^b, with metric
derivatives taken from the actual spacetime functions. The parameter is
affine, normalized to the interval [0,1]. Endpoints and their measured
frequencies are derived from the trajectory, not assigned independently.

Emission is at (0,r), and reception is at a fixed positive areal radius.
A future-directed trajectory therefore requires t>0 geometry not supplied
by the precritical profile. C2 continuation is a disclosed sufficient
reconstruction; no Einstein-fluid solution beyond t=0 is inferred.
-/

set_option autoImplicit false
namespace PhysicsLogic.Papers.EvansColeman1994.PhotonPropagation
noncomputable section
open Filter Topology
open Singularity (positiveApproach)

abbrev Point := Real × Real

structure PolarSpacetime where
  lapse : Point -> Real
  radialMetric : Point -> Real

namespace PolarSpacetime

def ExtendsProfile (spacetime : PolarSpacetime) (profile : Similarity.Profile) : Prop :=
  ∀ time radius, time < 0 -> 0 < radius ->
    spacetime.lapse (time, radius) = profile.lapse time radius /\
    spacetime.radialMetric (time, radius) = profile.radialField time radius

def RegularAt (spacetime : PolarSpacetime) (point : Point) : Prop :=
  0 < spacetime.lapse point /\ 0 < spacetime.radialMetric point /\
    ContDiffAt Real 2 spacetime.lapse point /\
    ContDiffAt Real 2 spacetime.radialMetric point

def timeMetric (spacetime : PolarSpacetime) (point : Point) : Real :=
  -(spacetime.lapse point) ^ 2

def radialMetricSquared (spacetime : PolarSpacetime) (point : Point) : Real :=
  spacetime.radialMetric point ^ 2

end PolarSpacetime

def timeDerivative (field : Point -> Real) (point : Point) : Real :=
  deriv (fun time => field (time, point.2)) point.1

def radialDerivative (field : Point -> Real) (point : Point) : Real :=
  deriv (fun radius => field (point.1, radius)) point.2

structure RadialPhoton where
  position : Real -> Point
  coordinateEnergy : Real -> Real

namespace RadialPhoton

def endpointAt (photon : RadialPhoton) (spacetime : PolarSpacetime)
    (parameter : Real) : Singularity.RadialPhotonEndpoint where
  lapse := spacetime.lapse (photon.position parameter)
  radialMetric := spacetime.radialMetric (photon.position parameter)
  coordinateEnergy := photon.coordinateEnergy parameter

def tangent (photon : RadialPhoton) (spacetime : PolarSpacetime) (parameter : Real) : Point :=
  (photon.endpointAt spacetime parameter).outwardPhoton

def timeMomentum (photon : RadialPhoton) (parameter : Real) : Real :=
  -photon.coordinateEnergy parameter

def radialMomentum (photon : RadialPhoton) (spacetime : PolarSpacetime)
    (parameter : Real) : Real :=
  spacetime.radialMetricSquared (photon.position parameter) *
    (photon.tangent spacetime parameter).2

def temporalForce (photon : RadialPhoton) (spacetime : PolarSpacetime)
    (parameter : Real) : Real :=
  (1 / 2 : Real) *
    (timeDerivative spacetime.timeMetric (photon.position parameter) *
        (photon.tangent spacetime parameter).1 ^ 2 +
      timeDerivative spacetime.radialMetricSquared (photon.position parameter) *
        (photon.tangent spacetime parameter).2 ^ 2)

def radialForce (photon : RadialPhoton) (spacetime : PolarSpacetime)
    (parameter : Real) : Real :=
  (1 / 2 : Real) *
    (radialDerivative spacetime.timeMetric (photon.position parameter) *
        (photon.tangent spacetime parameter).1 ^ 2 +
      radialDerivative spacetime.radialMetricSquared (photon.position parameter) *
        (photon.tangent spacetime parameter).2 ^ 2)

def KinematicAt (photon : RadialPhoton) (spacetime : PolarSpacetime) (parameter : Real) : Prop :=
  0 < (photon.position parameter).2 /\
    0 < photon.coordinateEnergy parameter /\
    spacetime.RegularAt (photon.position parameter) /\
    HasDerivAt (fun value => (photon.position value).1)
      (photon.tangent spacetime parameter).1 parameter /\
    HasDerivAt (fun value => (photon.position value).2)
      (photon.tangent spacetime parameter).2 parameter

def KinematicIn (photon : RadialPhoton) (spacetime : PolarSpacetime) : Prop :=
  ∀ parameter ∈ Set.Icc (0 : Real) 1, photon.KinematicAt spacetime parameter

def CovectorEquationAt (photon : RadialPhoton) (spacetime : PolarSpacetime)
    (parameter : Real) : Prop :=
  HasDerivAt photon.timeMomentum (photon.temporalForce spacetime parameter) parameter /\
    HasDerivAt (photon.radialMomentum spacetime) (photon.radialForce spacetime parameter) parameter

def PropagatesIn (photon : RadialPhoton) (spacetime : PolarSpacetime) : Prop :=
  photon.KinematicIn spacetime /\
    ∀ parameter ∈ Set.Icc (0 : Real) 1, photon.CovectorEquationAt spacetime parameter

theorem kinematics_give_the_actual_endpoint
    (photon : RadialPhoton) (spacetime : PolarSpacetime) (parameter : Real)
    (kinematic : photon.KinematicAt spacetime parameter) :
    (photon.endpointAt spacetime parameter).Admissible :=
  ⟨kinematic.2.2.1.1, kinematic.2.2.1.2.1, kinematic.2.1⟩

theorem the_bound_photon_has_null_tangent_and_actual_time_covector
    (photon : RadialPhoton) (spacetime : PolarSpacetime) (parameter : Real)
    (kinematic : photon.KinematicAt spacetime parameter) :
    (photon.endpointAt spacetime parameter).metricPair
        (photon.tangent spacetime parameter) (photon.tangent spacetime parameter) = 0 /\
    photon.timeMomentum parameter =
      (photon.endpointAt spacetime parameter).metricPair (1, 0) (photon.tangent spacetime parameter) := by
  have physical := photon.kinematics_give_the_actual_endpoint spacetime parameter kinematic
  refine ⟨(photon.endpointAt spacetime parameter).endpoint_kinematics_are_timelike_and_null physical |>.2.1, ?_⟩
  have energy := (photon.endpointAt spacetime parameter)
    |>.photon_coordinate_energy_is_minus_the_time_covector_component physical.1.ne'
  simpa [timeMomentum, endpointAt, tangent] using (congrArg Neg.neg energy).symm

theorem future_directed_kinematics_put_reception_after_emission
    (photon : RadialPhoton) (spacetime : PolarSpacetime)
    (kinematic : photon.KinematicIn spacetime) :
    (photon.position 0).1 < (photon.position 1).1 := by
  have increasing : StrictMonoOn (fun parameter => (photon.position parameter).1) (Set.Icc (0 : Real) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    · intro parameter inSegment
      exact (kinematic parameter inSegment).2.2.2.1.continuousAt.continuousWithinAt
    · intro parameter interior
      have conditions := kinematic parameter (interior_subset interior)
      rw [conditions.2.2.2.1.deriv]
      dsimp [tangent, endpointAt, Singularity.RadialPhotonEndpoint.outwardPhoton]
      exact div_pos conditions.2.1 (sq_pos_of_pos conditions.2.2.1.1)
  exact increasing (by norm_num) (by norm_num) (by norm_num)

def StationaryAlong (photon : RadialPhoton) (spacetime : PolarSpacetime) : Prop :=
  ∀ parameter ∈ Set.Icc (0 : Real) 1,
    timeDerivative spacetime.timeMetric (photon.position parameter) = 0 /\
    timeDerivative spacetime.radialMetricSquared (photon.position parameter) = 0

theorem stationary_geometry_conserves_the_actual_coordinate_energy
    (photon : RadialPhoton) (spacetime : PolarSpacetime)
    (propagation : photon.PropagatesIn spacetime)
    (stationary : photon.StationaryAlong spacetime) :
    photon.coordinateEnergy 1 = photon.coordinateEnergy 0 := by
  have energyDerivative : ∀ parameter ∈ Set.Icc (0 : Real) 1,
      HasDerivAt photon.coordinateEnergy 0 parameter := by
    intro parameter inSegment
    have equation := (propagation.2 parameter inSegment).1
    have metric := stationary parameter inSegment
    simp only [temporalForce, metric.1, metric.2, zero_mul, zero_add, mul_zero] at equation
    have opposite : -photon.timeMomentum = photon.coordinateEnergy := by
      funext value
      simp [timeMomentum]
    simpa only [opposite, neg_zero] using equation.neg
  apply constant_of_has_deriv_right_zero
    (fun parameter inSegment => (energyDerivative parameter inSegment).continuousAt.continuousWithinAt)
    (fun parameter inSegment => (energyDerivative parameter
      ⟨inSegment.1, inSegment.2.le⟩).hasDerivWithinAt) 1 (by norm_num)

end RadialPhoton

abbrev PhotonFamily := Real -> RadialPhoton

def endpoints (spacetime : PolarSpacetime) (photons : PhotonFamily) : Singularity.ObserverFrequencyFamily where
  emission := fun radius => (photons radius).endpointAt spacetime 0
  reception := fun radius => (photons radius).endpointAt spacetime 1

def FamilyPropagates (spacetime : PolarSpacetime) (photons : PhotonFamily)
    (receiverRadius : Real) : Prop :=
  0 < receiverRadius /\
    ∀ᶠ radius in positiveApproach,
      radius < receiverRadius /\
      (photons radius).PropagatesIn spacetime /\
      (photons radius).position 0 = (0, radius) /\
      ((photons radius).position 1).2 = receiverRadius

theorem propagated_endpoints_are_physical
    (spacetime : PolarSpacetime) (photons : PhotonFamily) (receiverRadius : Real)
    (propagation : FamilyPropagates spacetime photons receiverRadius) :
    (endpoints spacetime photons).PhysicalEndpoints := by
  filter_upwards [propagation.2] with radius bound
  exact ⟨(photons radius).kinematics_give_the_actual_endpoint spacetime 0
      (bound.2.1.1 0 (by norm_num)),
    (photons radius).kinematics_give_the_actual_endpoint spacetime 1
      (bound.2.1.1 1 (by norm_num))⟩

theorem reception_from_the_similarity_boundary_requires_future_geometry
    (spacetime : PolarSpacetime) (photons : PhotonFamily) (receiverRadius : Real)
    (propagation : FamilyPropagates spacetime photons receiverRadius) :
    ∀ᶠ radius in positiveApproach, 0 < ((photons radius).position 1).1 := by
  filter_upwards [propagation.2] with radius bound
  have future := (photons radius).future_directed_kinematics_put_reception_after_emission
    spacetime bound.2.1.1
  simpa [bound.2.2.1] using future

theorem a_continuous_continuation_identifies_the_boundary_lapse
    (spacetime : PolarSpacetime) (profile : Similarity.Profile)
    (readout : Singularity.Readout) (radius : Real) (positiveRadius : 0 < radius)
    (extension : spacetime.ExtendsProfile profile)
    (regular : spacetime.RegularAt (0, radius))
    (boundary : SingularityFields.BoundaryLapseMatches readout profile) :
    spacetime.lapse (0, radius) = readout.boundaryLapse radius := by
  have path : Tendsto (fun remainingTime : Real => (-remainingTime, radius))
      positiveApproach (nhds (0, radius)) := by
    simpa only [neg_zero, nhds_prod_eq] using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).neg.prodMk
      (tendsto_const_nhds : Tendsto (fun _ : Real => radius) positiveApproach (nhds radius)))
  have fieldLimit := regular.2.2.1.continuousAt.tendsto.comp path
  have profileLimit : Tendsto (fun remainingTime => profile.lapse (-remainingTime) radius)
      positiveApproach (nhds (spacetime.lapse (0, radius))) := by
    apply fieldLimit.congr'
    filter_upwards [self_mem_nhdsWithin] with remainingTime positive
    exact (extension (-remainingTime) radius (neg_neg_of_pos positive) positiveRadius).1
  exact tendsto_nhds_unique profileLimit (boundary radius positiveRadius)

theorem propagated_emission_uses_the_selected_boundary_lapse
    (spacetime : PolarSpacetime) (photons : PhotonFamily) (receiverRadius : Real)
    (profile : Similarity.Profile) (readout : Singularity.Readout)
    (propagation : FamilyPropagates spacetime photons receiverRadius)
    (extension : spacetime.ExtendsProfile profile)
    (boundary : SingularityFields.BoundaryLapseMatches readout profile) :
    (endpoints spacetime photons).EmissionMatches readout := by
  filter_upwards [propagation.2, self_mem_nhdsWithin] with radius bound positive
  have regular := (bound.2.1.1 0 (by norm_num)).2.2.1
  rw [bound.2.2.1] at regular
  change spacetime.lapse ((photons radius).position 0) = _
  rw [bound.2.2.1]
  exact a_continuous_continuation_identifies_the_boundary_lapse
    spacetime profile readout radius positive extension regular boundary

def flatSpacetime : PolarSpacetime where
  lapse := fun _ => 1
  radialMetric := fun _ => 1

theorem flat_spacetime_is_regular (point : Point) : flatSpacetime.RegularAt point :=
  ⟨by norm_num [flatSpacetime], by norm_num [flatSpacetime], contDiffAt_const, contDiffAt_const⟩

theorem flat_spacetime_extends_the_precritical_flat_profile (shape : Real -> Real) :
    flatSpacetime.ExtendsProfile (Regularity.flatKinematicProfile shape) := by
  intro time radius negativeTime positiveRadius
  exact ⟨(Regularity.flat_kinematic_profile_has_unit_lapse shape time radius
    ⟨negativeTime, positiveRadius⟩).symm, rfl⟩

def flatPhoton (radius : Real) : RadialPhoton where
  position := fun parameter => ((1 - radius) * parameter, radius + (1 - radius) * parameter)
  coordinateEnergy := fun _ => 1 - radius

theorem flat_photon_propagates (radius : Real) (positive : 0 < radius) (below : radius < 1) :
    (flatPhoton radius).PropagatesIn flatSpacetime := by
  constructor
  · intro parameter inSegment
    refine ⟨?_, by dsimp [flatPhoton]; linarith, flat_spacetime_is_regular _, ?_, ?_⟩
    · dsimp [flatPhoton]
      nlinarith [mul_nonneg (show 0 ≤ 1 - radius by linarith) inSegment.1]
    · simpa [flatPhoton, RadialPhoton.tangent, RadialPhoton.endpointAt,
        Singularity.RadialPhotonEndpoint.outwardPhoton, flatSpacetime] using
        (hasDerivAt_id parameter).const_mul (1 - radius)
    · simpa [flatPhoton, RadialPhoton.tangent, RadialPhoton.endpointAt,
        Singularity.RadialPhotonEndpoint.outwardPhoton, flatSpacetime] using
        ((hasDerivAt_id parameter).const_mul (1 - radius)).const_add radius
  · intro parameter inSegment
    constructor
    · have force : (flatPhoton radius).temporalForce flatSpacetime parameter = 0 := by
        simp [RadialPhoton.temporalForce, timeDerivative,
          PolarSpacetime.timeMetric, PolarSpacetime.radialMetricSquared, flatSpacetime]
      rw [force]
      exact hasDerivAt_const parameter (-(1 - radius))
    · have momentum : (flatPhoton radius).radialMomentum flatSpacetime = fun _ => 1 - radius := by
        funext value
        simp [RadialPhoton.radialMomentum, PolarSpacetime.radialMetricSquared, flatSpacetime,
          flatPhoton, RadialPhoton.tangent, RadialPhoton.endpointAt,
          Singularity.RadialPhotonEndpoint.outwardPhoton]
      have force : (flatPhoton radius).radialForce flatSpacetime parameter = 0 := by
        simp [RadialPhoton.radialForce, radialDerivative,
          PolarSpacetime.timeMetric, PolarSpacetime.radialMetricSquared, flatSpacetime]
      rw [momentum, force]
      exact hasDerivAt_const parameter (1 - radius)

theorem a_future_flat_family_reaches_one_fixed_observer :
    FamilyPropagates flatSpacetime flatPhoton 1 := by
  refine ⟨by norm_num, ?_⟩
  have small : ∀ᶠ radius : Real in positiveApproach, radius < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : Real) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, small] with radius positive below
  exact ⟨below, flat_photon_propagates radius positive below,
    by simp [flatPhoton], by simp [flatPhoton]⟩

/-- A straight null line with a non-affine parameter. Its varying tangent
cannot be the parallel-transported photon momentum in the flat metric. -/
def nonaffinePhoton : RadialPhoton where
  position := fun parameter => (parameter + parameter ^ 2, 1 + (parameter + parameter ^ 2))
  coordinateEnergy := fun parameter => 1 + 2 * parameter

theorem nonaffine_null_kinematics_do_not_supply_photon_transport :
    nonaffinePhoton.KinematicIn flatSpacetime /\
      ¬ nonaffinePhoton.PropagatesIn flatSpacetime := by
  have kinematic : nonaffinePhoton.KinematicIn flatSpacetime := by
    intro parameter inSegment
    refine ⟨?_, ?_, flat_spacetime_is_regular _, ?_, ?_⟩
    · dsimp [nonaffinePhoton]
      nlinarith [sq_nonneg parameter]
    · dsimp [nonaffinePhoton]
      linarith [inSegment.1]
    · change HasDerivAt (fun value => value + value ^ 2) _ parameter
      simpa [nonaffinePhoton, RadialPhoton.tangent, RadialPhoton.endpointAt,
        flatSpacetime, Singularity.RadialPhotonEndpoint.outwardPhoton] using
        (hasDerivAt_id parameter).add ((hasDerivAt_id parameter).pow 2)
    · change HasDerivAt (fun value => 1 + (value + value ^ 2)) _ parameter
      simpa [nonaffinePhoton, RadialPhoton.tangent, RadialPhoton.endpointAt,
        flatSpacetime, Singularity.RadialPhotonEndpoint.outwardPhoton] using
        ((hasDerivAt_id parameter).add ((hasDerivAt_id parameter).pow 2)).const_add 1
  refine ⟨kinematic, ?_⟩
  intro propagation
  have claimed := (propagation.2 0 (by norm_num)).1
  have force : nonaffinePhoton.temporalForce flatSpacetime 0 = 0 := by
    simp [RadialPhoton.temporalForce, timeDerivative,
      PolarSpacetime.timeMetric, PolarSpacetime.radialMetricSquared, flatSpacetime]
  rw [force] at claimed
  have actual : HasDerivAt nonaffinePhoton.timeMomentum (-2) 0 := by
    change HasDerivAt (fun value : Real => -(1 + 2 * value)) (-2) 0
    convert (((hasDerivAt_id (0 : Real)).const_mul 2).const_add 1).neg using 1
    norm_num
  have unequal := actual.unique claimed
  norm_num at unequal

theorem actual_geodesic_transport_does_not_identify_the_selected_profile :
    FamilyPropagates flatSpacetime flatPhoton 1 /\
      ¬ flatSpacetime.ExtendsProfile Similarity.Profile.homotheticNonSolution := by
  refine ⟨a_future_flat_family_reaches_one_fixed_observer, ?_⟩
  intro matching
  have lapse := (matching (-1) (1 / 2) (by norm_num) (by norm_num)).1
  norm_num [flatSpacetime, Similarity.Profile.lapse,
    Similarity.Profile.homotheticNonSolution] at lapse

theorem a_boundary_emission_family_is_not_confined_to_the_precritical_patch :
    flatSpacetime.ExtendsProfile Regularity.centerRegularProfile /\
      FamilyPropagates flatSpacetime flatPhoton 1 /\
      ¬ (∀ᶠ radius in positiveApproach, ((flatPhoton radius).position 1).1 ≤ 0) := by
  refine ⟨flat_spacetime_extends_the_precritical_flat_profile _,
    a_future_flat_family_reaches_one_fixed_observer, ?_⟩
  intro precritical
  have future := reception_from_the_similarity_boundary_requires_future_geometry
    flatSpacetime flatPhoton 1 a_future_flat_family_reaches_one_fixed_observer
  obtain ⟨radius, positive, nonpositive⟩ := (future.and precritical).exists
  exact (not_lt_of_ge nonpositive) positive

theorem the_flat_family_conserves_its_actual_coordinate_energy
    (radius : Real) (positive : 0 < radius) (below : radius < 1) :
    (flatPhoton radius).coordinateEnergy 1 = (flatPhoton radius).coordinateEnergy 0 := by
  apply (flatPhoton radius).stationary_geometry_conserves_the_actual_coordinate_energy
    flatSpacetime (flat_photon_propagates radius positive below)
  intro parameter inSegment
  constructor <;> simp [timeDerivative, PolarSpacetime.timeMetric,
    PolarSpacetime.radialMetricSquared, flatSpacetime]

end
end PhysicsLogic.Papers.EvansColeman1994.PhotonPropagation
