import PhysicsLogic.Papers.EvansColeman1994.Similarity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac

/-!
# Evans-Coleman Singularity Limits

Original gr-qc/9402041v1: the paragraph following the regularity construction
gives R_{mu nu} R^{mu nu}=(256/3) pi^2 rho^2 ~ T^(-4). The final paragraph
gives alpha ~ r^(1-1/n), while qualifying nakedness and measure-zero claims.

This module separates the imported density/curvature and lapse asymptotics
from their checked limit consequences. The density scaling is a reconstructed
calculation input motivated by the similarity ansatz and central proper time,
not a mathematical calculation proved by the Letter. Remaining proper time
tau=-T approaches zero from above. No single positive curvature measurement
stands in for divergence, and no lapse normalization is fixed to one.

The final lapse/redshift sentence is reconstructed below using radial photon
endpoints and coordinate-stationary observers. Measured frequency is -g(u,k).
A separate sufficient condition controls coordinate-energy transfer and the
receiving lapse. No conserved energy or null-geodesic connection is inferred
from endpoint kinematics; verifying propagation in the actual solution remains
an open obligation, rather than a conclusion of this formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EvansColeman1994.Singularity

noncomputable section

open Filter Topology

def positiveApproach : Filter Real := nhdsWithin 0 (Set.Ioi 0)

instance : NeBot positiveApproach := by
  dsimp [positiveApproach]
  infer_instance

def radiationRicciCoefficient : Real := (256 / 3 : Real) * Real.pi ^ 2

/-- Data needed to state a measure-zero expectation precisely; not supplied by the Letter. -/
structure CriticalSetMeasureReadout (Data : Type*) where
  measurableSpace : MeasurableSpace Data
  referenceMeasure : @MeasureTheory.Measure Data measurableSpace
  criticalSet : Set Data

def CriticalSetMeasureReadout.HasZeroMeasure {Data : Type*}
    (readout : CriticalSetMeasureReadout Data) : Prop :=
  letI := readout.measurableSpace
  readout.referenceMeasure readout.criticalSet = 0

theorem radiation_ricci_coefficient_is_positive : 0 < radiationRicciCoefficient := by
  unfold radiationRicciCoefficient
  positivity

structure Readout where
  centralDensity : Real -> Real
  ricciSquare : Real -> Real
  boundaryLapse : Real -> Real
  similarityIndex : Real

namespace Readout

def DensityScaling (readout : Readout) (amplitude : Real) : Prop :=
  0 < amplitude /\
    Tendsto (fun properTime => properTime ^ 2 * readout.centralDensity properTime)
      positiveApproach (nhds amplitude)

/-- A local geometric calculation input; it does not assert divergence itself. -/
def RadiationCurvatureIdentity (readout : Readout) : Prop :=
  ∀ᶠ properTime in positiveApproach,
    readout.ricciSquare properTime =
      radiationRicciCoefficient * readout.centralDensity properTime ^ 2

def CurvatureDiverges (readout : Readout) : Prop :=
  Tendsto readout.ricciSquare positiveApproach atTop

def LapseAsymptotics (readout : Readout) (amplitude : Real) : Prop :=
  0 < amplitude /\
    Tendsto (fun radius => readout.boundaryLapse radius /
      radius ^ Similarity.lapseExponentFromIndex readout.similarityIndex)
      positiveApproach (nhds amplitude)

def LapseVanishes (readout : Readout) : Prop :=
  Tendsto readout.boundaryLapse positiveApproach (nhds 0)

def UnitNormalizedLapse (readout : Readout) : Prop :=
  ∀ radius, 0 < radius -> readout.boundaryLapse radius =
    radius ^ Similarity.lapseExponentFromIndex readout.similarityIndex

theorem density_scaling_and_the_curvature_identity_force_divergence
    (readout : Readout) (amplitude : Real)
    (scaling : readout.DensityScaling amplitude)
    (identity : readout.RadiationCurvatureIdentity) : readout.CurvatureDiverges := by
  have normalized : Tendsto
      (fun properTime => radiationRicciCoefficient *
        (properTime ^ 2 * readout.centralDensity properTime) ^ 2)
      positiveApproach (nhds (radiationRicciCoefficient * amplitude ^ 2)) :=
    tendsto_const_nhds.mul (scaling.2.pow 2)
  have coefficientPositive : 0 < radiationRicciCoefficient * amplitude ^ 2 :=
    mul_pos radiation_ricci_coefficient_is_positive (sq_pos_of_pos scaling.1)
  have inverseFourth : Tendsto (fun properTime : Real => properTime⁻¹ ^ 4)
      positiveApproach atTop :=
    (tendsto_pow_atTop (by decide : (4 : Nat) ≠ 0)).comp tendsto_inv_nhdsGT_zero
  have productLimit := normalized.pos_mul_atTop coefficientPositive inverseFourth
  apply productLimit.congr'
  filter_upwards [identity, self_mem_nhdsWithin] with properTime curvature positive
  have nonzero : properTime ≠ 0 := ne_of_gt positive
  rw [curvature]
  field_simp [nonzero]

theorem a_positive_lapse_exponent_forces_the_actual_lapse_to_zero
    (readout : Readout) (amplitude : Real)
    (aboveOne : 1 < readout.similarityIndex)
    (asymptotics : readout.LapseAsymptotics amplitude) : readout.LapseVanishes := by
  have positiveExponent := Similarity.an_index_above_one_has_a_positive_lapse_exponent
    readout.similarityIndex aboveOne
  have powerLimit : Tendsto
      (fun radius : Real => radius ^ Similarity.lapseExponentFromIndex readout.similarityIndex)
      positiveApproach (nhds 0) := by
    simpa only [Real.zero_rpow positiveExponent.ne'] using
      (tendsto_nhdsWithin_of_tendsto_nhds
        (Real.continuousAt_rpow_const 0
          (Similarity.lapseExponentFromIndex readout.similarityIndex)
          (Or.inr positiveExponent.le)).tendsto :
        Tendsto (fun radius : Real =>
          radius ^ Similarity.lapseExponentFromIndex readout.similarityIndex)
          positiveApproach (nhds (0 ^ Similarity.lapseExponentFromIndex readout.similarityIndex)))
  have productLimit := asymptotics.2.mul powerLimit
  rw [mul_zero] at productLimit
  apply productLimit.congr'
  filter_upwards [self_mem_nhdsWithin] with radius positive
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos positive _).ne'

theorem a_calibrated_index_suffices_without_equality_to_the_printed_decimal
    (readout : Readout) (amplitude tolerance : Real)
    (calibration : Similarity.Within tolerance readout.similarityIndex
      Similarity.originalReport.similarityIndex)
    (margin : tolerance < Similarity.originalReport.similarityIndex - 1)
    (asymptotics : readout.LapseAsymptotics amplitude) : readout.LapseVanishes := by
  exact readout.a_positive_lapse_exponent_forces_the_actual_lapse_to_zero amplitude
    (Similarity.calibration_with_a_margin_keeps_the_actual_index_above_one
      _ _ _ calibration margin) asymptotics

end Readout

/-- Bounded constant density obeys the curvature identity but has no singular limit. -/
def boundedCurvature : Readout where
  centralDensity := fun _ => 1
  ricciSquare := fun _ => radiationRicciCoefficient
  boundaryLapse := fun _ => 1
  similarityIndex := 23 / 20

theorem positive_curvature_and_the_radiation_identity_do_not_establish_a_singularity :
    boundedCurvature.RadiationCurvatureIdentity /\
      (forall properTime, 0 < boundedCurvature.ricciSquare properTime) /\
      ¬ boundedCurvature.CurvatureDiverges := by
  refine ⟨?_, ?_, ?_⟩
  · exact Eventually.of_forall (fun _ => by simp [boundedCurvature])
  · intro properTime
    exact radiation_ricci_coefficient_is_positive
  · exact not_tendsto_atTop_of_tendsto_nhds
      (tendsto_const_nhds : Tendsto boundedCurvature.ricciSquare
        positiveApproach (nhds radiationRicciCoefficient))

/-- Only lapse behavior is modeled here; this is not asserted to solve Einstein's equations. -/
def nonunitLapseNormalization : Readout where
  centralDensity := fun _ => 1
  ricciSquare := fun _ => radiationRicciCoefficient
  boundaryLapse := fun radius => 2 * radius ^ (3 / 23 : Real)
  similarityIndex := 23 / 20

theorem calibrated_lapse_scaling_does_not_fix_the_normalization_to_one :
    Similarity.Within (1 / 500) nonunitLapseNormalization.similarityIndex
        Similarity.originalReport.similarityIndex /\
      nonunitLapseNormalization.LapseAsymptotics 2 /\
      nonunitLapseNormalization.LapseVanishes /\
      nonunitLapseNormalization.boundaryLapse 1 ≠ (1 : Real) ^ (3 / 23 : Real) := by
  have asymptotics : nonunitLapseNormalization.LapseAsymptotics 2 := by
    constructor
    · norm_num
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with radius positive
      dsimp [nonunitLapseNormalization, Similarity.lapseExponentFromIndex]
      norm_num
      field_simp [(Real.rpow_pos_of_pos positive (3 / 23)).ne']
  refine ⟨?_, asymptotics, ?_, ?_⟩
  · norm_num [Similarity.Within, Similarity.originalReport, nonunitLapseNormalization]
  · exact nonunitLapseNormalization.a_positive_lapse_exponent_forces_the_actual_lapse_to_zero
      2 (by norm_num [nonunitLapseNormalization]) asymptotics
  · norm_num [nonunitLapseNormalization]

theorem vanishing_lapse_does_not_determine_unit_normalization :
    nonunitLapseNormalization.LapseVanishes /\
      ¬ nonunitLapseNormalization.UnitNormalizedLapse := by
  refine ⟨calibrated_lapse_scaling_does_not_fix_the_normalization_to_one.2.2.1, ?_⟩
  intro normalized
  have unitAtOne := normalized 1 (by norm_num)
  norm_num [nonunitLapseNormalization] at unitAtOne

/-- An inhabited asymptotic readout, not a claimed solution of the fluid/gravity PDEs. -/
def singularLimitModel : Readout where
  centralDensity := fun properTime => 2 / properTime ^ 2
  ricciSquare := fun properTime => radiationRicciCoefficient * (2 / properTime ^ 2) ^ 2
  boundaryLapse := nonunitLapseNormalization.boundaryLapse
  similarityIndex := nonunitLapseNormalization.similarityIndex

theorem the_density_and_lapse_limit_inputs_are_jointly_realizable :
    singularLimitModel.DensityScaling 2 /\
      singularLimitModel.RadiationCurvatureIdentity /\
      singularLimitModel.LapseAsymptotics 2 /\
      singularLimitModel.CurvatureDiverges /\ singularLimitModel.LapseVanishes := by
  have scaling : singularLimitModel.DensityScaling 2 := by
    constructor
    · norm_num
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with properTime positive
      dsimp [singularLimitModel]
      field_simp [(ne_of_gt positive : properTime ≠ 0)]
  have identity : singularLimitModel.RadiationCurvatureIdentity :=
    Eventually.of_forall (fun _ => rfl)
  have lapse : singularLimitModel.LapseAsymptotics 2 :=
    calibrated_lapse_scaling_does_not_fix_the_normalization_to_one.2.1
  refine ⟨scaling, identity, lapse,
    singularLimitModel.density_scaling_and_the_curvature_identity_force_divergence 2 scaling identity,
    ?_⟩
  exact singularLimitModel.a_positive_lapse_exponent_forces_the_actual_lapse_to_zero 2
    (by norm_num [singularLimitModel, nonunitLapseNormalization]) lapse

/-- A one-parameter diagnostic only, not a canonical measure on all Cauchy data.
Selecting a single critical value does not specify which measure is intended. -/
theorem a_single_critical_parameter_is_not_null_for_every_measure :
    MeasureTheory.volume ({0} : Set Real) = 0 /\
      (MeasureTheory.Measure.dirac (0 : Real)) ({0} : Set Real) ≠ 0 := by
  simp

/-- Radial endpoint kinematics in the paper's polar metric. The energy is -k_t,
not an assumed conserved quantity in the time-dependent geometry. -/
structure RadialPhotonEndpoint where
  lapse : Real
  radialMetric : Real
  coordinateEnergy : Real

namespace RadialPhotonEndpoint

def Admissible (point : RadialPhotonEndpoint) : Prop :=
  0 < point.lapse /\ 0 < point.radialMetric /\ 0 < point.coordinateEnergy

def metricPair (point : RadialPhotonEndpoint) (u k : Real × Real) : Real :=
  -(point.lapse ^ 2) * u.1 * k.1 + point.radialMetric ^ 2 * u.2 * k.2

def coordinateStationaryObserver (point : RadialPhotonEndpoint) : Real × Real :=
  (1 / point.lapse, 0)

def outwardPhoton (point : RadialPhotonEndpoint) : Real × Real :=
  (point.coordinateEnergy / point.lapse ^ 2,
    point.coordinateEnergy / (point.lapse * point.radialMetric))

def observedFrequency (point : RadialPhotonEndpoint) : Real :=
  -point.metricPair point.coordinateStationaryObserver point.outwardPhoton

theorem endpoint_kinematics_are_timelike_and_null
    (point : RadialPhotonEndpoint) (physical : point.Admissible) :
    point.metricPair point.coordinateStationaryObserver point.coordinateStationaryObserver = -1 /\
      point.metricPair point.outwardPhoton point.outwardPhoton = 0 /\
      0 < point.coordinateStationaryObserver.1 /\ 0 < point.outwardPhoton.1 := by
  rcases physical with ⟨lapse, radial, energy⟩
  dsimp [metricPair, coordinateStationaryObserver, outwardPhoton]
  refine ⟨?_, ?_, by positivity, by positivity⟩ <;>
    field_simp [lapse.ne', radial.ne'] <;> ring

theorem measured_frequency_is_energy_over_lapse
    (point : RadialPhotonEndpoint) (lapse : point.lapse ≠ 0) :
    point.observedFrequency = point.coordinateEnergy / point.lapse := by
  dsimp [observedFrequency, metricPair, coordinateStationaryObserver, outwardPhoton]
  field_simp [lapse]
  ring

theorem measured_frequency_is_positive
    (point : RadialPhotonEndpoint) (physical : point.Admissible) :
    0 < point.observedFrequency := by
  rw [point.measured_frequency_is_energy_over_lapse physical.1.ne']
  exact div_pos physical.2.2 physical.1

theorem photon_coordinate_energy_is_minus_the_time_covector_component
    (point : RadialPhotonEndpoint) (lapse : point.lapse ≠ 0) :
    -point.metricPair (1, 0) point.outwardPhoton = point.coordinateEnergy := by
  dsimp [metricPair, outwardPhoton]
  field_simp [lapse]
  ring

end RadialPhotonEndpoint

/-- Endpoint data indexed by emission radius. Null-geodesic propagation between
the endpoints is not asserted by the data or derived from a lapse limit. -/
structure ObserverFrequencyFamily where
  emission : Real -> RadialPhotonEndpoint
  reception : Real -> RadialPhotonEndpoint

namespace ObserverFrequencyFamily

def PhysicalEndpoints (family : ObserverFrequencyFamily) : Prop :=
  ∀ᶠ radius in positiveApproach,
    (family.emission radius).Admissible /\ (family.reception radius).Admissible

def EmissionMatches (family : ObserverFrequencyFamily) (readout : Readout) : Prop :=
  ∀ᶠ radius in positiveApproach,
    (family.emission radius).lapse = readout.boundaryLapse radius

def frequencyRatio (family : ObserverFrequencyFamily) (radius : Real) : Real :=
  (family.reception radius).observedFrequency / (family.emission radius).observedFrequency

def redshift (family : ObserverFrequencyFamily) (radius : Real) : Real :=
  (family.emission radius).observedFrequency / (family.reception radius).observedFrequency - 1

def transferFactor (family : ObserverFrequencyFamily) (radius : Real) : Real :=
  ((family.reception radius).coordinateEnergy / (family.emission radius).coordinateEnergy) /
    (family.reception radius).lapse

/-- A sufficient, nondegenerate transport/receiving-clock condition. The Letter
does not calculate it. In particular, coordinate photon energy is not silently
conserved, and the receiving observer is not silently normalized to unit lapse. -/
def TransferControlled (family : ObserverFrequencyFamily) (amplitude : Real) : Prop :=
  0 < amplitude /\ Tendsto family.transferFactor positiveApproach (nhds amplitude)

def FrequencyRatioVanishes (family : ObserverFrequencyFamily) : Prop :=
  Tendsto family.frequencyRatio positiveApproach (nhds 0)

def InfiniteRedshift (family : ObserverFrequencyFamily) : Prop :=
  Tendsto family.redshift positiveApproach atTop

def CoordinateEnergyConserved (family : ObserverFrequencyFamily) : Prop :=
  ∀ᶠ radius in positiveApproach,
    (family.reception radius).coordinateEnergy = (family.emission radius).coordinateEnergy

theorem frequency_ratio_factors_into_emission_lapse_and_transport
    (family : ObserverFrequencyFamily) (physical : family.PhysicalEndpoints) :
    ∀ᶠ radius in positiveApproach,
      family.frequencyRatio radius = (family.emission radius).lapse * family.transferFactor radius := by
  filter_upwards [physical] with radius endpoints
  dsimp [frequencyRatio, transferFactor]
  rw [(family.reception radius).measured_frequency_is_energy_over_lapse endpoints.2.1.ne',
    (family.emission radius).measured_frequency_is_energy_over_lapse endpoints.1.1.ne']
  field_simp

theorem a_vanishing_lapse_and_controlled_transfer_give_observed_infinite_redshift
    (family : ObserverFrequencyFamily) (readout : Readout) (amplitude : Real)
    (physical : family.PhysicalEndpoints) (matched : family.EmissionMatches readout)
    (lapse : readout.LapseVanishes) (transfer : family.TransferControlled amplitude) :
    family.FrequencyRatioVanishes /\ family.InfiniteRedshift := by
  have ratioLimit : family.FrequencyRatioVanishes := by
    have limit := lapse.mul transfer.2
    rw [zero_mul] at limit
    apply limit.congr'
    filter_upwards [family.frequency_ratio_factors_into_emission_lapse_and_transport physical,
      matched] with radius factor matching
    rw [factor, matching]
  have positive : ∀ᶠ radius in positiveApproach, 0 < family.frequencyRatio radius := by
    filter_upwards [physical] with radius endpoints
    exact div_pos ((family.reception radius).measured_frequency_is_positive endpoints.2)
      ((family.emission radius).measured_frequency_is_positive endpoints.1)
  have oneSided : Tendsto family.frequencyRatio positiveApproach (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ratioLimit, positive⟩
  have inverseLimit := tendsto_inv_nhdsGT_zero.comp oneSided
  refine ⟨ratioLimit, ?_⟩
  simpa only [Function.comp_def, frequencyRatio, inv_div, redshift] using
    (Filter.tendsto_atTop_add_const_right positiveApproach (-1 : Real) inverseLimit)

end ObserverFrequencyFamily

/-- Nonunit clock and energy transfer. This is an endpoint consistency model,
not a claimed Einstein-fluid solution or integrated photon trajectory. -/
def steadyTransfer : ObserverFrequencyFamily where
  emission := fun radius => ⟨nonunitLapseNormalization.boundaryLapse radius, 1, 2⟩
  reception := fun _ => ⟨3, 1, 4⟩

theorem controlled_observer_redshift_inputs_are_jointly_realizable :
    steadyTransfer.PhysicalEndpoints /\
      steadyTransfer.EmissionMatches nonunitLapseNormalization /\
      steadyTransfer.TransferControlled (2 / 3) /\
      steadyTransfer.FrequencyRatioVanishes /\ steadyTransfer.InfiniteRedshift := by
  have physical : steadyTransfer.PhysicalEndpoints := by
    filter_upwards [self_mem_nhdsWithin] with radius positive
    have positiveRadius : 0 < radius := positive
    dsimp [steadyTransfer, RadialPhotonEndpoint.Admissible, nonunitLapseNormalization]
    exact ⟨⟨by positivity, by norm_num, by norm_num⟩, by norm_num⟩
  have matched : steadyTransfer.EmissionMatches nonunitLapseNormalization :=
    Eventually.of_forall (fun _ => rfl)
  have transfer : steadyTransfer.TransferControlled (2 / 3) := by
    refine ⟨by norm_num, ?_⟩
    change Tendsto (fun _ : Real => (4 / 2 : Real) / 3) positiveApproach (nhds (2 / 3))
    norm_num
  exact ⟨physical, matched, transfer,
    steadyTransfer.a_vanishing_lapse_and_controlled_transfer_give_observed_infinite_redshift
      nonunitLapseNormalization (2 / 3) physical matched
      vanishing_lapse_does_not_determine_unit_normalization.1 transfer⟩

/-- Diverging coordinate-energy transfer cancels the emitting-lapse suppression. -/
def uncontrolledTransfer : ObserverFrequencyFamily where
  emission := fun radius =>
    ⟨nonunitLapseNormalization.boundaryLapse radius, 1,
      nonunitLapseNormalization.boundaryLapse radius⟩
  reception := fun _ => ⟨1, 1, 1⟩

/-- Even equal endpoint coordinate energies do not fix the receiving clock. -/
def collapsingReceivingClock : ObserverFrequencyFamily where
  emission := fun radius => ⟨nonunitLapseNormalization.boundaryLapse radius, 1, 1⟩
  reception := fun radius => ⟨nonunitLapseNormalization.boundaryLapse radius, 1, 1⟩

theorem a_vanishing_lapse_does_not_alone_give_observed_redshift :
    nonunitLapseNormalization.LapseVanishes /\
      uncontrolledTransfer.PhysicalEndpoints /\
      uncontrolledTransfer.EmissionMatches nonunitLapseNormalization /\
      ¬ uncontrolledTransfer.FrequencyRatioVanishes := by
  have physical : uncontrolledTransfer.PhysicalEndpoints := by
    filter_upwards [self_mem_nhdsWithin] with radius positive
    have positiveRadius : 0 < radius := positive
    dsimp [uncontrolledTransfer, RadialPhotonEndpoint.Admissible, nonunitLapseNormalization]
    exact ⟨⟨by positivity, by norm_num, by positivity⟩, by norm_num⟩
  refine ⟨vanishing_lapse_does_not_determine_unit_normalization.1, physical,
    Eventually.of_forall (fun _ => rfl), ?_⟩
  have ratioOne : Tendsto uncontrolledTransfer.frequencyRatio positiveApproach (nhds 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [physical] with radius endpoints
    dsimp [ObserverFrequencyFamily.frequencyRatio]
    rw [(uncontrolledTransfer.reception radius).measured_frequency_is_energy_over_lapse
        endpoints.2.1.ne',
      (uncontrolledTransfer.emission radius).measured_frequency_is_energy_over_lapse
        endpoints.1.1.ne']
    have nonzero : nonunitLapseNormalization.boundaryLapse radius ≠ 0 := endpoints.1.1.ne'
    simp [uncontrolledTransfer, nonzero]
  intro zeroLimit
  exact one_ne_zero (tendsto_nhds_unique ratioOne zeroLimit)

theorem conserved_coordinate_energy_still_requires_receiving_clock_control :
    nonunitLapseNormalization.LapseVanishes /\
      collapsingReceivingClock.PhysicalEndpoints /\
      collapsingReceivingClock.EmissionMatches nonunitLapseNormalization /\
      collapsingReceivingClock.CoordinateEnergyConserved /\
      ¬ collapsingReceivingClock.FrequencyRatioVanishes := by
  have physical : collapsingReceivingClock.PhysicalEndpoints := by
    filter_upwards [self_mem_nhdsWithin] with radius positive
    have positiveRadius : 0 < radius := positive
    have endpoint : (collapsingReceivingClock.emission radius).Admissible := by
      dsimp [collapsingReceivingClock, RadialPhotonEndpoint.Admissible, nonunitLapseNormalization]
      exact ⟨by positivity, by norm_num, by norm_num⟩
    exact ⟨endpoint, endpoint⟩
  refine ⟨vanishing_lapse_does_not_determine_unit_normalization.1, physical,
    Eventually.of_forall (fun _ => rfl), Eventually.of_forall (fun _ => rfl), ?_⟩
  have ratioOne : Tendsto collapsingReceivingClock.frequencyRatio positiveApproach (nhds 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [physical] with radius endpoints
    exact (div_self ((collapsingReceivingClock.emission radius).measured_frequency_is_positive
      endpoints.1).ne').symm
  intro zeroLimit
  exact one_ne_zero (tendsto_nhds_unique ratioOne zeroLimit)


end
end PhysicsLogic.Papers.EvansColeman1994.Singularity
