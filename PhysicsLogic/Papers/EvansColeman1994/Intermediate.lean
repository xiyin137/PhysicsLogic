import PhysicsLogic.Papers.EvansColeman1994.Similarity

/-!
# Evans-Coleman Intermediate Asymptotics

Original gr-qc/9402041v1, the rarefaction/intermediate-asymptotics paragraphs
and Fig. 4: compare evolving metric and fluid fields with the local similarity
profile over a finite range, then observe breakdown. The departure scale is
reported approximately, and a substantial separation of scales is required.
Precisely critical persistence is a separate limiting claim, not a consequence
of the finite numerical comparison. All examples below test these logical
distinctions; none is asserted to solve the Einstein-fluid equations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EvansColeman1994.Intermediate

noncomputable section

open Filter Topology

structure ScaleWindow where
  initial : Real
  departure : Real
  separation : Real

namespace ScaleWindow

def Separated (window : ScaleWindow) : Prop :=
  0 < window.departure /\ 0 < window.separation /\ window.separation < 1 /\
    window.departure / window.separation < window.separation * window.initial

def Interior (window : ScaleWindow) (radius : Real) : Prop :=
  window.departure / window.separation < radius /\
    radius < window.separation * window.initial

theorem a_separated_window_has_an_actual_interior_radius
    (window : ScaleWindow) (separation : window.Separated) :
    ∃ radius, window.Interior radius := by
  refine ⟨(window.departure / window.separation + window.separation * window.initial) / 2, ?_⟩
  constructor <;> linarith [separation.2.2.2]

theorem an_interior_radius_is_between_the_two_physical_scales
    (window : ScaleWindow) (separation : window.Separated)
    (radius : Real) (interior : window.Interior radius) :
    0 < window.departure /\ window.departure < radius /\ radius < window.initial := by
  have lowerPositive := div_pos separation.1 separation.2.1
  have radiusPositive : 0 < radius := lt_trans lowerPositive interior.1
  have departureSmall : window.departure < radius * window.separation :=
    (div_lt_iff₀ separation.2.1).mp interior.1
  have initialPositive : 0 < window.initial :=
    (mul_pos_iff_of_pos_left separation.2.1).mp (lt_trans radiusPositive interior.2)
  refine ⟨separation.1, ?_, ?_⟩
  · nlinarith [mul_pos radiusPositive (sub_pos.mpr separation.2.2.1)]
  · nlinarith [interior.2, mul_pos initialPositive (sub_pos.mpr separation.2.2.1)]

end ScaleWindow

structure DepartureFit where
  gap : Real
  coefficient : Real
  exponent : Real
  actualDeparture : Real
  absoluteTolerance : Real

def DepartureFit.Approximate (fit : DepartureFit) : Prop :=
  0 < fit.gap /\ 0 < fit.coefficient /\ 0 < fit.exponent /\ 0 < fit.actualDeparture /\
    Similarity.Within fit.absoluteTolerance fit.actualDeparture
      (fit.coefficient * fit.gap ^ fit.exponent)

inductive Observable
  | radialMetric
  | radialVelocity
  | scaledDensity
  | lapseProfile
  deriving DecidableEq, Fintype

structure Evolution where
  radialMetric : Real -> Real -> Real
  radialVelocity : Real -> Real -> Real
  density : Real -> Real -> Real
  lapse : Real -> Real -> Real

def profileObservable (profile : Similarity.Profile) (observable : Observable)
    (coordinate : Real) : Real :=
  match observable with
  | .radialMetric => profile.radialMetric coordinate
  | .radialVelocity => profile.radialVelocity coordinate
  | .scaledDensity => profile.scaledDensity coordinate
  | .lapseProfile => profile.lapseProfile coordinate

/-- Dimensionless observations reconstructed from the physical fields at each point. -/
def Evolution.observable (evolution : Evolution) (profile : Similarity.Profile)
    (observable : Observable) (time radius : Real) : Real :=
  match observable with
  | .radialMetric => evolution.radialMetric time radius
  | .radialVelocity => evolution.radialVelocity time radius
  | .scaledDensity => 4 * Real.pi * radius ^ 2 * evolution.density time radius
  | .lapseProfile => time * evolution.lapse time radius / (profile.index * radius)

def discrepancy (evolution : Evolution) (profile : Similarity.Profile)
    (observable : Observable) (time radius : Real) : Real :=
  evolution.observable profile observable time radius -
    profileObservable profile observable (profile.coordinate time radius)

def FiniteAgreement (evolution : Evolution) (profile : Similarity.Profile)
    (window : ScaleWindow) (samples : Finset (Real × Real))
    (tolerance : Observable -> Real) : Prop :=
  profile.ParameterDomain /\ window.Separated /\ samples.Nonempty /\
    (forall observable, 0 ≤ tolerance observable) /\
    ∀ point ∈ samples,
      Similarity.Profile.CollapsePoint point.1 point.2 /\ window.Interior point.2 /\
        forall observable, |discrepancy evolution profile observable point.1 point.2| ≤
          tolerance observable

def LaterDeparture (evolution : Evolution) (profile : Similarity.Profile)
    (samples : Finset (Real × Real)) (tolerance : Observable -> Real) : Prop :=
  ∃ point : Real × Real, Similarity.Profile.CollapsePoint point.1 point.2 /\
    (∀ earlier ∈ samples, earlier.1 < point.1) /\
    ∃ observable, tolerance observable < |discrepancy evolution profile observable point.1 point.2|

def CriticalApproach (path : Real -> Real × Real) : Prop :=
  Tendsto (fun parameter => (path parameter).1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) /\
    Tendsto (fun parameter => (path parameter).2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) /\
    ∀ᶠ parameter in nhdsWithin 0 (Set.Ioi 0),
      Similarity.Profile.CollapsePoint (path parameter).1 (path parameter).2

/-- Even this single-path condition is weaker than full precisely-critical persistence. -/
def AgreementAlong (evolution : Evolution) (profile : Similarity.Profile)
    (path : Real -> Real × Real) : Prop :=
  forall observable, Tendsto
    (fun parameter => discrepancy evolution profile observable (path parameter).1 (path parameter).2)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- An evolution with a smooth metric perturbation vanishing at two sample times. -/
def finitelyMatchingEvolution : Evolution where
  radialMetric := fun time _ => 1 + (time + 1) ^ 2 * (time + 2) ^ 2
  radialVelocity := fun _ _ => 0
  density := Similarity.Profile.homotheticNonSolution.density
  lapse := Similarity.Profile.homotheticNonSolution.lapse

def comparisonWindow : ScaleWindow where
  initial := 100
  departure := 1 / 100
  separation := 1 / 10

def comparisonSamples : Finset (Real × Real) := {(-2, 2), (-1, 1)}

def criticalRay (parameter : Real) : Real × Real := (-parameter, parameter)

set_option backward.isDefEq.respectTransparency false in
theorem two_exact_sample_comparisons_have_a_later_physical_field_discrepancy :
    FiniteAgreement finitelyMatchingEvolution Similarity.Profile.homotheticNonSolution
        comparisonWindow comparisonSamples (fun _ => 0) /\
      LaterDeparture finitelyMatchingEvolution Similarity.Profile.homotheticNonSolution
        comparisonSamples (fun _ => 0) := by
  constructor
  · refine ⟨by norm_num [Similarity.Profile.ParameterDomain,
        Similarity.Profile.homotheticNonSolution], ?_, ?_, fun _ => le_rfl, ?_⟩
    · norm_num [ScaleWindow.Separated, comparisonWindow]
    · exact ⟨(-1, 1), by simp [comparisonSamples]⟩
    · intro point member
      simp only [comparisonSamples, Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl
      all_goals refine ⟨by norm_num [Similarity.Profile.CollapsePoint],
        by norm_num [ScaleWindow.Interior, comparisonWindow], ?_⟩
      all_goals intro observable
      all_goals cases observable
      all_goals norm_num [discrepancy, Evolution.observable, profileObservable,
        finitelyMatchingEvolution, Similarity.Profile.homotheticNonSolution,
        Similarity.Profile.density, Similarity.Profile.lapse, Real.pi_ne_zero]
      all_goals field_simp [Real.pi_ne_zero]
      all_goals norm_num
  · refine ⟨(-1 / 8, 1 / 8), by norm_num [Similarity.Profile.CollapsePoint], ?_,
      Observable.radialMetric, ?_⟩
    · intro point member
      simp only [comparisonSamples, Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl <;> norm_num
    · norm_num [discrepancy, Evolution.observable, profileObservable,
        finitelyMatchingEvolution, Similarity.Profile.homotheticNonSolution]

set_option backward.isDefEq.respectTransparency false in
theorem exact_finite_agreement_does_not_establish_critical_persistence :
    CriticalApproach criticalRay /\
      FiniteAgreement finitelyMatchingEvolution Similarity.Profile.homotheticNonSolution
        comparisonWindow comparisonSamples (fun _ => 0) /\
      ¬ AgreementAlong finitelyMatchingEvolution Similarity.Profile.homotheticNonSolution
        criticalRay := by
  refine ⟨?_, two_exact_sample_comparisons_have_a_later_physical_field_discrepancy.1, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa [criticalRay] using
        (tendsto_nhdsWithin_of_tendsto_nhds (continuous_neg.tendsto (0 : Real)))
    · exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    · filter_upwards [self_mem_nhdsWithin] with parameter positive
      exact ⟨neg_neg_of_pos positive, positive⟩
  · intro persistence
    have purported := persistence Observable.radialMetric
    have actual : Tendsto
        (fun parameter => discrepancy finitelyMatchingEvolution
          Similarity.Profile.homotheticNonSolution Observable.radialMetric
          (criticalRay parameter).1 (criticalRay parameter).2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 4) := by
      have polynomial : Continuous (fun parameter : Real =>
          1 + (-parameter + 1) ^ 2 * (-parameter + 2) ^ 2 - 1) := by fun_prop
      convert (tendsto_nhdsWithin_of_tendsto_nhds (polynomial.tendsto 0)) using 1
      norm_num [discrepancy, Evolution.observable, profileObservable, criticalRay,
        finitelyMatchingEvolution, Similarity.Profile.homotheticNonSolution]
    have impossible := tendsto_nhds_unique actual purported
    norm_num at impossible

theorem bare_ordering_does_not_supply_a_well_separated_similarity_window :
    (0 : Real) < 1 /\ (1 : Real) < 2 /\ (2 : Real) < 3 /\
      ¬ ScaleWindow.Separated ⟨3, 1, 1 / 10⟩ := by
  norm_num [ScaleWindow.Separated]

theorem a_controlled_departure_scale_need_not_equal_the_fitted_power_law :
    DepartureFit.Approximate ⟨1 / 4, 2, 1, 3 / 5, 1 / 10⟩ /\
      (3 / 5 : Real) ≠ 2 * (1 / 4 : Real) ^ (1 : Real) := by
  norm_num [DepartureFit.Approximate, Similarity.Within]

/-- Shrinking at fixed positive similarity coordinate. -/
def similarityRay (profile : Similarity.Profile) (coordinate parameter : Real) : Real × Real :=
  (-parameter, profile.scale * parameter ^ profile.index * coordinate)

/-- Pointwise convergence of all four dimensionless fields at every fixed xi>0.
The Letter supplies no uniform convergence estimate or topology; this states
the fixed-profile content without adding uniform convergence over xi. -/
def PointwisePersistence (evolution : Evolution) (profile : Similarity.Profile) : Prop :=
  profile.ParameterDomain /\
    ∀ coordinate, 0 < coordinate -> AgreementAlong evolution profile (similarityRay profile coordinate)

structure ContinuationFamily where
  fieldsAt : Real -> Evolution
  profile : Similarity.Profile
  criticalStrength : Real
  neighborhoodRadius : Real

/-- The source's "only precisely-critical" claim, scoped to a nonempty positive
strength neighborhood. Both existence and necessity are independent of finite data. -/
def ContinuationFamily.OnlyCriticalPersists (family : ContinuationFamily) : Prop :=
  0 < family.neighborhoodRadius /\ family.neighborhoodRadius < family.criticalStrength /\
    PointwisePersistence (family.fieldsAt family.criticalStrength) family.profile /\
    ∀ strength, |strength - family.criticalStrength| < family.neighborhoodRadius ->
      PointwisePersistence (family.fieldsAt strength) family.profile -> strength = family.criticalStrength

theorem ContinuationFamily.noncritical_persistence_is_excluded
    (family : ContinuationFamily) (continuation : family.OnlyCriticalPersists)
    (strength : Real) (nearby : |strength - family.criticalStrength| < family.neighborhoodRadius)
    (different : strength ≠ family.criticalStrength) :
    ¬ PointwisePersistence (family.fieldsAt strength) family.profile := by
  intro persistent
  exact different (continuation.2.2.2 strength nearby persistent)

theorem similarity_rays_really_approach_the_critical_point
    (profile : Similarity.Profile) (parameters : profile.ParameterDomain)
    (coordinate : Real) (positiveCoordinate : 0 < coordinate) :
    CriticalApproach (similarityRay profile coordinate) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [similarityRay] using
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_neg.tendsto (0 : Real)))
  · have powerLimit : Tendsto (fun parameter : Real => parameter ^ profile.index)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [Real.zero_rpow parameters.1.ne'] using
        (tendsto_nhdsWithin_of_tendsto_nhds
          (Real.continuousAt_rpow_const 0 profile.index (Or.inr parameters.1.le)).tendsto)
    simpa [similarityRay] using (tendsto_const_nhds.mul powerLimit).mul_const coordinate
  · filter_upwards [self_mem_nhdsWithin] with parameter positive
    have positiveParameter : 0 < parameter := positive
    exact ⟨neg_neg_of_pos positiveParameter,
      mul_pos (mul_pos parameters.2 (Real.rpow_pos_of_pos positiveParameter _)) positiveCoordinate⟩

def Evolution.ofProfile (profile : Similarity.Profile) : Evolution where
  radialMetric := fun time radius => profile.radialMetric (profile.coordinate time radius)
  radialVelocity := fun time radius => profile.radialVelocity (profile.coordinate time radius)
  density := profile.density
  lapse := profile.lapse

theorem similarity_ray_has_the_selected_similarity_coordinate
    (profile : Similarity.Profile) (parameters : profile.ParameterDomain)
    (coordinate parameter : Real) (positive : 0 < parameter) :
    profile.coordinate (similarityRay profile coordinate parameter).1
      (similarityRay profile coordinate parameter).2 = coordinate := by
  dsimp [similarityRay, Similarity.Profile.coordinate]
  simp only [neg_neg]
  field_simp [parameters.2.ne', (Real.rpow_pos_of_pos positive profile.index).ne']

/-- The local limit predicts each rescaled physical field, not just a named residual. -/
theorem pointwise_persistence_gives_rescaled_field_limits
    (evolution : Evolution) (profile : Similarity.Profile)
    (persistence : PointwisePersistence evolution profile)
    (coordinate : Real) (positiveCoordinate : 0 < coordinate) (observable : Observable) :
    Tendsto (fun parameter => evolution.observable profile observable
      (similarityRay profile coordinate parameter).1
      (similarityRay profile coordinate parameter).2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (profileObservable profile observable coordinate)) := by
  have limit := (persistence.2 coordinate positiveCoordinate observable).add_const
    (profileObservable profile observable coordinate)
  simp only [zero_add] at limit
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with parameter positive
  dsimp [discrepancy]
  rw [similarity_ray_has_the_selected_similarity_coordinate profile persistence.1
    coordinate parameter positive]
  exact sub_add_cancel _ _

theorem reconstructing_a_profile_preserves_its_four_observables
    (profile : Similarity.Profile) (parameters : profile.ParameterDomain)
    (time radius : Real) (point : Similarity.Profile.CollapsePoint time radius)
    (observable : Observable) : discrepancy (Evolution.ofProfile profile) profile observable time radius = 0 := by
  cases observable <;>
    dsimp [discrepancy, Evolution.observable, Evolution.ofProfile, profileObservable,
      Similarity.Profile.density, Similarity.Profile.lapse]
  all_goals field_simp [Real.pi_ne_zero, point.1.ne, point.2.ne', parameters.1.ne']
  all_goals ring

/-- Perturb an actual field, not an independently assigned similarity residual. -/
def metricPerturbation (profile : Similarity.Profile) (perturbation : Real -> Real) : Evolution :=
  { Evolution.ofProfile profile with
    radialMetric := fun time radius =>
      profile.radialMetric (profile.coordinate time radius) + perturbation time }

theorem a_metric_perturbation_changes_only_the_metric_observation
    (profile : Similarity.Profile) (parameters : profile.ParameterDomain)
    (perturbation : Real -> Real) (time radius : Real)
    (point : Similarity.Profile.CollapsePoint time radius) (observable : Observable) :
    discrepancy (metricPerturbation profile perturbation) profile observable time radius =
      match observable with | .radialMetric => perturbation time | _ => 0 := by
  have baseline := reconstructing_a_profile_preserves_its_four_observables
    profile parameters time radius point observable
  cases observable <;>
    dsimp [discrepancy, Evolution.observable, metricPerturbation, Evolution.ofProfile,
      profileObservable] at baseline ⊢ <;> linarith

theorem a_vanishing_metric_perturbation_retains_pointwise_profile_persistence
    (profile : Similarity.Profile) (parameters : profile.ParameterDomain)
    (perturbation : Real -> Real)
    (limit : Tendsto (fun parameter => perturbation (-parameter))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    PointwisePersistence (metricPerturbation profile perturbation) profile := by
  refine ⟨parameters, ?_⟩
  intro coordinate positiveCoordinate observable
  have physical := (similarity_rays_really_approach_the_critical_point
    profile parameters coordinate positiveCoordinate).2.2
  have observableLimit : Tendsto
      (fun parameter => match observable with | .radialMetric => perturbation (-parameter) | _ => 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    cases observable
    · exact limit
    all_goals exact tendsto_const_nhds
  apply observableLimit.congr'
  filter_upwards [physical] with parameter point
  have equality := a_metric_perturbation_changes_only_the_metric_observation
    profile parameters perturbation _ _ point observable
  cases observable <;> exact equality.symm

theorem finite_field_agreement_does_not_establish_pointwise_critical_persistence :
    FiniteAgreement finitelyMatchingEvolution Similarity.Profile.homotheticNonSolution
        comparisonWindow comparisonSamples (fun _ => 0) /\
      ¬ PointwisePersistence finitelyMatchingEvolution Similarity.Profile.homotheticNonSolution := by
  refine ⟨two_exact_sample_comparisons_have_a_later_physical_field_discrepancy.1, ?_⟩
  intro persistence
  apply exact_finite_agreement_does_not_establish_critical_persistence.2.2
  have rayEq : similarityRay Similarity.Profile.homotheticNonSolution 1 = criticalRay := by
    funext parameter
    change (-parameter, 1 * parameter ^ (1 : Real) * 1) = (-parameter, parameter)
    simp
  rw [← rayEq]
  exact persistence.2 1 (by norm_num)

def returningPerturbation (time : Real) : Real := time ^ 2 * (time + 1) ^ 2 * (time + 2) ^ 2

def returningEvolution : Evolution :=
  metricPerturbation Similarity.Profile.homotheticNonSolution returningPerturbation

set_option backward.isDefEq.respectTransparency false in
theorem finite_later_departure_does_not_exclude_eventual_profile_convergence :
    FiniteAgreement returningEvolution Similarity.Profile.homotheticNonSolution
        comparisonWindow comparisonSamples (fun _ => 0) /\
      LaterDeparture returningEvolution Similarity.Profile.homotheticNonSolution
        comparisonSamples (fun _ => 0) /\
      PointwisePersistence returningEvolution Similarity.Profile.homotheticNonSolution := by
  have parameters : Similarity.Profile.homotheticNonSolution.ParameterDomain := by
    norm_num [Similarity.Profile.ParameterDomain, Similarity.Profile.homotheticNonSolution]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨parameters, by norm_num [ScaleWindow.Separated, comparisonWindow],
      ⟨(-1, 1), by simp [comparisonSamples]⟩, fun _ => le_rfl, ?_⟩
    intro point member
    simp only [comparisonSamples, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    all_goals refine ⟨by norm_num [Similarity.Profile.CollapsePoint],
      by norm_num [ScaleWindow.Interior, comparisonWindow], ?_⟩
    all_goals intro observable
    all_goals rw [show returningEvolution = metricPerturbation
      Similarity.Profile.homotheticNonSolution returningPerturbation from rfl,
      a_metric_perturbation_changes_only_the_metric_observation _ parameters _ _ _
        (by norm_num [Similarity.Profile.CollapsePoint])]
    all_goals cases observable <;> norm_num [returningPerturbation]
  · refine ⟨(-1 / 8, 1 / 8), by norm_num [Similarity.Profile.CollapsePoint], ?_,
      Observable.radialMetric, ?_⟩
    · intro point member
      simp only [comparisonSamples, Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl <;> norm_num
    · rw [show returningEvolution = metricPerturbation
        Similarity.Profile.homotheticNonSolution returningPerturbation from rfl,
        a_metric_perturbation_changes_only_the_metric_observation _ parameters _ _ _
          (by norm_num [Similarity.Profile.CollapsePoint])]
      norm_num [returningPerturbation]
  · apply a_vanishing_metric_perturbation_retains_pointwise_profile_persistence _ parameters
    have polynomial : Continuous (fun parameter => returningPerturbation (-parameter)) := by
      unfold returningPerturbation
      fun_prop
    simpa [returningPerturbation] using
      (tendsto_nhdsWithin_of_tendsto_nhds (polynomial.tendsto 0))

/-- Keep all finite comparisons and exhibit actual ordered observation events. -/
def WitnessedTransientComparison (evolution : Evolution) (profile : Similarity.Profile)
    (window : ScaleWindow) (samples : Finset (Real × Real))
    (tolerance : Observable -> Real) : Prop :=
  FiniteAgreement evolution profile window samples tolerance /\
    ∃ early ∈ samples, ∃ late : Real × Real,
      Similarity.Profile.CollapsePoint late.1 late.2 /\ early.1 < late.1 /\
      0 < window.departure /\ window.departure < early.2 /\ early.2 < window.initial /\
      ∃ observable, tolerance observable < |discrepancy evolution profile observable late.1 late.2|

theorem finite_comparisons_and_later_departure_exhibit_a_transient_window
    (evolution : Evolution) (profile : Similarity.Profile)
    (window : ScaleWindow) (samples : Finset (Real × Real))
    (tolerance : Observable -> Real)
    (comparison : FiniteAgreement evolution profile window samples tolerance)
    (departure : LaterDeparture evolution profile samples tolerance) :
    WitnessedTransientComparison evolution profile window samples tolerance := by
  obtain ⟨early, member⟩ := comparison.2.2.1
  obtain ⟨late, physical, later, observable, failure⟩ := departure
  have scales := window.an_interior_radius_is_between_the_two_physical_scales
    comparison.2.1 early.2 (comparison.2.2.2.2 early member).2.1
  exact ⟨comparison, early, member, late, physical, later early member,
    scales.1, scales.2.1, scales.2.2, observable, failure⟩

theorem an_approximate_departure_fit_does_not_supply_scale_separation :
    DepartureFit.Approximate ⟨1 / 4, 2, 1, 3 / 5, 1 / 10⟩ /\
      ¬ ScaleWindow.Separated ⟨3, 3 / 5, 1 / 10⟩ := by
  norm_num [DepartureFit.Approximate, Similarity.Within, ScaleWindow.Separated]

theorem a_nonzero_parameter_gap_is_not_exact_criticality (gap : Real) (positive : 0 < gap) :
    gap ≠ 0 := positive.ne'

/-- An inhabited critical-family expectation using actual field functions.
As with the other diagnostics, these are not asserted Einstein-fluid solutions. -/
def isolatedCriticalFamily : ContinuationFamily where
  fieldsAt := fun strength => metricPerturbation Similarity.Profile.homotheticNonSolution
    (fun _ => strength - 2)
  profile := Similarity.Profile.homotheticNonSolution
  criticalStrength := 2
  neighborhoodRadius := 1 / 2

theorem the_only_critical_continuation_expectation_is_inhabited :
    isolatedCriticalFamily.OnlyCriticalPersists := by
  have parameters : Similarity.Profile.homotheticNonSolution.ParameterDomain := by
    norm_num [Similarity.Profile.ParameterDomain, Similarity.Profile.homotheticNonSolution]
  refine ⟨by norm_num [isolatedCriticalFamily], by norm_num [isolatedCriticalFamily], ?_, ?_⟩
  · apply a_vanishing_metric_perturbation_retains_pointwise_profile_persistence _ parameters
    change Tendsto (fun _ : Real => (2 : Real) - 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
    simp
  · intro strength _ persistent
    have physical := (similarity_rays_really_approach_the_critical_point
      Similarity.Profile.homotheticNonSolution parameters 1 (by norm_num)).2.2
    have alleged := persistent.2 1 (by norm_num) Observable.radialMetric
    have actual : Tendsto
        (fun parameter => discrepancy (isolatedCriticalFamily.fieldsAt strength)
          isolatedCriticalFamily.profile Observable.radialMetric
          (similarityRay isolatedCriticalFamily.profile 1 parameter).1
          (similarityRay isolatedCriticalFamily.profile 1 parameter).2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (strength - 2)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [physical] with parameter point
      exact (a_metric_perturbation_changes_only_the_metric_observation
        Similarity.Profile.homotheticNonSolution parameters (fun _ => strength - 2)
        _ _ point Observable.radialMetric).symm
    have equal := tendsto_nhds_unique actual alleged
    change strength = 2
    linarith

/-- Figure 4 observes the radial metric. Other components may be selected in
other comparisons, but agreement of unobserved fields is not inferred. -/
def ObservedAgreement (evolution : Evolution) (profile : Similarity.Profile)
    (window : ScaleWindow) (samples : Finset (Real × Real))
    (observables : Finset Observable) (tolerance : Observable -> Real) : Prop :=
  profile.ParameterDomain /\ window.Separated /\ samples.Nonempty /\ observables.Nonempty /\
    (∀ observable ∈ observables, 0 ≤ tolerance observable) /\
    ∀ point ∈ samples, Similarity.Profile.CollapsePoint point.1 point.2 /\
      window.Interior point.2 /\ ∀ observable ∈ observables,
        |discrepancy evolution profile observable point.1 point.2| ≤ tolerance observable

def ObservedLaterDeparture (evolution : Evolution) (profile : Similarity.Profile)
    (window : ScaleWindow) (samples : Finset (Real × Real)) (observables : Finset Observable)
    (tolerance : Observable -> Real) : Prop :=
  ∃ point : Real × Real, Similarity.Profile.CollapsePoint point.1 point.2 /\
    point.2 = window.departure /\
    (∀ earlier ∈ samples, earlier.1 < point.1) /\ ∃ observable ∈ observables,
      tolerance observable < |discrepancy evolution profile observable point.1 point.2|

def ObservedTransientComparison (evolution : Evolution) (profile : Similarity.Profile)
    (window : ScaleWindow) (samples : Finset (Real × Real))
    (observables : Finset Observable) (tolerance : Observable -> Real) : Prop :=
  ObservedAgreement evolution profile window samples observables tolerance /\
    ∃ early ∈ samples, ∃ late : Real × Real,
      Similarity.Profile.CollapsePoint late.1 late.2 /\ early.1 < late.1 /\
      late.2 = window.departure /\
      0 < window.departure /\ window.departure < early.2 /\ early.2 < window.initial /\
      ∃ observable ∈ observables,
        tolerance observable < |discrepancy evolution profile observable late.1 late.2|

theorem all_field_agreement_restricts_to_observed_components
    (evolution : Evolution) (profile : Similarity.Profile)
    (window : ScaleWindow) (samples : Finset (Real × Real))
    (observables : Finset Observable) (tolerance : Observable -> Real)
    (comparison : FiniteAgreement evolution profile window samples tolerance)
    (nonempty : observables.Nonempty) :
    ObservedAgreement evolution profile window samples observables tolerance := by
  refine ⟨comparison.1, comparison.2.1, comparison.2.2.1, nonempty, ?_, ?_⟩
  · intro observable _
    exact comparison.2.2.2.1 observable
  · intro point member
    have observed := comparison.2.2.2.2 point member
    exact ⟨observed.1, observed.2.1, fun observable _ => observed.2.2 observable⟩

theorem observed_comparisons_and_departure_exhibit_a_transient_window
    (evolution : Evolution) (profile : Similarity.Profile)
    (window : ScaleWindow) (samples : Finset (Real × Real))
    (observables : Finset Observable) (tolerance : Observable -> Real)
    (comparison : ObservedAgreement evolution profile window samples observables tolerance)
    (departure : ObservedLaterDeparture evolution profile window samples observables tolerance) :
    ObservedTransientComparison evolution profile window samples observables tolerance := by
  obtain ⟨early, member⟩ := comparison.2.2.1
  obtain ⟨late, physical, atScale, later, observable, measured, failure⟩ := departure
  have scales := window.an_interior_radius_is_between_the_two_physical_scales
    comparison.2.1 early.2 (comparison.2.2.2.2.2 early member).2.1
  exact ⟨comparison, early, member, late, physical, later early member, atScale,
    scales.1, scales.2.1, scales.2.2, observable, measured, failure⟩

theorem a_metric_perturbation_departure_is_visible_in_the_metric
    (profile : Similarity.Profile) (parameters : profile.ParameterDomain)
    (perturbation : Real -> Real) (window : ScaleWindow)
    (positiveDeparture : 0 < window.departure) (samples : Finset (Real × Real))
    (tolerance : Observable -> Real) (nonnegative : ∀ observable, 0 ≤ tolerance observable)
    (departure : LaterDeparture (metricPerturbation profile perturbation) profile samples tolerance) :
    ObservedLaterDeparture (metricPerturbation profile perturbation) profile window samples
      {.radialMetric} tolerance := by
  obtain ⟨point, physical, later, observable, failure⟩ := departure
  have observation := a_metric_perturbation_changes_only_the_metric_observation
    profile parameters perturbation _ _ physical observable
  cases observable
  · refine ⟨(point.1, window.departure), ⟨physical.1, positiveDeparture⟩, rfl, later,
      .radialMetric, by simp, ?_⟩
    rw [a_metric_perturbation_changes_only_the_metric_observation
      profile parameters perturbation _ _ ⟨physical.1, positiveDeparture⟩]
    simpa only [observation] using failure
  all_goals rw [observation, abs_zero] at failure
  all_goals exact False.elim ((not_lt_of_ge (nonnegative _)) failure)

theorem finite_observed_metric_comparison_does_not_establish_full_persistence :
    ObservedAgreement finitelyMatchingEvolution Similarity.Profile.homotheticNonSolution
      comparisonWindow comparisonSamples {.radialMetric} (fun _ => 0) /\
    ¬ PointwisePersistence finitelyMatchingEvolution Similarity.Profile.homotheticNonSolution := by
  have witness := finite_field_agreement_does_not_establish_pointwise_critical_persistence
  exact ⟨all_field_agreement_restricts_to_observed_components _ _ _ _ _ _ witness.1 (by simp), witness.2⟩

theorem finite_metric_agreement_does_not_solve_the_compared_profile :
    ObservedAgreement finitelyMatchingEvolution Similarity.Profile.homotheticNonSolution
      comparisonWindow comparisonSamples {.radialMetric} (fun _ => 0) /\
    ¬ Similarity.Profile.homotheticNonSolution.RadiationFieldEquations := by
  exact ⟨finite_observed_metric_comparison_does_not_establish_full_persistence.1,
    Similarity.Profile.exact_metric_and_matter_similarity_does_not_solve_the_field_equations.2.2.2.2⟩

theorem finite_observed_departure_allows_return_to_the_profile :
    ObservedAgreement returningEvolution Similarity.Profile.homotheticNonSolution
        comparisonWindow comparisonSamples {.radialMetric} (fun _ => 0) /\
      ObservedLaterDeparture returningEvolution Similarity.Profile.homotheticNonSolution
        comparisonWindow comparisonSamples {.radialMetric} (fun _ => 0) /\
      PointwisePersistence returningEvolution Similarity.Profile.homotheticNonSolution := by
  have witness := finite_later_departure_does_not_exclude_eventual_profile_convergence
  refine ⟨all_field_agreement_restricts_to_observed_components _ _ _ _ _ _ witness.1 (by simp), ?_, witness.2.2⟩
  exact a_metric_perturbation_departure_is_visible_in_the_metric _ witness.1.1 _
    comparisonWindow (by norm_num [comparisonWindow]) _ _
    (fun _ => le_rfl) witness.2.1

/-- Same metric but different scaled density; no Einstein-fluid solution is asserted. -/
def sameMetricDifferentDensity : Evolution :=
  { Evolution.ofProfile Similarity.Profile.homotheticNonSolution with
    density := fun time radius => 2 * Similarity.Profile.homotheticNonSolution.density time radius }

set_option backward.isDefEq.respectTransparency false in
theorem metric_samples_do_not_determine_fluid_samples :
    ObservedAgreement sameMetricDifferentDensity Similarity.Profile.homotheticNonSolution
        comparisonWindow comparisonSamples {.radialMetric} (fun _ => 0) /\
      ¬ FiniteAgreement sameMetricDifferentDensity Similarity.Profile.homotheticNonSolution
        comparisonWindow comparisonSamples (fun _ => 0) := by
  refine ⟨?_, ?_⟩
  · refine ⟨by norm_num [Similarity.Profile.ParameterDomain, Similarity.Profile.homotheticNonSolution],
      by norm_num [ScaleWindow.Separated, comparisonWindow],
      ⟨(-1, 1), by simp [comparisonSamples]⟩, by simp, fun _ _ => le_rfl, ?_⟩
    intro point member
    simp only [comparisonSamples, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    all_goals refine ⟨by norm_num [Similarity.Profile.CollapsePoint],
      by norm_num [ScaleWindow.Interior, comparisonWindow], ?_⟩
    all_goals intro observable measured
    all_goals simp only [Finset.mem_singleton] at measured
    all_goals subst observable
    all_goals simp [discrepancy, Evolution.observable, sameMetricDifferentDensity,
      Evolution.ofProfile, profileObservable]
  · intro full
    have alleged := (full.2.2.2.2 (-1, 1) (by simp [comparisonSamples])).2.2 Observable.scaledDensity
    have actual : discrepancy sameMetricDifferentDensity Similarity.Profile.homotheticNonSolution
        Observable.scaledDensity (-1) 1 = 1 := by
      norm_num [discrepancy, Evolution.observable, sameMetricDifferentDensity, Evolution.ofProfile,
        profileObservable, Similarity.Profile.density, Similarity.Profile.homotheticNonSolution]
      field_simp [Real.pi_ne_zero]
      norm_num
    rw [actual] at alleged
    norm_num at alleged


def exteriorOnlyMismatch : Evolution :=
  { Evolution.ofProfile Similarity.Profile.homotheticNonSolution with
    radialMetric := fun _ radius => if 100 < radius then 2 else 1 }

set_option backward.isDefEq.respectTransparency false in
theorem exterior_discrepancy_is_not_evidence_of_departure_at_the_inner_scale :
    ObservedAgreement exteriorOnlyMismatch Similarity.Profile.homotheticNonSolution
        comparisonWindow comparisonSamples {.radialMetric} (fun _ => 0) /\
      LaterDeparture exteriorOnlyMismatch Similarity.Profile.homotheticNonSolution
        comparisonSamples (fun _ => 0) /\
      ¬ ObservedLaterDeparture exteriorOnlyMismatch Similarity.Profile.homotheticNonSolution
        comparisonWindow comparisonSamples {.radialMetric} (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by norm_num [Similarity.Profile.ParameterDomain, Similarity.Profile.homotheticNonSolution],
      by norm_num [comparisonWindow, ScaleWindow.Separated],
      ⟨(-1, 1), by simp [comparisonSamples]⟩, by simp, fun _ _ => le_rfl, ?_⟩
    intro point member
    simp only [comparisonSamples, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    all_goals refine ⟨by norm_num [Similarity.Profile.CollapsePoint],
      by norm_num [ScaleWindow.Interior, comparisonWindow], ?_⟩
    all_goals intro observable measured
    all_goals simp only [Finset.mem_singleton] at measured
    all_goals subst observable
    all_goals norm_num [discrepancy, Evolution.observable, exteriorOnlyMismatch,
      Evolution.ofProfile, profileObservable, Similarity.Profile.homotheticNonSolution]
  · refine ⟨(-1 / 8, 101), by norm_num [Similarity.Profile.CollapsePoint], ?_, .radialMetric, ?_⟩
    · intro point member
      simp only [comparisonSamples, Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl <;> norm_num
    · norm_num [discrepancy, Evolution.observable, exteriorOnlyMismatch, profileObservable,
        Similarity.Profile.homotheticNonSolution]
  · rintro ⟨point, _physical, atScale, _later, observable, measured, failure⟩
    simp only [Finset.mem_singleton] at measured
    subst observable
    rw [atScale] at failure
    norm_num [discrepancy, Evolution.observable, exteriorOnlyMismatch, profileObservable,
      Similarity.Profile.homotheticNonSolution, comparisonWindow] at failure

end
end PhysicsLogic.Papers.EvansColeman1994.Intermediate
