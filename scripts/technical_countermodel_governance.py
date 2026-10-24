#!/usr/bin/env python3
"""Validate structured, physically discriminating technical countermodels."""

from __future__ import annotations

import json
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]
MANIFEST_PATH = ROOT / "scripts" / "technical_countermodel_governance.json"
SCHEMA_VERSION = 1
EXPECTED_PHYSICAL_TARGETS = {
    "EquilibriumExcitationResponse.lean":
        "statistics_normalization_and_tensor_geometry_are_observable",
    "SpinOrbitShellClosure.lean":
        (
            "nuclear_shell_sources_distinguish_square_well_oscillator_magic_"
            "counts_evidence_and_scope"
        ),
    "ExactRegulatedScaleFlow.lean":
        (
            "regulated_flow_sources_distinguish_sharp_shell_legendre_trace_"
            "endpoints_projections_and_scope"
        ),
    "EquilibriumNoiseDissipation.lean":
        "frequency_noise_roles_distinguish_systems_temperatures_frequencies_values_and_controls",
    "StandardCandleAccelerationInference.lean":
        (
            "standard_candle_sources_distinguish_historical_samples_"
            "likelihoods_fits_uncertainties_and_scope"
        ),
    "CriticalCollapseScaling.lean":
        (
            "critical_collapse_sources_distinguish_scalar_echoes_radiation_"
            "homothety_horizon_normalization_and_scope"
        ),
    "ThermalDragBrownianTransport.lean":
        (
            "brownian_sources_distinguish_osmotic_stokes_gaussian_"
            "collision_persistence_and_scope"
        ),
    "LowEnergyEffectiveRangeReduction.lean":
        (
            "effective_range_sources_distinguish_radial_identity_stationary_"
            "error_coulomb_shapes_and_scope"
        ),
    "GappedBandHallQuantization.lean":
        (
            "gapped_hall_sources_distinguish_magnetic_bloch_diophantine_"
            "zero_flux_dirac_streda_and_scope"
        ),
    "OperationalErrorDisturbance.lean":
        (
            "operational_measurement_sources_distinguish_microscope_recoil_"
            "ozawa_correlation_and_precision_scope"
        ),
    "ThinViscousBoundaryLayerReduction.lean":
        (
            "boundary_layer_sources_distinguish_prandtl_vorticity_suction_"
            "blasius_curvature_similarity_drag_and_scope"
        ),
    "SelfGravitatingEquilibriumMassLimit.lean":
        (
            "stellar_sources_distinguish_composition_polytropes_"
            "relativistic_turning_points_and_scope"
        ),
    "TransverseMeissnerScreening.lean":
        (
            "meissner_sources_distinguish_london_coherence_ward_collective_"
            "gauge_plasma_and_scope"
        ),
    "ExactQuantumErrorRecovery.lean":
        (
            "exact_recovery_distinguishes_nested_dual_codes_cosets_nocloning_"
            "syndromes_environment_and_source_scope"
        ),
    "RandomDisplacementDiffusion.lean":
        (
            "diffusion_sources_distinguish_gaussian_osmotic_persistence_"
            "hubble_noise_and_volume_branching"
        ),
    "GravitationalFrequencyShift.lean":
        (
            "gravitational_redshift_sources_distinguish_acceleration_"
            "potential_metric_clocks_and_open_evidence"
        ),
    "CongruenceFocusing.lean":
        (
            "focusing_sources_distinguish_timelike_volume_null_optics_"
            "global_reductio_and_scope"
        ),
    "Entanglement.lean":
        (
            "entanglement_distinguishes_three_qubit_tangles_old_hole_"
            "purification_vacuum_and_conditional_firewalls"
        ),
    "LinearResponseTransport.lean":
        (
            "linear_response_sources_distinguish_retarded_convolution_"
            "thermal_traces_spectral_tensors_and_scope"
        ),
    "HomogeneousCosmicExpansion.lean":
        (
            "cosmic_sources_distinguish_root_branches_periodic_time_"
            "redshift_nebular_rates_and_scope"
        ),
    "DensityFunctional.lean":
        (
            "density_functionals_distinguish_nondegenerate_reductio_fixed_"
            "sectors_auxiliary_orbitals_and_local_scope"
        ),
    "DensityPotentialGaugeDetermination.lean":
        (
            "density_potential_sources_distinguish_static_constants_time_"
            "gauges_equation_six_and_open_scope"
        ),
    "CanonicalGibbsNormalization.lean":
        (
            "canonical_gibbs_sources_distinguish_jaynes_discrete_inference_"
            "metropolis_configuration_integrals_and_open_scope"
        ),
    "IncompressibleVelocityCorrelation.lean":
        (
            "incompressible_velocity_sources_distinguish_kolmogorov_radial_"
            "derivatives_fns_fourier_projectors_and_open_regimes"
        ),
    "LargeComponentSphericalCorrespondence.lean":
        (
            "spherical_sources_distinguish_stanley_noncritical_constraints_"
            "wegner_critical_indices_and_open_limit_orders"
        ),
    "MetricConnectionCurvature.lean":
        (
            "metric_curvature_sources_distinguish_einstein_riemann_"
            "contraction_rosen_flat_difference_and_open_background_scope"
        ),
    "BogoliubovParticleProduction.lean":
        (
            "curved_particle_sources_distinguish_cosmological_pairs_"
            "horizon_packets_greybody_statistics_and_scope"
        ),
    "DefectUnbindingTransition.lean":
        (
            "defect_unbinding_distinguishes_vortices_burgers_hexatics_"
            "disclinations_and_source_scope"
        ),
    "EquilibriumSampling.lean":
        (
            "sampling_sources_distinguish_periodic_accept_reject_su2_"
            "heat_baths_finite_runs_and_scope"
        ),
    "LinearStateReplicationObstruction.lean":
        (
            "no_cloning_sources_distinguish_photon_cross_terms_emission_"
            "spin_bursts_and_scope"
        ),
    "GravitationalRayDeflection.lean":
        (
            "gravitational_ray_sources_distinguish_huygens_temporal_"
            "spatial_metric_and_rounded_angles"
        ),
    "NonequilibriumWorkIdentity.lean":
        (
            "nonequilibrium_work_distinguishes_fluctuating_hamiltonian_"
            "reservoir_thermostat_reverse_paths_and_steady_scope"
        ),
    "ResonantTransitionSpectroscopy.lean":
        (
            "spectroscopy_sources_distinguish_rabi_larmor_gradient_moments_"
            "ramsey_interference_velocity_width_and_scope"
        ),
    "BoundaryMajoranaMode.lean":
        (
            "majorana_sources_distinguish_paired_chain_zeeman_domain_walls_"
            "helical_interfaces_parity_and_scope"
        ),
    "SolitaryTravelingWave.lean":
        (
            "solitary_wave_sources_distinguish_capillarity_depression_kdv_"
            "pulses_numerical_conservation_and_scope"
        ),
    "CausalDomainDefectFormation.lean":
        (
            "causal_defect_sources_distinguish_thermal_homotopy_bubble_"
            "and_failed_exit_physics"
        ),
    "SelfConsistentSpectralGap.lean":
        (
            "spectral_gap_sources_distinguish_number_projection_anomalous_"
            "ward_and_collective_scope"
        ),
    "FiniteBarrierMetastableDecay.lean":
        (
            "nuclear_decay_sources_distinguish_rectangular_damping_radial_"
            "gamma_overlap_chance_and_scope"
        ),
    "AmplitudeOutcomeProbability.lean":
        (
            "amplitude_probability_sources_distinguish_channel_frequencies_"
            "inelastic_factors_continuous_density_and_scope"
        ),
    "ControlledSymmetryFalsification.lean":
        (
            "parity_experiment_sources_distinguish_cobalt_gamma_beta_"
            "controls_muon_gates_precession_and_scope"
        ),
    "ResolventDecayLocalization.lean":
        (
            "localization_sources_distinguish_locator_resonances_finite_bars_"
            "critical_fits_and_scope"
        ),
    "PowerSpectrumSamplingVariance.lean":
        (
            "sampling_sources_distinguish_finite_patch_moments_full_sky_"
            "modes_beams_and_forecast_scope"
        ),
    "StateDispersionUncertainty.lean":
        (
            "uncertainty_sources_distinguish_gaussian_factorization_rms_"
            "zero_bound_angular_saturation_and_measurement_scope"
        ),
    "GaugeFieldMassGeneration.lean":
        (
            "gauge_mass_sources_distinguish_transverse_polarization_"
            "chiral_poles_and_higgs_fields"
        ),
    "ThreeBodyPairwiseInputInsufficiency.lean":
        (
            "three_body_sources_distinguish_zero_range_collapse_boson_"
            "dimer_running_and_scoped_prediction"
        ),
    "CalibratedResidualBackgroundDetection.lean":
        (
            "microwave_background_sources_distinguish_horn_accounting_firas_"
            "templates_temperature_distortions_and_scope"
        ),
    "InertialFrameKinematics.lean":
        (
            "inertial_sources_distinguish_synchronization_lorentz_"
            "hyperboloid_world_postulate_and_scope"
        ),
    "PartitionZeroPhaseBoundary.lean":
        (
            "partition_zero_sources_distinguish_positive_activity_circle_"
            "density_contours_interference_and_scope"
        ),
    "FinitePartitionNonvanishing.lean":
        "finite_partition_nonvanishing_distinguishes_hard_core_activity_fisher_interaction_pinned_induction_and_scope",
    "FractionalHallQuasiholeCharge.lean":
        (
            "fractional_hall_sources_distinguish_planar_screening_spherical_"
            "flux_adiabatic_exchange_and_scope"
        ),
    "ThresholdedCollapseAbundance.lean":
        (
            "collapse_abundance_sources_distinguish_gaussian_accretion_"
            "sharp_k_first_passage_filter_bounds_and_scope"
        ),
    "BrokenSymmetrySpectrum.lean":
        (
            "broken_spectrum_sources_distinguish_hessian_ward_plasma_"
            "and_higher_form_photon"
        ),
    "CosmologicalPerturbationCollapse.lean":
        (
            "cosmological_collapse_sources_distinguish_gaussian_accretion_"
            "nonlinear_vacuum_and_anthropic_scope"
        ),
    "RemoteCorrelationPrediction.lean":
        (
            "remote_correlation_sources_distinguish_epr_counterfactual_"
            "reality_bell_locality_inequality_and_scope"
        ),
    "FiniteVelocityCommutatorCone.lean":
        (
            "commutator_sources_distinguish_finite_range_weighted_metric_"
            "power_law_fermions_ground_sectors_and_scope"
        ),
    "InfraredOrderSuppression.lean":
        (
            "infrared_sources_distinguish_magnetic_bogoliubov_vortex_"
            "topology_higher_forms_and_scope"
        ),
    "LinearRelativeStateMeasurement.lean":
        (
            "relative_measurement_sources_distinguish_everett_weights_"
            "zeh_density_and_rovelli_observers"
        ),
    "CoarseGrainedScaling.lean":
        (
            "scaling_sources_distinguish_critical_cells_log_branches_"
            "transverse_noise_dynamic_shells_and_scope"
        ),
    "CollisionlessKineticPoisson.lean":
        (
            "collisionless_plasma_sources_distinguish_linear_landau_damping_"
            "stationary_bgk_trapping_poisson_signs_and_open_scope"
        ),
    "ControlledResonanceModelTest.lean":
        (
            "resonance_sources_distinguish_gamma_reversal_p2_null_bounds_"
            "references_and_open_scope"
        ),
    "RenormalizedPrediction.lean":
        (
            "nuclear_renormalization_sources_distinguish_pds_loops_contact_"
            "running_poles_and_three_body_limit_cycles"
        ),
    "ExactExteriorVacuumMetricSolution.lean":
        (
            "exterior_metric_sources_distinguish_static_orbits_twisting_"
            "quartics_and_ring_scope"
        ),
    "TopologicalTransverseResponse.lean":
        (
            "hall_response_sources_distinguish_magnetic_diophantine_twist_"
            "averaging_and_fractional_degeneracy"
        ),
    "InflationaryPatch.lean":
        "inflationary_patches_distinguish_false_vacua_fluctuation_regions_exit_failure_and_deferred_physics",
    "BubbleTransitionCompletion.lean":
        (
            "bubble_completion_sources_distinguish_subcritical_clusters_"
            "wall_heat_and_fluctuation_replacement"
        ),
    "EntropyProductionFluctuationSymmetry.lean":
        "entropy_fluctuations_distinguish_sheared_segments_srb_measures_reversal_assumptions_and_temporal_arrows",
    "MacroscopicCoherenceSuppression.lean":
        "macroscopic_coherence_distinguishes_unitary_environmental_branches_stochastic_localization_and_outcomes",
    "ReciprocalTransport.lean":
        "reciprocal_transport_distinguishes_zero_field_heat_magnetic_parity_hall_entropy_and_regression",
    "EffectiveRangeBoundStateExtraction.lean":
        "nuclear_bound_state_extraction_distinguishes_comparison_poles_triplet_data_and_open_scopes",
    "NebularDistanceVelocityCalibration.lean":
        "nebular_calibration_distinguishes_expanding_metrics_solar_dipoles_samples_fits_and_interpretations",
    "ActionPhaseComposition.lean":
        "action_phase_composition_distinguishes_ordered_transformations_normalized_paths_measurements_and_classical_limits",
    "SchwarzschildMasterEquationReduction.lean":
        "schwarzschild_master_reduction_distinguishes_axial_polar_kruskal_gauge_potentials_and_scope",
    "SchwarzschildLinearModeStability.lean":
        "schwarzschild_stability_distinguishes_wormhole_kruskal_parity_dipole_packets_completeness_and_source_scope",
    "UnitarySimilarityDecoupling.lean":
        "unitary_similarity_distinguishes_finite_counterterms_continuous_nuclear_flow_radial_kernels_and_omitted_three_body_operators",
    "DeterministicLocalResponse.lean":
        "deterministic_local_responses_distinguish_bell_anticorrelation_chsh_imperfection_hidden_independence_and_detector_loopholes",
    "MomentumResolvedVariationalBound.lean":
        "momentum_variational_bounds_distinguish_helium_density_backflow_projected_hall_algebra_quartic_scaling_and_gap_scope",
    "ValidatedNumericalNearReturn.lean":
        "numerical_near_returns_distinguish_fpu_chains_kdv_solitons_observables_validation_recurrence_and_thermalization_scope",
    "GuidedDensityEquivariance.lean":
        "guided_equivariance_distinguishes_quantum_potential_configurations_conditional_typicality_and_absolute_uncertainty",
    "VacuumMetricDynamics.lean":
        "vacuum_metric_dynamics_distinguishes_ricci_curvature_unit_jacobian_point_source_continuity_and_exterior_scope",
    "TrappedSurfaceIncompleteness.lean":
        "trapped_surface_incompleteness_distinguishes_future_collapse_past_cosmology_coverings_and_scope",
    "TrappedSurfaceStability.lean":
        "trapped_surface_stability_distinguishes_future_collapse_past_friedmann_margins_coverings_and_global_scope",
    "PostCalibrationPrediction.lean":
        "nuclear_post_calibration_distinguishes_coupled_mixed_order_running_three_body_and_unfitted_chiral_d_wave",
    "GappedIncompressibleFluid.lean":
        "gapped_fluids_distinguish_planar_screening_spherical_monopoles_parent_gaps_hierarchy_and_conditional_plateaus",
    "RGEndpointMonotonicity.lean":
        "rg_endpoints_distinguish_two_dimensional_c_functions_four_dimensional_dilaton_dispersion_and_open_scope",
    "BoundaryGeneratingFunctional.lean":
        "boundary_dictionaries_distinguish_minimum_actions_string_partitions_scalar_branches_cutoffs_and_thermal_saddles",
    "SubthresholdExcitationStability.lean":
        "superfluid_thresholds_distinguish_assumed_rotons_collective_bosons_depletion_and_scoped_dissipation",
    "FieldFreeMagneticInterference.lean":
        "magnetic_interference_distinguishes_split_beams_transported_boxes_gauge_topology_and_source_scope",
    "PhaseWindingCirculation.lean":
        "phase_winding_distinguishes_helium_tori_planar_vortices_film_topology_quanta_and_thermodynamic_scope",
    "LogarithmicDefectThermodynamics.lean":
        "logarithmic_defects_distinguish_scalar_vortices_vector_dislocations_screening_core_cost_and_source_scope",
    "FinitePrecisionTrajectoryPredictability.lean":
        "deterministic_predictability_distinguishes_convection_stellar_encounters_three_body_convergence_and_ensemble_scope",
    "NeutralDefectConfiguration.lean":
        "neutral_defects_distinguish_scalar_vortices_triangular_burgers_vectors_fusion_and_source_scope",
    "AcceleratedFrameGravity.lean":
        "accelerated_gravity_distinguishes_homogeneous_fields_inertial_frames_compositions_tidal_scope_and_source_limits",
    "AdiabaticCyclePhase.lean":
        "adiabatic_cycles_distinguish_berry_eigenstate_holonomy_laughlin_quasiholes_fractional_braiding_and_source_scope",
    "AdiabaticCycleTransportQuantization.lean":
        "adiabatic_transport_distinguishes_hall_flux_mobility_edges_filled_bands_finite_tori_and_solitons",
    "AdiabaticHolonomy.lean":
        "adiabatic_holonomies_distinguish_quantum_monopoles_spin_signs_classical_angles_and_semiclassical_scope",
    "Conservation.lean":
        "conservation_routes_distinguish_finite_currents_gauge_identities_improper_energies_and_gravitational_exchange",
    "Charge.lean":
        "charge_assignments_distinguish_fractional_excitations_chiral_towers_dyons_brane_fluxes_and_higher_form_lines",
    "BrokenSymmetryModeConversion.lean":
        "mode_conversion_distinguishes_nambu_ward_pairs_coulomb_plasmons_anderson_conductors_and_gauge_scope",
    "SpectralGapClustering.lean":
        "spectral_gap_clustering_distinguishes_graded_projection_signs_interaction_tails_metric_cones_and_imaginary_time_scope",
    "ConstraintConsistencyCompletion.lean":
        "constraint_completion_distinguishes_weak_hamiltonians_multiplier_classes_dirac_brackets_descriptor_generators_and_quantization_scope",
    "CorrelationDecayChannel.lean":
        "correlation_decay_distinguishes_spin_waves_corrected_ground_sectors_interaction_tails_and_thermodynamic_scope",
    "EffectiveInteractionDynamics.lean":
        "nuclear_effective_dynamics_distinguishes_chiral_potentials_unitary_projection_regulated_iteration_and_source_scope",
    "StochasticStatePrediction.lean":
        "actual_observable_erasure_can_destroy_nonvacuous_markov_prediction",
    "MemoryKernelReduction.lean":
        "memory_kernel_reduction_distinguishes_projected_forces_shifted_baths_thermal_noise_and_markov_scope",
    "BodyDependentSelfGravityResponse.lean":
        "self_gravity_distinguishes_test_bodies_metric_binding_compact_sensitivities_dipoles_and_strong_equivalence",
    "OneParameterLocalizationScaling.lean":
        "localization_scaling_distinguishes_thouless_blocks_anderson_bars_dimensions_mobility_edges_and_source_scope",
    "TripartiteSharingConstraint.lean":
        "tripartite_sharing_distinguishes_qubit_tangle_hawking_entropy_factorization_and_source_scope",
    "CompleteIntegralDynamics.lean":
        "complete_integral_dynamics_distinguishes_hamilton_endpoint_actions_jacobi_arbitrary_integrals_and_time_dependence",
    "LargeScatteringLengthResummation.lean":
        "nuclear_large_length_resummation_distinguishes_pds_bubbles_dressed_dibaryons_running_contacts_and_three_body_scope",
    "ProjectorValuationObstruction.lean":
        "projector_valuations_distinguish_gleason_contextual_apparatus_finite_117_spin_one_polarity_and_experimental_scope",
    "DipoleScreeningResponse.lean":
        "dipole_screening_distinguishes_scalar_annuli_vector_burgers_angular_response_composite_fugacity_and_source_scope",
    "ValidatedNumericalPrediction.lean":
        "numerical_prediction_distinguishes_fpu_modal_return_kdv_soliton_recurrence_and_su2_heat_bath",
    "ParityResolvedFractionalJosephsonResponse.lean":
        "fractional_josephson_distinguishes_finite_wire_helical_parity_anomaly_thermal_switching_and_ac_scope",
    "CanonicalGeneratorBracketClosure.lean":
        "canonical_generators_distinguish_dirac_weak_constraints_modified_brackets_and_covariant_descriptor_families",
    "PlanarExchangeStatistics.lean":
        "planar_exchange_distinguishes_charge_flux_singular_gauges_hall_berry_quasiholes_and_source_scope",
    "LoopAreaConfinement.lean":
        "lattice_confinement_distinguishes_strong_surface_tiling_su2_finite_loop_fits_screening_and_continuum_scope",
    "FiniteRegulatorGaugeInvariance.lean":
        "finite_gauge_distinguishes_compact_endpoint_transformations_plaquette_traces_haar_orbits_and_cutoff_scope",
    "GeneralizedEntropyBalance.lean":
        "generalized_entropy_distinguishes_information_capture_thermal_radiation_fluctuations_and_planck_scope",
    "QuantumCurrentAnomaly.lean":
        (
            "quantum_current_anomalies_distinguish_adler_triangles_witten_"
            "gluinos_and_seiberg_witten_r_currents"
        ),
    "AnomalyRestrictedSymmetry.lean":
        (
            "anomaly_restrictions_distinguish_witten_chiral_subgroups_and_"
            "seiberg_witten_r_symmetry"
        ),
    "DiscreteSymmetryVacua.lean":
        (
            "discrete_vacua_distinguish_conditional_gluino_cosets_and_mass_"
            "deformed_monopole_vacua"
        ),
    "SupersymmetricVacuumEnergy.lean":
        (
            "supersymmetric_vacua_distinguish_perturbative_zero_modes_exact_"
            "normalizability_and_protected_indices"
        ),
    "ProtectedIndexTransport.lean":
        (
            "protected_indices_distinguish_finite_volume_supertraces_"
            "elliptic_genera_and_large_charge_scope"
        ),
    "AnomalySelectedVacua.lean":
        (
            "completed_anomaly_selected_vacua_and_all_sources_without_"
            "handoff_derivation_have_no_source_sensitive_composition"
        ),
    "BulkBoundaryScalar.lean":
        (
            "bulk_boundary_scalars_distinguish_gkp_massless_modes_witten_"
            "massive_roots_and_bf_scope"
        ),
    "ScalarCorrelatorComposition.lean":
        (
            "scalar_correlators_distinguish_massless_flux_logs_massive_"
            "branches_and_source_handoffs"
        ),
    "BraneWorldvolumeDecoupling.lean":
        (
            "brane_limits_distinguish_d3_fixed_coupling_d2_running_and_d6_"
            "bulk_escape"
        ),
    "QuantizedBraneRRFluxCharge.lean":
        (
            "rr_flux_charges_distinguish_d1_linking_forms_d3_self_duality_"
            "and_integer_stacks"
        ),
    "MagneticMassDeformationConsistency.lean":
        (
            "magnetic_mass_flows_distinguish_fundamental_rank_one_and_"
            "adjoint_rank_k_higgsing"
        ),
    "PlanarDiagramExpansion.lean":
        (
            "planar_diagrams_distinguish_euler_handles_quark_boundaries_"
            "and_large_rank_baryons"
        ),
    "KaluzaKleinTowerOrigin.lean":
        (
            "kk_towers_distinguish_regular_sixbrane_fibers_inverse_"
            "coupling_masses_and_scope"
        ),
    "ForwardAmplitudePositivity.lean":
        (
            "forward_amplitudes_distinguish_regulated_crossing_wrong_sign_"
            "backgrounds_and_dilaton_anomalies"
        ),
    "BlackHoleMicrostateEntropy.lean":
        (
            "microstate_entropies_distinguish_weighted_indices_d1d5p_"
            "counts_and_chiral_black_strings"
        ),
    "HolographicRegionEntropy.lean":
        (
            "holographic_entropies_distinguish_ads3_interval_logs_replica_"
            "assumptions_and_einstein_surfaces"
        ),
    "ParentActionDualReduction.lean":
        (
            "parent_actions_distinguish_abelian_radius_inversion_nonabelian_"
            "curvature_and_global_scope"
        ),
}
DECLARATION_NAME = re.compile(r"^[A-Za-z_][A-Za-z_0-9]*$")


class GovernanceError(ValueError):
    """The structured countermodel policy is malformed or incomplete."""


def reject_duplicate_keys(
    pairs: list[tuple[str, object]],
) -> dict[str, object]:
    result: dict[str, object] = {}
    for key, value in pairs:
        if key in result:
            raise GovernanceError(
                f"duplicate technical-countermodel JSON object key {key!r}"
            )
        result[key] = value
    return result


def parse_manifest(source: str) -> object:
    try:
        return json.loads(source, object_pairs_hook=reject_duplicate_keys)
    except json.JSONDecodeError as error:
        raise GovernanceError(
            "malformed technical-countermodel governance JSON at "
            f"line {error.lineno}, column {error.colno}: {error.msg}"
        ) from error


def validate_fragments(
    fragments: object,
    *,
    module_name: str,
    label: str,
    require_nonempty: bool = True,
) -> list[str]:
    if not isinstance(fragments, list):
        raise GovernanceError(
            f"{module_name}: {label} must be a JSON array of strings"
        )
    if require_nonempty and not fragments:
        raise GovernanceError(f"{module_name}: {label} cannot be empty")
    if any(not isinstance(fragment, str) or not fragment for fragment in fragments):
        raise GovernanceError(
            f"{module_name}: {label} must contain only nonempty strings"
        )
    if len(set(fragments)) != len(fragments):
        raise GovernanceError(f"{module_name}: {label} repeats a source fragment")
    return fragments


def validate_manifest(
    payload: object,
    expected_targets: dict[str, str] | None = None,
) -> dict[str, dict[str, object]]:
    expected = EXPECTED_PHYSICAL_TARGETS if expected_targets is None else expected_targets
    if not isinstance(payload, dict):
        raise GovernanceError("technical-countermodel manifest must be a JSON object")
    if set(payload) != {"schemaVersion", "frameworks"}:
        raise GovernanceError(
            "technical-countermodel manifest must contain exactly "
            "schemaVersion and frameworks"
        )
    if payload["schemaVersion"] != SCHEMA_VERSION:
        raise GovernanceError(
            f"unsupported technical-countermodel schema {payload['schemaVersion']!r}"
        )
    frameworks = payload["frameworks"]
    if not isinstance(frameworks, dict):
        raise GovernanceError("technical-countermodel frameworks must be a JSON object")

    missing = sorted(set(expected) - set(frameworks))
    unexpected = sorted(set(frameworks) - set(expected))
    if missing or unexpected:
        raise GovernanceError(
            "technical-countermodel framework coverage differs from the "
            f"reviewed targets: missing {missing}, unexpected {unexpected}"
        )
    if expected_targets is None:
        production_frameworks = {
            framework.name
            for framework in (ROOT / "PhysicsLogic" / "Framework").glob("*.lean")
        }
        unreviewed = sorted(production_frameworks - set(expected))
        absent = sorted(set(expected) - production_frameworks)
        if unreviewed or absent:
            raise GovernanceError(
                "technical-countermodel reviewed targets must cover every "
                "production framework: "
                f"unreviewed {unreviewed}, absent {absent}"
            )

    checked: dict[str, dict[str, object]] = {}
    for module_name, specification in frameworks.items():
        if (
            not isinstance(module_name, str)
            or Path(module_name).name != module_name
            or not module_name.endswith(".lean")
        ):
            raise GovernanceError(f"invalid framework module name {module_name!r}")
        if not isinstance(specification, dict):
            raise GovernanceError(f"{module_name}: specification must be a JSON object")
        if set(specification) != {"declarations", "forbidden"}:
            raise GovernanceError(
                f"{module_name}: specification must contain exactly "
                "declarations and forbidden"
            )
        declarations = specification["declarations"]
        if not isinstance(declarations, dict) or not declarations:
            raise GovernanceError(
                f"{module_name}: declarations must be a nonempty JSON object"
            )
        expected_theorem = expected[module_name]
        if expected_theorem not in declarations:
            raise GovernanceError(
                f"{module_name}: required physical-control theorem "
                f"{expected_theorem} is not governed"
            )
        for declaration_name, fragments in declarations.items():
            if not isinstance(declaration_name, str) or not DECLARATION_NAME.fullmatch(
                declaration_name
            ):
                raise GovernanceError(
                    f"{module_name}: invalid Lean declaration name "
                    f"{declaration_name!r}"
                )
            validate_fragments(
                fragments,
                module_name=module_name,
                label=f"declaration {declaration_name}",
            )
        validate_fragments(
            specification["forbidden"],
            module_name=module_name,
            label="forbidden collapse regressions",
        )
        checked[module_name] = specification
    return checked


def audit_source(
    module_name: str,
    specification: dict[str, object],
    source: str,
) -> list[str]:
    failures: list[str] = []
    declarations = specification["declarations"]
    assert isinstance(declarations, dict)
    for declaration_name, fragments in declarations.items():
        assert isinstance(declaration_name, str)
        assert isinstance(fragments, list)
        declaration = re.search(
            rf"(?ms)^(?:noncomputable\s+)?(?:inductive|structure|def|theorem)\s+"
            rf"{re.escape(declaration_name)}\b"
            r".*?(?=^(?:noncomputable\s+)?"
            r"(?:inductive|def|theorem|structure|namespace|end)\b|\Z)",
            source,
        )
        if declaration is None:
            failures.append(
                f"{module_name}: missing physically discriminating "
                f"technical declaration {declaration_name}"
            )
            continue
        for fragment in fragments:
            if fragment not in declaration.group(0):
                failures.append(
                    f"{module_name}: {declaration_name} loses {fragment}"
                )
    forbidden = specification["forbidden"]
    assert isinstance(forbidden, list)
    for fragment in forbidden:
        if fragment in source:
            failures.append(
                f"{module_name}: restores collapsed technical physical "
                f"semantics {fragment}"
            )
    return failures


def governance_regressions() -> list[str]:
    expected = {"Synthetic.lean": "sound_physical_route"}
    payload = {
        "schemaVersion": SCHEMA_VERSION,
        "frameworks": {
            "Synthetic.lean": {
                "declarations": {
                    "Particle": ["selected", "control"],
                    "PhysicalReadout": ["selected : Nat", "control : Nat"],
                    "physicalContext": ["Particle", ".control"],
                    "physicalReadout": [": Nat", "1"],
                    "sound_physical_route": ["physicalContext", ".control"],
                },
                "forbidden": ["def collapsedContext : Unit"],
            }
        },
    }
    source = (
        "inductive Particle where\n"
        "  | selected\n"
        "  | control\n"
        "structure PhysicalReadout where\n"
        "  selected : Nat\n"
        "  control : Nat\n"
        "def physicalContext : Particle := .control\n"
        "noncomputable def physicalReadout : Nat := 1\n"
        "theorem sound_physical_route : physicalContext = .control := rfl\n"
    )
    failures: list[str] = []
    valid = validate_manifest(payload, expected)
    if audit_source("Synthetic.lean", valid["Synthetic.lean"], source):
        failures.append("valid physical-countermodel fixture was rejected")

    def rejection(label: str, callback: object) -> None:
        try:
            assert callable(callback)
            callback()
        except GovernanceError:
            return
        failures.append(f"technical-countermodel regression {label} was accepted")

    rejection("duplicate JSON keys", lambda: parse_manifest('{"duplicate":1,"duplicate":2}'))
    rejection(
        "missing reviewed framework",
        lambda: validate_manifest({"schemaVersion": SCHEMA_VERSION, "frameworks": {}}, expected),
    )
    missing_theorem = json.loads(json.dumps(payload))
    del missing_theorem["frameworks"]["Synthetic.lean"]["declarations"][
        "sound_physical_route"
    ]
    rejection("removed physical-control theorem", lambda: validate_manifest(missing_theorem, expected))
    repeated_fragment = json.loads(json.dumps(payload))
    repeated_fragment["frameworks"]["Synthetic.lean"]["declarations"]["Particle"] = [
        "control",
        "control",
    ]
    rejection("duplicate source fragment", lambda: validate_manifest(repeated_fragment, expected))
    missing_declaration = audit_source(
        "Synthetic.lean",
        valid["Synthetic.lean"],
        source.replace("def physicalContext", "def absentContext"),
    )
    if not any("missing physically discriminating" in failure for failure in missing_declaration):
        failures.append("removed physical declaration was not detected")
    missing_readout = audit_source(
        "Synthetic.lean",
        valid["Synthetic.lean"],
        source.replace("noncomputable def physicalReadout", "noncomputable def absentReadout"),
    )
    if not any("missing physically discriminating" in failure for failure in missing_readout):
        failures.append("removed noncomputable physical readout was not detected")
    missing_structure = audit_source(
        "Synthetic.lean",
        valid["Synthetic.lean"],
        source.replace("structure PhysicalReadout", "structure AbsentReadout"),
    )
    if not any("missing physically discriminating" in failure for failure in missing_structure):
        failures.append("removed physical readout structure was not detected")
    missing_structure_field = audit_source(
        "Synthetic.lean",
        valid["Synthetic.lean"],
        source.replace("  selected : Nat\n", "  replaced : Nat\n"),
    )
    if not any("loses selected : Nat" in failure for failure in missing_structure_field):
        failures.append("removed physical readout field was not detected")
    missing_fragment = audit_source(
        "Synthetic.lean",
        valid["Synthetic.lean"],
        source.replace("  | selected\n", "  | replaced\n"),
    )
    if not any("loses selected" in failure for failure in missing_fragment):
        failures.append("removed physical source fragment was not detected")
    collapsed = audit_source(
        "Synthetic.lean",
        valid["Synthetic.lean"],
        source + "def collapsedContext : Unit := ()\n",
    )
    if not any("restores collapsed" in failure for failure in collapsed):
        failures.append("collapsed physical witness was not detected")
    return failures


def main() -> int:
    try:
        manifest = validate_manifest(parse_manifest(MANIFEST_PATH.read_text()))
    except (OSError, GovernanceError) as error:
        print(f"scripts/technical_countermodel_governance.json: {error}", file=sys.stderr)
        return 1

    failures = governance_regressions()
    declaration_count = 0
    fragment_count = 0
    forbidden_count = 0
    for module_name, specification in manifest.items():
        path = ROOT / "PhysicsLogic" / "Framework" / module_name
        try:
            source = path.read_text()
        except OSError as error:
            failures.append(f"{path.relative_to(ROOT)}: {error}")
            continue
        failures.extend(audit_source(module_name, specification, source))
        declarations = specification["declarations"]
        assert isinstance(declarations, dict)
        declaration_count += len(declarations)
        fragment_count += sum(len(fragments) for fragments in declarations.values())
        forbidden = specification["forbidden"]
        assert isinstance(forbidden, list)
        forbidden_count += len(forbidden)

    if failures:
        for failure in failures:
            print(failure, file=sys.stderr)
        return 1

    print(
        "Technical physical-countermodel governance passed: "
        f"{len(manifest)} frameworks, {declaration_count} physically "
        f"discriminating declarations, {fragment_count} source-fragment "
        f"contracts, and {forbidden_count} forbidden collapse regressions; "
        "versioned schema and mutation regression checks passed."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
