import Lean.Elab.Command
import Lean.Data.Json
import Lean.Util.FoldConsts
import PhysicsLogic

/-!
# Elaborated Physics Semantic Reuse Audit

A source import alone does not demonstrate use of a physical concept. This
single-pass audit inspects elaborated declaration types and values. Every
philosophy or paradigm module needs two actual downstream clients, every
technical framework needs two actual independent primary-paper clients, and
every technical framework must actually elaborate a proposition-valued
nonvacuity contract, and every framework-to-framework composition edge must
semantically use both its child framework and the child's nonvacuous physical
result. Domain-neutral foundational concepts must additionally reach actual
primary-paper declarations with formal source and fidelity ledgers in distinct physics families.
Narrow single-family paradigm concepts retain explicit physical-scope reasons.
These checks establish elaborated use and registered portfolio coverage, not
the correctness of the physical interpretations or completed human review.
-/

open Lean Elab Command

private structure PaperSourcePortfolios where
  families : Std.TreeMap String (Array String)
  singleFamilyFoundationScopes : Std.TreeMap String String
  threeFamilyFoundationRequirements : Std.TreeMap String String
deriving FromJson

private def loadPaperSourcePortfolios : IO PaperSourcePortfolios := do
  let source ← IO.FS.readFile "scripts/paper_source_portfolios.json"
  let json ←
    match Json.parse source with
    | .ok parsed => pure parsed
    | .error error =>
        throw <| IO.userError s!"Invalid primary-source portfolios: {error}"
  match fromJson? json with
  | .ok portfolios => pure portfolios
  | .error error =>
      throw <| IO.userError s!"Invalid primary-source portfolios: {error}"

private def foundationModule (module : Name) : Bool :=
  let name := module.toString
  name.startsWith "PhysicsLogic.Philosophy." ||
    name.startsWith "PhysicsLogic.Paradigm."

private def frameworkModule (module : Name) : Bool :=
  module.toString.startsWith "PhysicsLogic.Framework."

private def nonvacuousName (name : Name) : Bool :=
  (name.toString.splitOn ".").any
    (fun component => component.startsWith "Nonvacuous")

private partial def propositionResult (type : Expr) : Bool :=
  match type with
  | .forallE _ _ body _ => propositionResult body
  | .sort .zero => true
  | _ => false

private def primaryPaperModule (module : Name) : Bool :=
  let name := module.toString
  name.startsWith "PhysicsLogic.Papers." &&
    (name.splitOn ".").length == 3

/-- A component result must occur positively in the conclusion, not merely
as an input assumption or under a negation. -/
private partial def positiveComponentResult (result : Name) (type : Expr) : Bool :=
  match type with
  | .forallE _ _ body _ => positiveComponentResult result body
  | _ =>
      let head := type.getAppFn
      if head.isConstOf result then true
      else if head.isConstOf ``And then
        type.getAppArgs.any (positiveComponentResult result)
      else false

private partial def componentResultInPremise (result : Name) (type : Expr) : Bool :=
  match type with
  | .forallE _ domain body _ =>
      domain.getUsedConstantsAsSet.contains result || componentResultInPremise result body
  | _ => false

private def reviewedFrameworkComponents : Array (Name × Name × Array Name) := #[
  (``PhysicsLogic.Framework.FiniteCanonicalData.NonvacuousFieldResponseAt,
    `PhysicsLogic.Framework.CanonicalGibbsNormalization, #[
      ``PhysicsLogic.Papers.Mori1965.CanonicalPreparation.sampled_projection_derives_the_zero_linear_preparation_force,
      ``PhysicsLogic.Papers.Kubo1957.FiniteCanonicalPreparation.isothermal_admittance_is_the_actual_normalized_preparation_derivative]),
  (``PhysicsLogic.Framework.FiniteQuantumState.TwoBranchRecordState.NonvacuousRecordedBranchReductionAt,
    `PhysicsLogic.Framework.Entanglement, #[
      ``PhysicsLogic.Papers.Zeh1970.OriginalBranchDynamicsReadout.normalized_branch_records_realize_shared_reduction,
      ``PhysicsLogic.Papers.WoottersZurek1982.ApparatusRecordDensityReadout.normalized_apparatus_records_realize_shared_reduction]),
  (``PhysicsLogic.Framework.CoordinateCurrent.NonvacuousLocalBalance,
    `PhysicsLogic.Framework.Conservation, #[
      ``PhysicsLogic.Papers.Noether1918.VariationalFramework.finite_relations_realize_nonvacuous_coordinate_balance,
      ``PhysicsLogic.Papers.Einstein1916.RelativityFramework.metric_identity_realizes_nonvacuous_coordinate_balance]),
  (``PhysicsLogic.Framework.FiniteTransitionKernel.NonvacuousDistributionEvolutionWithRetainedBranchingAt,
    `PhysicsLogic.Framework.EquilibriumSampling, #[
      ``PhysicsLogic.Papers.Metropolis1953.FiniteMetropolisRun.actual_canonical_update_separates_distribution_and_state_levels,
      ``PhysicsLogic.Papers.Creutz1980.FiniteConditionalRun.actual_heat_bath_update_separates_distribution_and_state_levels]),
  (``PhysicsLogic.Framework.FiniteTransitionKernel.NonvacuousFiniteStationaryUpdateAt,
    `PhysicsLogic.Framework.EquilibriumSampling, #[
      ``PhysicsLogic.Papers.Metropolis1953.FiniteMetropolisRun.actual_sampling_kernel_is_nonvacuous,
      ``PhysicsLogic.Papers.Creutz1980.FiniteConditionalRun.actual_conditional_sweep_is_a_nonvacuous_stationary_update]),
  (``PhysicsLogic.Framework.CoherentTwoState.LinearPhaseFrame.NonvacuousFrameDynamicsAt,
    `PhysicsLogic.Framework.ResonantTransitionSpectroscopy, #[
      ``PhysicsLogic.Papers.Ramsey1950.SeparatedFieldFramework.calibrated_source_pulse_realizes_nonvacuous_frame_dynamics,
      ``PhysicsLogic.Papers.Rabi1939.ResonanceFormulaReadout.physical_corotating_source_realizes_nonvacuous_frame_dynamics]),
  (``PhysicsLogic.Framework.StandardCandleCalibration.Calibration.NonvacuousHubbleCalibrationDegeneracy,
    `PhysicsLogic.Framework.StandardCandleAccelerationInference, #[
      ``PhysicsLogic.Papers.RiessEtAl1998.SupernovaAccelerationFramework.printed_distance_inputs_exhibit_nonvacuous_shared_calibration,
      ``PhysicsLogic.Papers.PerlmutterEtAl1999.SupernovaCosmologyFramework.printed_frw_inputs_exhibit_nonvacuous_shared_calibration]),
  (``PhysicsLogic.Framework.CriticalCollapseMassFamily.NonvacuousThresholdMassScalingAt,
    `PhysicsLogic.Framework.CriticalCollapseScaling, #[
      ``PhysicsLogic.Papers.Choptuik1993.ScalarCollapseContext.scalar_source_inputs_exhibit_nonvacuous_threshold_mass_scaling,
      ``PhysicsLogic.Papers.EvansColeman1994.RadiationFluidCollapseContext.radiation_source_inputs_exhibit_nonvacuous_threshold_mass_scaling]),
  (``PhysicsLogic.Framework.StandardCandlePosterior.NonvacuousAccelerationPosteriorAt,
    `PhysicsLogic.Framework.StandardCandleAccelerationInference, #[
      ``PhysicsLogic.Papers.RiessEtAl1998.SupernovaAccelerationFramework.riess_calculation_exhibits_nonvacuous_shared_acceleration_posterior,
      ``PhysicsLogic.Papers.PerlmutterEtAl1999.SupernovaCosmologyFramework.fit_c_calculation_exhibits_nonvacuous_shared_acceleration_posterior]),
  (``PhysicsLogic.Framework.NebularRadialData.NonvacuousScaleComparisonAt,
    `PhysicsLogic.Framework.NebularDistanceVelocityCalibration, #[
      ``PhysicsLogic.Papers.Hubble1929.DistanceScaleCalibration.the_actual_finite_fit_realizes_shared_radial_scale_comparison,
      ``PhysicsLogic.Papers.Lemaitre1927.ExpandingUniverseFramework.the_selected_photometric_data_realize_shared_radial_scale_comparison]),
  (``PhysicsLogic.Framework.PositiveLogScaleTrajectory.NonvacuousBetaAt,
    `PhysicsLogic.Framework.OneParameterLocalizationScaling, #[
      ``PhysicsLogic.Papers.AbrahamsAndersonLicciardelloRamakrishnan1979.Framework.the_established_one_parameter_flow_has_an_actual_nonvacuous_derivative,
      ``PhysicsLogic.Papers.MacKinnonKramer1981.Framework.the_reconstructed_flow_has_a_calibrated_actual_nonvacuous_beta]),
  (``PhysicsLogic.Framework.NullSurfaceGeometry.NullSurfaceReadout.NonvacuousOrientedTrappingAt,
    `PhysicsLogic.Framework.TrappedSurfaceStability, #[
      ``PhysicsLogic.Papers.Penrose1965.SchwarzschildReference.an_interior_metric_reference_realizes_nonvacuous_shared_normal_geometry,
      ``PhysicsLogic.Papers.HawkingOpenUniverses1965.OpenUniverseFramework.large_sphere_metric_inputs_derive_geometry_and_uniform_margin]),
  (``PhysicsLogic.Framework.ThermalTransitionSpectrum.CanonicalOperatorCorrelation.Operators.NonvacuousCanonicalCorrelationAt,
    `PhysicsLogic.Framework.EquilibriumNoiseDissipation, #[
      ``PhysicsLogic.Papers.Kubo1957.FirstOrderResponse.FiniteEnergyBasis.the_canonical_kubo_operators_exhibit_nonvacuous_shared_thermal_correlation,
      ``PhysicsLogic.Papers.Nakano1956.ConductivityFramework.the_actual_current_kernel_exhibits_nonvacuous_shared_operator_correlation]),
  (``PhysicsLogic.Framework.EffectiveRangeExpansion.NonvacuousEffectiveRangeExpansionAt,
    `PhysicsLogic.Framework.LowEnergyEffectiveRangeReduction, #[
      ``PhysicsLogic.Papers.Bethe1949.RadialComparison.Family.uniform_radial_inputs_realize_shared_effective_range_expansion,
      ``PhysicsLogic.Papers.BlattJackson1949.SchwingerFunctional.ScatteringFamily.variational_control_and_the_trial_expansion_fix_the_physical_low_energy_coefficients]),
  (``PhysicsLogic.Framework.EquilibriumExcitationData.NonvacuousEquilibriumExcitationResponse,
    `PhysicsLogic.Framework.EquilibriumExcitationResponse, #[
      ``PhysicsLogic.Papers.LandauSuperfluidity1941.PhononRotonGasData.the_same_excitation_gases_supply_the_actual_mass_current_derivative,
      ``PhysicsLogic.Papers.FeynmanTwoFluid1954.BoseCurrentResponseReadout.EquilibriumResponseBridge.the_source_bose_calculation_realizes_the_shared_physical_response]),
  (``PhysicsLogic.Framework.WeightedReversalEvents.Model.NonvacuousLogarithmicEstimateAt,
    `PhysicsLogic.Framework.EntropyProductionFluctuationSymmetry, #[
      ``PhysicsLogic.Papers.EvansCohenMorriss1993.Framework.selected_weight_inputs_derive_shared_logarithmic_estimate,
      ``PhysicsLogic.Papers.GallavottiCohen1995.Framework.selected_weight_inputs_derive_shared_logarithmic_estimate]),
  (``PhysicsLogic.Framework.WeightedReversalEvents.Model.NonvacuousWeightedAggregationAt,
    `PhysicsLogic.Framework.EntropyProductionFluctuationSymmetry, #[
      ``PhysicsLogic.Papers.EvansCohenMorriss1993.Framework.selected_weight_inputs_derive_shared_nonvacuous_aggregation,
      ``PhysicsLogic.Papers.GallavottiCohen1995.Framework.selected_weight_inputs_derive_shared_nonvacuous_aggregation]),
  (``PhysicsLogic.Framework.CoherentRecordMeasurement.Process.NonvacuousRecordComparisonAt,
    `PhysicsLogic.Framework.LinearRelativeStateMeasurement, #[
      ``PhysicsLogic.Papers.Everett1957.RelativeStateFramework.observer_comparison_derives_actual_record_access,
      ``PhysicsLogic.Papers.Rovelli1996.RelationalFramework.physical_comparison_derives_actual_record_access]),
  (``PhysicsLogic.Framework.SphericalMassProfile.NonvacuousMassGrowthAt,
    `PhysicsLogic.Framework.SelfGravitatingEquilibriumMassLimit, #[
      ``PhysicsLogic.Papers.Chandrasekhar1931.Framework.unique_polytropic_mass_exhibits_nonvacuous_radial_mass_growth,
      ``PhysicsLogic.Papers.OppenheimerVolkoff1939.Framework.neutron_family_exhibits_nonvacuous_radial_mass_growth]),
  (``PhysicsLogic.Framework.DecayTimeRecordLaw.NonvacuousExponentialDecayTimeAt,
    `PhysicsLogic.Framework.FiniteBarrierMetastableDecay, #[
      ``PhysicsLogic.Papers.Gamow1928.AlphaDecayFramework.damped_result_exhibits_actual_decay_time_records,
      ``PhysicsLogic.Papers.GurneyCondon1928.RadioactiveDisintegrationFramework.selected_recorded_law_exhibits_nonvacuous_decay_times]),
  (``PhysicsLogic.Framework.SpatialCurrentResponse.RadialFamily.NonvacuousTransverseLondonLimitAt,
    `PhysicsLogic.Framework.TransverseMeissnerScreening, #[
      ``PhysicsLogic.Papers.BardeenCooperSchrieffer1957.SuperconductivityFramework.meissner_result_exhibits_actual_transverse_london_limit,
      ``PhysicsLogic.Papers.Nambu1960.SuperconductivityFramework.meissner_calculation_exhibits_actual_transverse_london_limit]),
  (``PhysicsLogic.Framework.HomogeneousFluidHistory.NonvacuousHomogeneousFluidEvolutionAt,
    `PhysicsLogic.Framework.HomogeneousCosmicExpansion, #[
      ``PhysicsLogic.Papers.Friedmann1922.CurvatureWorldFramework.nonstationary_reduction_exhibits_actual_fluid_evolution,
      ``PhysicsLogic.Papers.Lemaitre1927.ExpandingUniverseFramework.field_result_exhibits_actual_fluid_evolution]),
  (``PhysicsLogic.Framework.SpinHalfCentralField.Doublet.NonvacuousSpinOrbitDoublet,
    `PhysicsLogic.Framework.SpinOrbitShellClosure, #[
      ``PhysicsLogic.Papers.Mayer1949.ShellFramework.established_shell_closure_exhibits_actual_spin_orbit_spectra,
      ``PhysicsLogic.Papers.HaxelJensenSuess1949.ShellFramework.established_shell_closure_exhibits_actual_spin_orbit_spectra]),
  (``PhysicsLogic.Framework.PlanarWallTraction.Data.NonvacuousWallDragAt,
    `PhysicsLogic.Framework.ThinViscousBoundaryLayerReduction, #[
      ``PhysicsLogic.Papers.Prandtl1904.BoundaryLayerFramework.the_prandtl_flat_plate_conclusion_consumes_the_actual_wall_force,
      ``PhysicsLogic.Papers.Blasius1908.BlasiusFramework.the_blasius_flat_plate_conclusion_consumes_the_actual_wall_force]),
  (``PhysicsLogic.Framework.GuidedDensityTransport.Model.NonvacuousBornEquivarianceAt,
    `PhysicsLogic.Framework.GuidedDensityEquivariance, #[
      ``PhysicsLogic.Papers.Bohm1952.HiddenVariableFramework.the_actual_guided_ensemble_realizes_nonvacuous_born_equivariance,
      ``PhysicsLogic.Papers.DurrGoldsteinZanghi1992.QuantumEquilibriumFramework.the_actual_guided_ensemble_realizes_nonvacuous_born_equivariance]),
  (``PhysicsLogic.Framework.ReciprocalTransport.EquilibriumCorrelation.Dynamics.NonvacuousReversalCorrelationAt,
    `PhysicsLogic.Framework.ReciprocalTransport, #[
      ``PhysicsLogic.Papers.Onsager1931.ReciprocalRelationsFramework.the_actual_heat_ensemble_realizes_nonvacuous_correlation_reversal,
      ``PhysicsLogic.Papers.Casimir1945.MicroscopicReversibilityAnalysis.the_actual_fluctuation_ensemble_realizes_nonvacuous_correlation_reversal]),
  (``PhysicsLogic.Framework.InitialEnsemblePrediction.NonvacuousMarkovOn,
    `PhysicsLogic.Framework.StochasticStatePrediction, #[
      ``PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.ResolutionPrediction.FiniteSharpKBands.three_actual_sharp_k_bands_are_markov_without_deterministic_closure,
      ``PhysicsLogic.Papers.Mori1965.StateSufficiency.the_full_phase_state_has_nonvacuous_markov_predictions,
      ``PhysicsLogic.Papers.Zwanzig1973.StateSufficiency.the_complete_bath_force_has_nonvacuous_markov_predictions]),
  (``PhysicsLogic.Framework.FiniteResidualCovariance.LinearResidualModel.NonvacuousEnsembleResidual,
    `PhysicsLogic.Framework.MemoryKernelReduction, #[
      ``PhysicsLogic.Papers.Mori1965.ClassicalEnsemble.the_canonical_oscillator_has_an_actual_nonzero_residual_process,
      ``PhysicsLogic.Papers.Zwanzig1973.CanonicalEnsemble.the_unit_gaussian_bath_realizes_an_actual_residual_process]),
  (``PhysicsLogic.Framework.CausalMemoryLocalization.NonvacuousLocalizationAt,
    `PhysicsLogic.Framework.MemoryKernelReduction, #[
      ``PhysicsLogic.Papers.Mori1965.RotatingMemory.a_rotating_exponential_memory_has_an_inhabited_localization_readout,
      ``PhysicsLogic.Papers.Zwanzig1973.DebyeMemory.the_finite_bath_to_local_particle_route_retains_both_error_budgets]),
  (``PhysicsLogic.Framework.RetardedLinearResponse.NonvacuousFrequencyResponseAt,
    `PhysicsLogic.Framework.LinearResponseTransport, #[
      ``PhysicsLogic.Papers.ForsterNelsonStephen1977.VelocityProbeResponse.the_bare_retarded_kernel_has_the_source_frequency_response,
      ``PhysicsLogic.Papers.Nakano1956.NakanoFormulaReadout.equation_five_realizes_the_nonzero_static_frequency_response]),
  (``PhysicsLogic.Framework.RetardedLinearResponse.NonvacuousImpulseResponseAt,
    `PhysicsLogic.Framework.LinearResponseTransport, #[
      ``PhysicsLogic.Papers.ForsterNelsonStephen1977.VelocityProbeResponse.a_nonzero_bare_impulse_realizes_shared_retarded_response,
      ``PhysicsLogic.Papers.Nakano1956.NakanoFormulaReadout.an_active_pulse_kernel_realizes_shared_retarded_current_response])
]

run_cmd do
  let result := `ComponentResult
  let value := mkConst result
  let premiseOnly := Expr.forallE `h value (mkConst ``True) .default
  let denied := mkApp (mkConst ``Not) value
  let conjoined := mkApp2 (mkConst ``And) value (mkConst ``True)
  unless positiveComponentResult result value && positiveComponentResult result conjoined &&
      !positiveComponentResult result premiseOnly && !positiveComponentResult result denied &&
      componentResultInPremise result premiseOnly && !componentResultInPremise result value do
    throwError "Framework component conclusion/premise regression failed"

private def downstreamPhysicsModule (module : Name) : Bool :=
  let name := module.toString
  name.startsWith "PhysicsLogic.Framework." ||
    primaryPaperModule module

private def directlyImportedFoundations (module : Name) : IO NameSet := do
  let path := s!"{module.toString.replace "." "/"}.lean"
  let source ← IO.FS.readFile path
  let mut imports : NameSet := {}
  for line in source.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if let some imported := trimmed.dropPrefix? "import " then
      let name := imported.toString.trimAscii.toString.toName
      if foundationModule name then
        imports := imports.insert name
  return imports

private def directlyImportedFrameworks (module : Name) : IO NameSet := do
  let path := s!"{module.toString.replace "." "/"}.lean"
  let source ← IO.FS.readFile path
  let mut imports : NameSet := {}
  for line in source.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if let some imported := trimmed.dropPrefix? "import " then
      let name := imported.toString.trimAscii.toString.toName
      if frameworkModule name then
        imports := imports.insert name
  return imports

elab "audit_foundational_semantic_reuse" : command => do
  let environment ← getEnv
  let portfolios ← liftIO loadPaperSourcePortfolios
  let mut foundations : Array Name := #[]
  let mut frameworks : Array Name := #[]
  let mut primaryPapers : NameSet := {}
  let mut directImports : Std.HashMap Name NameSet := {}
  let mut directFrameworkImports : Std.HashMap Name NameSet := {}
  let mut directCompositionImports : Std.HashMap Name NameSet := {}
  for module in environment.allImportedModuleNames do
    if foundationModule module then
      foundations := foundations.push module
    if frameworkModule module then
      frameworks := frameworks.push module
      let imports ← liftIO <| directlyImportedFrameworks module
      unless imports.isEmpty do
        directCompositionImports := directCompositionImports.insert module imports
    if downstreamPhysicsModule module then
      let imports ← liftIO <| directlyImportedFoundations module
      unless imports.isEmpty do
        directImports := directImports.insert module imports
    if primaryPaperModule module then
      primaryPapers := primaryPapers.insert module
      let imports ← liftIO <| directlyImportedFrameworks module
      unless imports.isEmpty do
        directFrameworkImports := directFrameworkImports.insert module imports

  if foundations.isEmpty then
    throwError "No active philosophy or paradigm modules were imported"
  if frameworks.isEmpty then
    throwError "No active technical-framework modules were imported"

  let mut paperFamilies : Std.HashMap Name String := {}
  let mut portfolioFailures : Array String := #[]
  for (family, papers) in portfolios.families.toList do
    if family.isEmpty || papers.isEmpty then
      portfolioFailures := portfolioFailures.push
        s!"{family}: primary-source family is empty"
    for paper in papers do
      let paperModule := s!"PhysicsLogic.Papers.{paper}".toName
      if let some previous := paperFamilies[paperModule]? then
        portfolioFailures := portfolioFailures.push
          s!"{paperModule}: belongs to both {previous} and {family}"
      unless primaryPapers.contains paperModule do
        portfolioFailures := portfolioFailures.push
          s!"{paperModule}: source portfolio names an inactive paper"
      paperFamilies := paperFamilies.insert paperModule family
  for paper in primaryPapers.toList do
    unless paperFamilies.contains paper do
      portfolioFailures := portfolioFailures.push
        s!"{paper}: primary paper has no source-family classification"
  for (foundation, reason) in
      portfolios.singleFamilyFoundationScopes.toList do
    let foundationName := foundation.toName
    unless foundation.startsWith "PhysicsLogic.Paradigm." do
      portfolioFailures := portfolioFailures.push
        s!"{foundation}: only physically specialized paradigms may have a \
          single-family source scope"
    unless foundations.contains foundationName do
      portfolioFailures := portfolioFailures.push
        s!"{foundation}: single-family scope names an inactive foundation"
    if reason.trimAscii.toString.isEmpty then
      portfolioFailures := portfolioFailures.push
        s!"{foundation}: single-family physical scope has no reason"
  for (foundation, reason) in
      portfolios.threeFamilyFoundationRequirements.toList do
    let foundationName := foundation.toName
    unless foundations.contains foundationName do
      portfolioFailures := portfolioFailures.push
        s!"{foundation}: three-family requirement names an inactive foundation"
    if portfolios.singleFamilyFoundationScopes.contains foundation then
      portfolioFailures := portfolioFailures.push
        s!"{foundation}: a specialized single-family foundation cannot also \
          require three independent physics families"
    if reason.trimAscii.toString.isEmpty then
      portfolioFailures := portfolioFailures.push
        s!"{foundation}: three-family source requirement has no reason"

  let mut semanticClients : Std.HashMap Name NameSet := {}
  let mut frameworkSemanticClients : Std.HashMap Name NameSet := {}
  let mut nonvacuousSemanticClients : Std.HashMap Name NameSet := {}
  let mut compositionSemanticClients : Std.HashMap Name NameSet := {}
  let mut compositionNonvacuousClients : Std.HashMap Name NameSet := {}
  let mut nonvacuousFrameworks : NameSet := {}
  let mut directPaperFoundationClients : Std.HashMap Name NameSet := {}
  let mut frameworkDeclarationFoundations : Std.HashMap Name NameSet := {}
  let mut frameworkDeclarationReferences : Std.HashMap Name NameSet := {}
  let mut paperFrameworkReferences : Std.HashMap Name NameSet := {}
  let mut checkedDeclarations : Nat := 0
  for (declarationName, constant) in environment.constants do
    unless `PhysicsLogic |>.isPrefixOf declarationName do
      continue
    let some moduleIndex := environment.getModuleIdxFor? declarationName
      | continue
    let client := environment.allImportedModuleNames[moduleIndex.toNat]!
    if frameworkModule client then
      if nonvacuousName declarationName then
        match constant with
        | .defnInfo definition =>
            if propositionResult definition.type then
              nonvacuousFrameworks := nonvacuousFrameworks.insert client
        | _ => pure ()
    let foundationImports := directImports[client]?
    let frameworkImports := directFrameworkImports[client]?
    let compositionImports := directCompositionImports[client]?
    if foundationImports.isNone && frameworkImports.isNone &&
        compositionImports.isNone then
      continue
    checkedDeclarations := checkedDeclarations + 1
    for usedName in constant.getUsedConstantsAsSet.toList do
      let some importedIndex := environment.getModuleIdxFor? usedName
        | continue
      let importedModule :=
        environment.allImportedModuleNames[importedIndex.toNat]!
      if let some directlyImported := foundationImports then
        if directlyImported.contains importedModule then
          let clients := semanticClients.getD importedModule {}
          semanticClients :=
            semanticClients.insert importedModule (clients.insert client)
          if frameworkModule client then
            let usedFoundations :=
              frameworkDeclarationFoundations.getD declarationName {}
            frameworkDeclarationFoundations :=
              frameworkDeclarationFoundations.insert declarationName
                (usedFoundations.insert importedModule)
          else if primaryPaperModule client then
            let paperClients :=
              directPaperFoundationClients.getD importedModule {}
            directPaperFoundationClients :=
              directPaperFoundationClients.insert importedModule
                (paperClients.insert client)
      if let some directlyImported := frameworkImports then
        if directlyImported.contains importedModule then
          let clients := frameworkSemanticClients.getD importedModule {}
          frameworkSemanticClients :=
            frameworkSemanticClients.insert importedModule
              (clients.insert client)
          if nonvacuousName usedName then
            let nonvacuousClients :=
              nonvacuousSemanticClients.getD importedModule {}
            nonvacuousSemanticClients :=
              nonvacuousSemanticClients.insert importedModule
                (nonvacuousClients.insert client)
          let references := paperFrameworkReferences.getD client {}
          paperFrameworkReferences :=
            paperFrameworkReferences.insert client (references.insert usedName)
      if frameworkModule client &&
          (importedModule == client ||
            match compositionImports with
            | some directlyImported =>
                directlyImported.contains importedModule
            | none => false) then
        let references := frameworkDeclarationReferences.getD declarationName {}
        frameworkDeclarationReferences :=
          frameworkDeclarationReferences.insert declarationName
            (references.insert usedName)
      if let some directlyImported := compositionImports then
        if directlyImported.contains importedModule then
          let clients := compositionSemanticClients.getD importedModule {}
          compositionSemanticClients :=
            compositionSemanticClients.insert importedModule
              (clients.insert client)
          if nonvacuousName usedName then
            let nonvacuousClients :=
              compositionNonvacuousClients.getD importedModule {}
            compositionNonvacuousClients :=
              compositionNonvacuousClients.insert importedModule
                (nonvacuousClients.insert client)

  let mut propagationRounds : Nat := 0
  let mut changed := true
  while changed do
    changed := false
    propagationRounds := propagationRounds + 1
    for (declaration, references) in frameworkDeclarationReferences do
      let mut usedFoundations :=
        frameworkDeclarationFoundations.getD declaration {}
      for reference in references.toList do
        let inherited := frameworkDeclarationFoundations.getD reference {}
        for foundation in inherited.toList do
          unless usedFoundations.contains foundation do
            usedFoundations := usedFoundations.insert foundation
            changed := true
      frameworkDeclarationFoundations :=
        frameworkDeclarationFoundations.insert declaration usedFoundations

  let mut groundedPaperClients := directPaperFoundationClients
  for (paper, references) in paperFrameworkReferences do
    for reference in references.toList do
      let inherited := frameworkDeclarationFoundations.getD reference {}
      for foundation in inherited.toList do
        let clients := groundedPaperClients.getD foundation {}
        groundedPaperClients :=
          groundedPaperClients.insert foundation (clients.insert paper)

  let mut dependencies : Nat := 0
  let mut frameworkDependencies : Nat := 0
  let mut nonvacuousDependencies : Nat := 0
  let mut compositionDependencies : Nat := 0
  let mut sourceDependencies : Nat := 0
  let mut crossDomainFoundations : Nat := 0
  let mut specializedFoundations : Nat := 0
  let mut failures := portfolioFailures
  let mut componentResults : NameSet := {}
  let mut componentWitnesses : Nat := 0
  for (result, framework, witnesses) in reviewedFrameworkComponents do
    if componentResults.contains result then
      failures := failures.push s!"{result}: duplicate reviewed framework component"
    componentResults := componentResults.insert result
    match environment.find? result with
    | some (.defnInfo definition) =>
        unless nonvacuousName result && propositionResult definition.type do
          failures := failures.push s!"{result}: component is not a proposition-valued nonvacuous result"
    | _ => failures := failures.push s!"{result}: missing nonvacuous component definition"
    let resultOwner := (environment.getModuleIdxFor? result).map fun index =>
      environment.allImportedModuleNames[index.toNat]!
    unless resultOwner == some framework && frameworkModule framework do
      failures := failures.push s!"{result}: component does not belong to its registered framework"
    let mut clients : NameSet := {}
    for witness in witnesses do
      let some index := environment.getModuleIdxFor? witness
        | failures := failures.push s!"{witness}: missing component witness owner"
          continue
      let client := environment.allImportedModuleNames[index.toNat]!
      unless primaryPapers.contains client &&
          (directFrameworkImports.getD client {}).contains framework do
        failures := failures.push s!"{witness}: component witness is not a direct primary-paper client"
      clients := clients.insert client
      match environment.find? witness with
      | some (.thmInfo declaration) =>
          unless positiveComponentResult result declaration.type do
            failures := failures.push s!"{witness}: nonvacuous component is absent from its positive conclusion"
          if componentResultInPremise result declaration.type then
            failures := failures.push s!"{witness}: component witness assumes its own nonvacuous result"
      | _ => failures := failures.push s!"{witness}: component witness is not a theorem"
      componentWitnesses := componentWitnesses + 1
    if clients.toList.length < 2 then
      failures := failures.push s!"{result}: component needs two independent primary-paper witnesses"
  for foundation in foundations do
    if foundation.toString.startsWith "PhysicsLogic.Philosophy." &&
        !portfolios.threeFamilyFoundationRequirements.contains
          foundation.toString then
      failures := failures.push
        s!"{foundation}: every domain-neutral philosophy module requires at \
          least three actual source-grounded physics families"
    let clients := semanticClients.getD foundation {}
    let count := clients.toList.length
    dependencies := dependencies + count
    if count < 2 then
      failures := failures.push
        s!"{foundation}: only {count} direct downstream physics clients \
          actually reference its elaborated semantic declarations"

    let paperClients := groundedPaperClients.getD foundation {}
    let paperCount := paperClients.toList.length
    sourceDependencies := sourceDependencies + paperCount
    if paperCount < 2 then
      failures := failures.push
        s!"{foundation}: only {paperCount} source-certified primary-paper \
          clients have actual elaborated declaration dependencies"
    let mut families : Std.TreeMap String Unit := {}
    for paper in paperClients.toList do
      if let some family := paperFamilies[paper]? then
        families := families.insert family ()
    let familyCount := families.size
    let familyNames :=
      String.intercalate ", " (families.toList.map Prod.fst)
    if portfolios.singleFamilyFoundationScopes.contains foundation.toString then
      specializedFoundations := specializedFoundations + 1
      if familyCount != 1 then
        failures := failures.push
          s!"{foundation}: declared physically specialized source scope is \
            stale or ungrounded ({familyCount} actual physics families)"
    else
      crossDomainFoundations := crossDomainFoundations + 1
      if familyCount < 2 then
        failures := failures.push
          s!"{foundation}: domain-neutral foundation has only {familyCount} \
            actual source-grounded physics families"
      else if
          portfolios.threeFamilyFoundationRequirements.contains
            foundation.toString && familyCount < 3 then
        failures := failures.push
          s!"{foundation}: reviewed domain-neutral foundation requires at \
            least three actual source-grounded physics families, found \
            {familyCount} ({familyNames})"
      else if foundation.toString.startsWith "PhysicsLogic.Paradigm." &&
          familyCount >= 3 &&
          !portfolios.threeFamilyFoundationRequirements.contains
            foundation.toString then
        failures := failures.push
          s!"{foundation}: a domain-neutral paradigm with at least three \
            actual source-grounded physics families requires an explicitly \
            reviewed three-family source registration"
      else if families.contains "particle-quantum-field-theory" &&
          families.contains "string-holography" && familyCount == 2 then
        failures := failures.push
          s!"{foundation}: domain-neutral source portfolio has no actual \
            validation outside high-energy theory"

  for framework in frameworks do
    unless nonvacuousFrameworks.contains framework do
      failures := failures.push
        s!"{framework}: no elaborated proposition-valued nonvacuous \
          physical-result definition"
    let clients := frameworkSemanticClients.getD framework {}
    let count := clients.toList.length
    frameworkDependencies := frameworkDependencies + count
    if count < 2 then
      failures := failures.push
        s!"{framework}: only {count} independent primary-paper clients \
          actually reference its elaborated technical-framework declarations"
    let nonvacuousClients := nonvacuousSemanticClients.getD framework {}
    let nonvacuousCount := nonvacuousClients.toList.length
    nonvacuousDependencies := nonvacuousDependencies + nonvacuousCount
    if nonvacuousCount < 2 then
      failures := failures.push
        s!"{framework}: only {nonvacuousCount} independent primary-paper \
          clients actually use its elaborated nonvacuous physical result"

  for parent in frameworks do
    let some imported := directCompositionImports[parent]?
      | continue
    for child in imported.toList do
      compositionDependencies := compositionDependencies + 1
      let clients := compositionSemanticClients.getD child {}
      unless clients.contains parent do
        failures := failures.push
          s!"{parent}: directly imports {child} without actually using \
            its elaborated technical-framework declarations"
      let nonvacuousClients := compositionNonvacuousClients.getD child {}
      unless nonvacuousClients.contains parent do
        failures := failures.push
          s!"{parent}: directly imports {child} without actually using \
            its elaborated nonvacuous physical-result proposition"

  if compositionDependencies == 0 then
    failures := failures.push
      "No active technical-framework composition edges were inspected"

  unless failures.isEmpty do
    throwError "Foundational or technical-framework semantic reuse audit \
      failed:\n{String.intercalate "\n" failures.toList}"

  logInfo m!"Foundational semantic reuse passed: \
    {foundations.size} philosophy/paradigm modules, \
    {dependencies} actual direct downstream dependencies, \
    {checkedDeclarations} inspected physics declarations."
  let reviewedPhilosophyFoundations :=
    portfolios.threeFamilyFoundationRequirements.toList.filter fun entry =>
      entry.1.startsWith "PhysicsLogic.Philosophy."
  let reviewedParadigmFoundations :=
    portfolios.threeFamilyFoundationRequirements.toList.filter fun entry =>
      entry.1.startsWith "PhysicsLogic.Paradigm."
  logInfo m!"Primary-source foundation portfolio coverage passed: \
    {portfolios.families.size} physics families, {paperFamilies.size} \
    classified primary papers, {crossDomainFoundations} domain-neutral \
    multi-family foundations, \
    all {reviewedPhilosophyFoundations.length} philosophy foundations and \
    {reviewedParadigmFoundations.length} registered paradigm modules have \
    elaborated clients across at least three registered families, \
    {specializedFoundations} explicitly scoped \
    paradigms, {sourceDependencies} actual paper-to-foundation declaration \
    dependencies, and {propagationRounds} framework propagation rounds."
  logInfo m!"Technical-framework semantic reuse passed: \
    {frameworks.size} shared technical frameworks, \
    {frameworkDependencies} actual independent primary-paper dependencies."
  logInfo m!"Registered framework-component reuse passed: {componentResults.toList.length} \
    nonvacuous result contracts, {componentWitnesses} primary-paper conclusion witnesses."
  logInfo m!"Technical-framework elaborated nonvacuity passed: \
    {nonvacuousFrameworks.toList.length} shared technical frameworks \
    define proposition-valued nonvacuous physical results."
  logInfo m!"Technical-framework nonvacuous semantic reuse passed: \
    {frameworks.size} shared technical frameworks, \
    {nonvacuousDependencies} actual independent primary-paper dependencies."
  logInfo m!"Technical-framework composition reuse passed: \
    {compositionDependencies} directly imported framework edges have \
    actual elaborated semantic dependencies."
  logInfo m!"Technical-framework composition nonvacuity passed: \
    {compositionDependencies} directly imported framework edges actually \
    consume their children's elaborated physical results."
  logInfo m!"This automated reuse audit does not establish physical fidelity or human semantic review."

audit_foundational_semantic_reuse
