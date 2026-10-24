import PhysicsLogic.Papers.OppenheimerVolkoff1939
import PhysicsLogic.Papers.OppenheimerVolkoff1939.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Oppenheimer--Volkoff 1939

Every source atom is interpreted by a paper-local proposition. Every declared
route is certified through a substantive theorem in the primary paper module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.OppenheimerVolkoff1939

open PhysicsLogic.Logic

structure SemanticContext (T : OppenheimerVolkoffTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : OppenheimerVolkoffTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .relativisticEquilibriumSetup =>
      context.framework.RelativisticEquilibriumSetup
  | .relativisticEquilibriumCalculation =>
      context.framework.RelativisticEquilibriumCalculation
  | .relativisticEquilibriumSystem =>
      context.framework.EstablishedRelativisticEquilibriumSystem
  | .relativisticHydrostaticFormulaPackage =>
      context.framework.RelativisticHydrostaticFormulaPackageAt
  | .coldNeutronIntegrationSetup =>
      context.framework.ColdNeutronIntegrationLocalSetup
  | .coldNeutronIntegrationCalculation =>
      context.framework.ColdNeutronIntegrationCalculation
  | .coldNeutronEquilibriumFamily =>
      context.framework.EstablishedColdNeutronEquilibriumFamily
  | .coldNeutronEquationOfStateFormulaPackage =>
      context.framework.SelectedColdNeutronEquationOfStateFormulaPackageAt
  | .coldNeutronVacuumSurface =>
      context.framework.SelectedColdNeutronVacuumSurfaceAt
  | .equilibriumMassCurveCalculation =>
      context.framework.EquilibriumMassCurveCalculation
  | .equilibriumMassCurve =>
      context.framework.EstablishedEquilibriumMassCurve
  | .gravitationalBindingMassAccounting =>
      context.framework.SelectedGravitationalBindingMassAt
  | .stabilitySetup => context.framework.StabilityLocalSetup
  | .stabilityCalculation => context.framework.StabilityCalculation
  | .stabilityClassification =>
      context.framework.EstablishedStabilityClassification
  | .tolmanComparisonSetup =>
      context.framework.TolmanComparisonLocalSetup
  | .tolmanComparisonCalculation =>
      context.framework.TolmanComparisonCalculation
  | .tolmanComparison => context.framework.EstablishedTolmanComparison
  | .stellarMatterScopeSetup =>
      context.framework.StellarMatterScopeLocalSetup
  | .stellarMatterScopeAssessment =>
      context.framework.StellarMatterScopeAssessment
  | .importedStellarMassBounds =>
      context.framework.minimumStableNeutronCoreMassEstimatedAt
          context.framework.minimumCoreMass context.framework.selectedCore
            .highDensityExtrapolation ∧
        context.framework.ordinaryMatterCollapseThresholdImportedAt
            context.framework.ordinaryStarThresholdMass
              context.framework.selectedCore .highDensityExtrapolation ∧
          context.framework.idealNeutronCoreRangeLimitedAt
            context.framework.minimumCoreMass context.framework.limitingMass
              context.framework.ordinaryStarThresholdMass
                context.framework.selectedCore .highDensityExtrapolation
  | .repulsiveForceFiniteBound =>
      context.framework.repulsiveForcesRelaxLimitFromToAt
          context.framework.limitingMass
            context.framework.repulsiveForceUpperMassBound
              context.framework.highDensityRepulsiveModel
                context.framework.selectedCore .highDensityExtrapolation ∧
        context.framework.positiveEnergyPressureBoundRetainsFiniteMassLimitAt
          context.framework.highDensityRepulsiveModel
            context.framework.repulsiveForceUpperMassBound
              context.framework.selectedCore .highDensityExtrapolation
  | .nonstaticEvolutionScope =>
      context.framework.staticModelDoesNotDetermineNonstaticEvolutionAt
          context.framework.selectedCore .stellarEvolutionOutlook ∧
        context.framework.nonstaticSolutionsRequiredForLongTimeBehaviorAt
            context.framework.selectedCore .stellarEvolutionOutlook ∧
          ¬context.framework.blackHoleOrHorizonConclusionEstablishedAt
            context.framework.selectedCore
  | .contractionExpectation =>
      context.framework.indefiniteContractionExpectedAt
          context.framework.indefiniteContractionProcess
            context.framework.selectedCore .stellarEvolutionOutlook ∧
        context.framework.contractionSlowsForDistantObserverAt
          context.framework.indefiniteContractionProcess
            context.framework.selectedCore .stellarEvolutionOutlook
  | .qualifiedStellarMatterConclusion =>
      context.framework.EstablishedQualifiedStellarMatterConclusion
  | .completeScopedResult => context.framework.CompleteScopedResult

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

/-- Certification keeps the actual mass and pressure derivatives obtained from equations (3)-(5). -/
theorem equilibrium_atom_retains_actual_radial_system
    (context : SemanticContext T) (equilibrium : context.interpretAtom .relativisticEquilibriumSystem)
    (radius : Real)
    (interior : context.framework.RegularInteriorPointAt context.framework.relativisticEquilibriumEquations
      context.framework.coldNeutronEquationOfState radius) :
    (context.framework.radialFieldsAt context.framework.relativisticEquilibriumEquations
      context.framework.coldNeutronEquationOfState).FirstOrderSystemAt radius :=
  context.framework.established_equilibrium_retains_actual_radial_system equilibrium radius interior

/-- The family atom includes a positive actual source and a nonzero gravitational mass slope. -/
theorem neutron_family_atom_exhibits_nonvacuous_radial_mass_growth
    (context : SemanticContext T) (family : context.interpretAtom .coldNeutronEquilibriumFamily) :
    context.framework.selectedRadialMassProfile.NonvacuousMassGrowthAt
      context.framework.coldNeutronEquationOfStateFormulaReadout.geometrizedRadiusValue :=
  context.framework.neutron_family_exhibits_nonvacuous_radial_mass_growth family

/-- The mass-curve atom retains the attained Table I bound over its family. -/
theorem mass_curve_atom_retains_attained_universal_solar_mass_bound
    (context : SemanticContext T)
    (curve : context.interpretAtom .equilibriumMassCurve) :
    context.framework.coldNeutronEquilibriumMassSupportedAt
        context.framework.limitingMass context.framework.selectedCore
          .coldIdealNeutronGas ∧
      context.framework.massInSolarUnitsValueAt
          context.framework.limitingMass =
        Framework.reportedNumericalMaximumNeutronCoreMassSolar ∧
        ∀ candidate,
          context.framework.coldNeutronEquilibriumMassSupportedAt
              candidate context.framework.selectedCore
                .coldIdealNeutronGas →
            0 < context.framework.massInSolarUnitsValueAt candidate ∧
              context.framework.massInSolarUnitsValueAt candidate ≤
                Framework.reportedNumericalMaximumNeutronCoreMassSolar :=
  context.framework
    |>.numerical_mass_curve_retains_attained_universal_solar_mass_bound curve

/-- The same atom retains the distinct 0.71 table and rounded 0.7 reports. -/
theorem mass_curve_atom_distinguishes_table_maximum_from_rounded_prose
    (context : SemanticContext T)
    (curve : context.interpretAtom .equilibriumMassCurve) :
    context.framework.massInSolarUnitsValueAt
          context.framework.limitingMass =
        Framework.reportedNumericalMaximumNeutronCoreMassSolar ∧
      Framework.reportedRoundedMaximumNeutronCoreMassSolar <
          context.framework.massInSolarUnitsValueAt
            context.framework.limitingMass ∧
        context.framework.massInSolarUnitsValueAt
              context.framework.limitingMass -
            Framework.reportedRoundedMaximumNeutronCoreMassSolar =
          (1 : Real) / 100 :=
  context.framework
    |>.numerical_mass_curve_distinguishes_table_maximum_from_rounded_prose curve

/-- The same source-selected equilibrium retains its greater proper mass. -/
theorem mass_curve_atom_retains_positive_gravitational_binding_deficit
    (context : SemanticContext T)
    (curve : context.interpretAtom .equilibriumMassCurve) :
    context.framework.SelectedGravitationalBindingMassAt ∧
      context.framework.massInSolarUnitsValueAt
          context.framework.limitingMass <
        context.framework.massInSolarUnitsValueAt
          context.framework.fixedParticleNumberRestMass :=
  context.framework
    |>.numerical_mass_curve_retains_positive_gravitational_binding_deficit curve

/-- The assembled result retains the same nonvacuous cold-neutron bound. -/
theorem complete_result_atom_retains_attained_universal_solar_mass_bound
    (context : SemanticContext T)
    (complete : context.interpretAtom .completeScopedResult) :
    context.framework.coldNeutronEquilibriumMassSupportedAt
        context.framework.limitingMass context.framework.selectedCore
          .coldIdealNeutronGas ∧
      context.framework.massInSolarUnitsValueAt
          context.framework.limitingMass =
        Framework.reportedNumericalMaximumNeutronCoreMassSolar ∧
        ∀ candidate,
          context.framework.coldNeutronEquilibriumMassSupportedAt
              candidate context.framework.selectedCore
                .coldIdealNeutronGas →
            0 < context.framework.massInSolarUnitsValueAt candidate ∧
              context.framework.massInSolarUnitsValueAt candidate ≤
                Framework.reportedNumericalMaximumNeutronCoreMassSolar :=
  context.framework
    |>.complete_result_retains_attained_universal_solar_mass_bound complete

private theorem atomClaim
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem relativistic_equilibrium_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.RelativisticEquilibriumSetup)
    (calculation : context.framework.RelativisticEquilibriumCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativisticEquilibrium := by
  have setupClaim := atomClaim context .equilibriumSetup
    .relativisticEquilibriumSetup (by rfl) setup
  have calculationClaim := atomClaim context .equilibriumCalculation
    .relativisticEquilibriumCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom equilibriumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEquilibriumSetup, .supplyEquilibriumCalculation,
        .deriveEquilibriumSystem, .retainRelativisticHydrostaticFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEquilibriumSetup
        .equilibriumSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyEquilibriumCalculation
        .equilibriumCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEquilibriumSystem
        [.equilibriumSetup, .equilibriumCalculation]
          .equilibriumResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.equilibriumSetup, .equilibriumCalculation]
          premises .equilibriumSetup .relativisticEquilibriumSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.equilibriumSetup, .equilibriumCalculation]
          premises .equilibriumCalculation
            .relativisticEquilibriumCalculation (by simp) (by rfl)
      exact atomClaim context .equilibriumResult
        .relativisticEquilibriumSystem (by rfl)
        (context.framework
          |>.einstein_equations_establish_relativistic_hydrostatic_system
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .retainRelativisticHydrostaticFormula [.equilibriumResult]
          .equilibriumFormula (by decide)
      intro premises
      have equilibriumFromPremises := atomOfPremise context
        [.equilibriumResult] premises .equilibriumResult
          .relativisticEquilibriumSystem (by simp) (by rfl)
      exact atomClaim context .equilibriumFormula
        .relativisticHydrostaticFormulaPackage (by rfl)
        (context.framework
          |>.equations_five_nine_and_ten_retain_relativistic_hydrostatic_values
            equilibriumFromPremises)
  exact certifyRoute context .relativisticEquilibrium equilibriumRoute
    (by rfl)
    (by
      change routedArgument.RoutesSemanticallyCertified
        context.interpretAtom []
      intro routeId routeMem
      simp at routeMem)
    stepsSound
      (by rfl) (by rfl) (by rfl)

theorem cold_neutron_integration_route_is_semantically_realized
    (context : SemanticContext T)
    (equilibriumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativisticEquilibrium)
    (setup : context.framework.ColdNeutronIntegrationLocalSetup)
    (calculation : context.framework.ColdNeutronIntegrationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coldNeutronIntegration := by
  have setupClaim := atomClaim context .neutronSetup
    .coldNeutronIntegrationSetup (by rfl) setup
  have calculationClaim := atomClaim context .neutronCalculation
    .coldNeutronIntegrationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom neutronRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNeutronSetup, .supplyNeutronCalculation, .deriveNeutronFamily,
        .retainColdNeutronFormula, .deriveColdNeutronVacuumSurface]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNeutronSetup
        .neutronSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyNeutronCalculation
        .neutronCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveNeutronFamily
        [.equilibriumResult, .neutronSetup, .neutronCalculation]
          .neutronResult (by decide)
      intro premises
      have equilibriumFromPremises := atomOfPremise context
        [.equilibriumResult, .neutronSetup, .neutronCalculation]
          premises .equilibriumResult .relativisticEquilibriumSystem
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.equilibriumResult, .neutronSetup, .neutronCalculation]
          premises .neutronSetup .coldNeutronIntegrationSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.equilibriumResult, .neutronSetup, .neutronCalculation]
          premises .neutronCalculation .coldNeutronIntegrationCalculation
            (by simp) (by rfl)
      have fullSetup : context.framework.ColdNeutronIntegrationSetup :=
        ⟨equilibriumFromPremises, setupFromPremises⟩
      exact atomClaim context .neutronResult
        .coldNeutronEquilibriumFamily (by rfl)
        (context.framework
          |>.cold_neutron_equation_of_state_and_numerics_establish_equilibrium_family
            fullSetup calculationFromPremises)
    · apply certifyPremiseAwareStep context .retainColdNeutronFormula
        [.neutronResult] .neutronFormula (by decide)
      intro premises
      have familyFromPremises := atomOfPremise context
        [.neutronResult] premises .neutronResult
          .coldNeutronEquilibriumFamily (by simp) (by rfl)
      rcases familyFromPremises with
        ⟨_setup, _calculation, _equationOfState, _energyDensity,
          _numerical, _finiteParticles, formulaPackage, _surfaceInputs⟩
      exact atomClaim context .neutronFormula
        .coldNeutronEquationOfStateFormulaPackage (by rfl)
        formulaPackage
    · apply certifyPremiseAwareStep context
        .deriveColdNeutronVacuumSurface [.neutronResult]
          .neutronSurface (by decide)
      intro premises
      have familyFromPremises := atomOfPremise context
        [.neutronResult] premises .neutronResult
          .coldNeutronEquilibriumFamily (by simp) (by rfl)
      exact atomClaim context .neutronSurface
        .coldNeutronVacuumSurface (by rfl)
        (context.framework
          |>.cold_neutron_family_derives_vacuum_surface familyFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds neutronRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.relativisticEquilibrium]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact equilibriumCertificate
  exact certifyRoute context .coldNeutronIntegration neutronRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

/--
The cold-neutron result contains the original physical EOS and the system
derived by actual rescaling. The conflicting printed (19) is not a physical
derivative premise.
-/
theorem
    cold_neutron_result_retains_derived_rescaling_formula_package
    (context : SemanticContext T)
    (family : context.framework.EstablishedColdNeutronEquilibriumFamily) :
    context.framework.SelectedColdNeutronEquationOfStateFormulaPackageAt := by
  rcases family with
    ⟨_setup, _calculation, _equationOfState, _energyDensity, _numerical,
      _finiteParticles, formulaPackage, _surfaceInputs⟩
  exact formulaPackage

theorem neutron_family_atom_retains_actual_unit_rescaling
    (context : SemanticContext T)
    (family : context.interpretAtom .coldNeutronEquilibriumFamily) :
    context.framework.coldNeutronEquationOfStateFormulaReadout.RescalingIdentitiesAt
        context.framework.coldNeutronUnits.lengthUnit ∧
      context.framework.coldNeutronEquationOfStateFormulaReadout.DimensionlessUnitChoiceAt :=
  context.framework.neutron_family_retains_actual_unit_map family

theorem neutron_family_atom_exposes_printed_equation_nineteen_discrepancy
    (context : SemanticContext T)
    (family : context.interpretAtom .coldNeutronEquilibriumFamily) :
    context.framework.coldNeutronEquationOfStateFormulaReadout.DerivedDimensionlessSystemAt ∧
      ¬context.framework.coldNeutronEquationOfStateFormulaReadout.EquationsEighteenAndNineteenDimensionlessSystemAt :=
  context.framework.neutron_family_exposes_printed_equation_nineteen_discrepancy family

theorem equilibrium_mass_curve_route_is_semantically_realized
    (context : SemanticContext T)
    (equilibriumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativisticEquilibrium)
    (neutronCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .coldNeutronIntegration)
    (calculation : context.framework.EquilibriumMassCurveCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equilibriumMassCurve := by
  have calculationClaim := atomClaim context .massCurveCalculation
    .equilibriumMassCurveCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom massCurveRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyMassCurveCalculation, .deriveMassCurve,
        .retainGravitationalBindingMass]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyMassCurveCalculation
        .massCurveCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMassCurve
        [.neutronResult, .massCurveCalculation]
          .massCurveResult (by decide)
      intro premises
      have familyFromPremises := atomOfPremise context
        [.neutronResult, .massCurveCalculation]
          premises .neutronResult .coldNeutronEquilibriumFamily
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.neutronResult, .massCurveCalculation]
          premises .massCurveCalculation .equilibriumMassCurveCalculation
            (by simp) (by rfl)
      exact atomClaim context .massCurveResult .equilibriumMassCurve
        (by rfl)
        (context.framework
          |>.numerical_family_establishes_mass_curve_and_static_limit
            familyFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .retainGravitationalBindingMass
        [.massCurveResult] .massBinding (by decide)
      intro premises
      have curveFromPremises := atomOfPremise context
        [.massCurveResult] premises .massCurveResult .equilibriumMassCurve
          (by simp) (by rfl)
      exact atomClaim context .massBinding .gravitationalBindingMassAccounting
        (by rfl)
        (context.framework
          |>.numerical_mass_curve_retains_positive_gravitational_binding_deficit
            curveFromPremises).1
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds massCurveRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.coldNeutronIntegration, .relativisticEquilibrium]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact neutronCertificate
    · exact equilibriumCertificate
  exact certifyRoute context .equilibriumMassCurve massCurveRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem stability_classification_route_is_semantically_realized
    (context : SemanticContext T)
    (equilibriumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativisticEquilibrium)
    (neutronCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .coldNeutronIntegration)
    (massCurveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .equilibriumMassCurve)
    (setup : context.framework.StabilityLocalSetup)
    (calculation : context.framework.StabilityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stabilityClassification := by
  have setupClaim := atomClaim context .stabilitySetup
    .stabilitySetup (by rfl) setup
  have calculationClaim := atomClaim context .stabilityCalculation
    .stabilityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom stabilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStabilitySetup, .supplyStabilityCalculation,
        .deriveStabilityClassification]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateStabilitySetup
        .stabilitySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyStabilityCalculation
        .stabilityCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveStabilityClassification
        [.massCurveResult, .stabilitySetup, .stabilityCalculation]
          .stabilityResult (by decide)
      intro premises
      have massCurveFromPremises := atomOfPremise context
        [.massCurveResult, .stabilitySetup, .stabilityCalculation]
          premises .massCurveResult .equilibriumMassCurve
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.massCurveResult, .stabilitySetup, .stabilityCalculation]
          premises .stabilitySetup .stabilitySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.massCurveResult, .stabilitySetup, .stabilityCalculation]
          premises .stabilityCalculation .stabilityCalculation
            (by simp) (by rfl)
      have fullSetup : context.framework.StabilitySetup :=
        ⟨massCurveFromPremises, setupFromPremises⟩
      exact atomClaim context .stabilityResult .stabilityClassification
        (by rfl)
        (context.framework
          |>.free_energy_route_classifies_stable_and_unstable_branches
            fullSetup calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stabilityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.equilibriumMassCurve, .coldNeutronIntegration,
        .relativisticEquilibrium]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact massCurveCertificate
    · exact neutronCertificate
    · exact equilibriumCertificate
  exact certifyRoute context .stabilityClassification
    stabilityRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem tolman_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (equilibriumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativisticEquilibrium)
    (neutronCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .coldNeutronIntegration)
    (massCurveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .equilibriumMassCurve)
    (setup : context.framework.TolmanComparisonLocalSetup)
    (calculation : context.framework.TolmanComparisonCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .tolmanComparison := by
  have setupClaim := atomClaim context .tolmanSetup
    .tolmanComparisonSetup (by rfl) setup
  have calculationClaim := atomClaim context .tolmanCalculation
    .tolmanComparisonCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom tolmanRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTolmanSetup, .supplyTolmanCalculation, .deriveTolmanComparison]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTolmanSetup
        .tolmanSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyTolmanCalculation
        .tolmanCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveTolmanComparison
        [.massCurveResult, .tolmanSetup, .tolmanCalculation]
          .tolmanResult (by decide)
      intro premises
      have massCurveFromPremises := atomOfPremise context
        [.massCurveResult, .tolmanSetup, .tolmanCalculation]
          premises .massCurveResult .equilibriumMassCurve
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.massCurveResult, .tolmanSetup, .tolmanCalculation]
          premises .tolmanSetup .tolmanComparisonSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.massCurveResult, .tolmanSetup, .tolmanCalculation]
          premises .tolmanCalculation .tolmanComparisonCalculation
            (by simp) (by rfl)
      have fullSetup : context.framework.TolmanComparisonSetup :=
        ⟨massCurveFromPremises, setupFromPremises⟩
      exact atomClaim context .tolmanResult .tolmanComparison
        (by rfl)
        (context.framework
          |>.tolman_solutions_qualitatively_confirm_mass_limit_and_singular_branch
            fullSetup calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds tolmanRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.equilibriumMassCurve, .coldNeutronIntegration,
        .relativisticEquilibrium]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact massCurveCertificate
    · exact neutronCertificate
    · exact equilibriumCertificate
  exact certifyRoute context .tolmanComparison tolmanRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem stellar_matter_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (equilibriumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativisticEquilibrium)
    (neutronCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .coldNeutronIntegration)
    (massCurveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .equilibriumMassCurve)
    (stabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stabilityClassification)
    (tolmanCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .tolmanComparison)
    (setup : context.framework.StellarMatterScopeLocalSetup)
    (assessment : context.framework.StellarMatterScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stellarMatterScope := by
  have setupClaim := atomClaim context .scopeSetup
    .stellarMatterScopeSetup (by rfl) setup
  have assessmentClaim := atomClaim context .scopeAssessment
    .stellarMatterScopeAssessment (by rfl) assessment
  have fullSetupOfPremises
      (premises :
        argument.ClaimsHold context.interpretAtom
          [.massCurveResult, .stabilityResult, .tolmanResult,
            .scopeSetup, .scopeAssessment]) :
      context.framework.StellarMatterScopeSetup := by
    exact
      ⟨atomOfPremise context
          [.massCurveResult, .stabilityResult, .tolmanResult,
            .scopeSetup, .scopeAssessment]
          premises .massCurveResult .equilibriumMassCurve
            (by simp) (by rfl),
        atomOfPremise context
          [.massCurveResult, .stabilityResult, .tolmanResult,
            .scopeSetup, .scopeAssessment]
          premises .stabilityResult .stabilityClassification
            (by simp) (by rfl),
        atomOfPremise context
          [.massCurveResult, .stabilityResult, .tolmanResult,
            .scopeSetup, .scopeAssessment]
          premises .tolmanResult .tolmanComparison
            (by simp) (by rfl),
        atomOfPremise context
          [.massCurveResult, .stabilityResult, .tolmanResult,
            .scopeSetup, .scopeAssessment]
          premises .scopeSetup .stellarMatterScopeSetup
            (by simp) (by rfl)⟩
  have assessmentOfPremises
      (premises :
        argument.ClaimsHold context.interpretAtom
          [.massCurveResult, .stabilityResult, .tolmanResult,
            .scopeSetup, .scopeAssessment]) :
      context.framework.StellarMatterScopeAssessment :=
    atomOfPremise context
      [.massCurveResult, .stabilityResult, .tolmanResult,
        .scopeSetup, .scopeAssessment]
      premises .scopeAssessment .stellarMatterScopeAssessment
        (by simp) (by rfl)
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeSetup, .supplyScopeAssessment, .retainImportedBounds,
        .retainRepulsiveBound, .retainNonstaticScope,
        .retainContractionExpectation,
        .deriveQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeSetup
        .scopeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyScopeAssessment
        .scopeAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .retainImportedBounds
        [.massCurveResult, .stabilityResult, .tolmanResult,
          .scopeSetup, .scopeAssessment] .importedBounds
          (by decide)
      intro premises
      have fullSetup := fullSetupOfPremises premises
      have assessmentFromPremises := assessmentOfPremises premises
      rcases assessmentFromPremises fullSetup with
        ⟨minimum, ordinary, range, _uncertainty, _attraction, _repulsion,
          _relaxedBound, _finiteBound, _staticScope, _nonstatic,
          _contraction, _slowing, _noHorizon⟩
      exact atomClaim context .importedBounds .importedStellarMassBounds
        (by rfl) ⟨minimum, ordinary, range⟩
    · apply certifyPremiseAwareStep context .retainRepulsiveBound
        [.massCurveResult, .stabilityResult, .tolmanResult,
          .scopeSetup, .scopeAssessment] .repulsiveBound
          (by decide)
      intro premises
      have fullSetup := fullSetupOfPremises premises
      have assessmentFromPremises := assessmentOfPremises premises
      rcases assessmentFromPremises fullSetup with
        ⟨_minimum, _ordinary, _range, _uncertainty, _attraction,
          _repulsion, relaxedBound, finiteBound, _staticScope,
          _nonstatic, _contraction, _slowing, _noHorizon⟩
      exact atomClaim context .repulsiveBound .repulsiveForceFiniteBound
        (by rfl) ⟨relaxedBound, finiteBound⟩
    · apply certifyPremiseAwareStep context .retainNonstaticScope
        [.massCurveResult, .stabilityResult, .tolmanResult,
          .scopeSetup, .scopeAssessment] .nonstaticScope
          (by decide)
      intro premises
      have fullSetup := fullSetupOfPremises premises
      have assessmentFromPremises := assessmentOfPremises premises
      rcases assessmentFromPremises fullSetup with
        ⟨_minimum, _ordinary, _range, _uncertainty, _attraction,
          _repulsion, _relaxedBound, _finiteBound, staticScope,
          nonstatic, _contraction, _slowing, noHorizon⟩
      exact atomClaim context .nonstaticScope .nonstaticEvolutionScope
        (by rfl) ⟨staticScope, nonstatic, noHorizon⟩
    · apply certifyPremiseAwareStep context
        .retainContractionExpectation
        [.massCurveResult, .stabilityResult, .tolmanResult,
          .scopeSetup, .scopeAssessment] .contractionExpectation
          (by decide)
      intro premises
      have fullSetup := fullSetupOfPremises premises
      have assessmentFromPremises := assessmentOfPremises premises
      rcases assessmentFromPremises fullSetup with
        ⟨_minimum, _ordinary, _range, _uncertainty, _attraction,
          _repulsion, _relaxedBound, _finiteBound, _staticScope,
          _nonstatic, contraction, slowing, _noHorizon⟩
      exact atomClaim context .contractionExpectation
        .contractionExpectation (by rfl) ⟨contraction, slowing⟩
    · apply certifyPremiseAwareStep context .deriveQualifiedScope
        [.massCurveResult, .stabilityResult, .tolmanResult,
          .scopeSetup, .scopeAssessment, .importedBounds,
          .repulsiveBound, .nonstaticScope, .contractionExpectation]
          .scopeResult (by decide)
      intro premises
      have basePremises :
          argument.ClaimsHold context.interpretAtom
            [.massCurveResult, .stabilityResult, .tolmanResult,
              .scopeSetup, .scopeAssessment] := by
        intro claim claimMem
        simp at claimMem
        rcases claimMem with rfl | rfl | rfl | rfl | rfl
        · exact premises .massCurveResult (by simp)
        · exact premises .stabilityResult (by simp)
        · exact premises .tolmanResult (by simp)
        · exact premises .scopeSetup (by simp)
        · exact premises .scopeAssessment (by simp)
      have fullSetup := fullSetupOfPremises basePremises
      have assessmentFromPremises := assessmentOfPremises basePremises
      have importedBoundsFromPremises := atomOfPremise context
        [.massCurveResult, .stabilityResult, .tolmanResult,
          .scopeSetup, .scopeAssessment, .importedBounds,
          .repulsiveBound, .nonstaticScope, .contractionExpectation]
          premises .importedBounds .importedStellarMassBounds
            (by simp) (by rfl)
      have repulsiveFromPremises := atomOfPremise context
        [.massCurveResult, .stabilityResult, .tolmanResult,
          .scopeSetup, .scopeAssessment, .importedBounds,
          .repulsiveBound, .nonstaticScope, .contractionExpectation]
          premises .repulsiveBound .repulsiveForceFiniteBound
            (by simp) (by rfl)
      have nonstaticFromPremises := atomOfPremise context
        [.massCurveResult, .stabilityResult, .tolmanResult,
          .scopeSetup, .scopeAssessment, .importedBounds,
          .repulsiveBound, .nonstaticScope, .contractionExpectation]
          premises .nonstaticScope .nonstaticEvolutionScope
            (by simp) (by rfl)
      have contractionFromPremises := atomOfPremise context
        [.massCurveResult, .stabilityResult, .tolmanResult,
          .scopeSetup, .scopeAssessment, .importedBounds,
          .repulsiveBound, .nonstaticScope, .contractionExpectation]
          premises .contractionExpectation .contractionExpectation
            (by simp) (by rfl)
      rcases assessmentFromPremises fullSetup with
        ⟨_minimum, _ordinary, _range, uncertainty, _attraction,
          _repulsion, _relaxedBound, _finiteBound, _staticScope,
          _nonstatic, _contraction, _slowing, _noHorizon⟩
      exact atomClaim context .scopeResult
        .qualifiedStellarMatterConclusion (by rfl)
        ⟨fullSetup, assessmentFromPremises, importedBoundsFromPremises.2.2,
          uncertainty, repulsiveFromPremises.1,
          repulsiveFromPremises.2, nonstaticFromPremises.2.1,
          contractionFromPremises.1, nonstaticFromPremises.2.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.equilibriumMassCurve, .stabilityClassification, .tolmanComparison,
        .coldNeutronIntegration, .relativisticEquilibrium]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact massCurveCertificate
    · exact stabilityCertificate
    · exact tolmanCertificate
    · exact neutronCertificate
    · exact equilibriumCertificate
  exact certifyRoute context .stellarMatterScope scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (equilibriumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativisticEquilibrium)
    (neutronCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .coldNeutronIntegration)
    (massCurveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .equilibriumMassCurve)
    (stabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stabilityClassification)
    (tolmanCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .tolmanComparison)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stellarMatterScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.combineCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .combineCompleteResult
      [.equilibriumResult, .neutronResult, .massCurveResult,
        .stabilityResult, .tolmanResult, .scopeResult]
      .completeResult (by decide)
    intro premises
    have equilibriumFromPremises := atomOfPremise context
      [.equilibriumResult, .neutronResult, .massCurveResult,
        .stabilityResult, .tolmanResult, .scopeResult]
        premises .equilibriumResult .relativisticEquilibriumSystem
          (by simp) (by rfl)
    have neutronFromPremises := atomOfPremise context
      [.equilibriumResult, .neutronResult, .massCurveResult,
        .stabilityResult, .tolmanResult, .scopeResult]
        premises .neutronResult .coldNeutronEquilibriumFamily
          (by simp) (by rfl)
    have massCurveFromPremises := atomOfPremise context
      [.equilibriumResult, .neutronResult, .massCurveResult,
        .stabilityResult, .tolmanResult, .scopeResult]
        premises .massCurveResult .equilibriumMassCurve
          (by simp) (by rfl)
    have stabilityFromPremises := atomOfPremise context
      [.equilibriumResult, .neutronResult, .massCurveResult,
        .stabilityResult, .tolmanResult, .scopeResult]
        premises .stabilityResult .stabilityClassification
          (by simp) (by rfl)
    have tolmanFromPremises := atomOfPremise context
      [.equilibriumResult, .neutronResult, .massCurveResult,
        .stabilityResult, .tolmanResult, .scopeResult]
        premises .tolmanResult .tolmanComparison
          (by simp) (by rfl)
    have scopeFromPremises := atomOfPremise context
      [.equilibriumResult, .neutronResult, .massCurveResult,
        .stabilityResult, .tolmanResult, .scopeResult]
        premises .scopeResult .qualifiedStellarMatterConclusion
          (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
      (context.framework
        |>.independent_routes_establish_complete_scoped_result
          equilibriumFromPremises neutronFromPremises massCurveFromPremises
            stabilityFromPremises tolmanFromPremises scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.relativisticEquilibrium, .coldNeutronIntegration,
        .equilibriumMassCurve, .stabilityClassification, .tolmanComparison,
        .stellarMatterScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact equilibriumCertificate
    · exact neutronCertificate
    · exact massCurveCertificate
    · exact stabilityCertificate
    · exact tolmanCertificate
    · exact scopeCertificate
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

/-- Raw paper-local inputs construct every Oppenheimer-Volkoff route in order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (equilibriumSetup : context.framework.RelativisticEquilibriumSetup)
    (equilibriumCalculation :
      context.framework.RelativisticEquilibriumCalculation)
    (neutronSetup : context.framework.ColdNeutronIntegrationLocalSetup)
    (neutronCalculation :
      context.framework.ColdNeutronIntegrationCalculation)
    (massCurveCalculation :
      context.framework.EquilibriumMassCurveCalculation)
    (stabilitySetup : context.framework.StabilityLocalSetup)
    (stabilityCalculation : context.framework.StabilityCalculation)
    (tolmanSetup : context.framework.TolmanComparisonLocalSetup)
    (tolmanCalculation : context.framework.TolmanComparisonCalculation)
    (scopeSetup : context.framework.StellarMatterScopeLocalSetup)
    (scopeAssessment : context.framework.StellarMatterScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have equilibriumCertificate :=
    relativistic_equilibrium_route_is_semantically_realized context
      equilibriumSetup equilibriumCalculation
  have neutronCertificate :=
    cold_neutron_integration_route_is_semantically_realized context
      equilibriumCertificate neutronSetup neutronCalculation
  have massCurveCertificate :=
    equilibrium_mass_curve_route_is_semantically_realized context
      equilibriumCertificate neutronCertificate massCurveCalculation
  have stabilityCertificate :=
    stability_classification_route_is_semantically_realized context
      equilibriumCertificate neutronCertificate massCurveCertificate
        stabilitySetup stabilityCalculation
  have tolmanCertificate :=
    tolman_comparison_route_is_semantically_realized context
      equilibriumCertificate neutronCertificate massCurveCertificate
        tolmanSetup tolmanCalculation
  have scopeCertificate :=
    stellar_matter_scope_route_is_semantically_realized context
      equilibriumCertificate neutronCertificate massCurveCertificate
        stabilityCertificate tolmanCertificate scopeSetup scopeAssessment
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized context
      equilibriumCertificate neutronCertificate massCurveCertificate
        stabilityCertificate tolmanCertificate scopeCertificate
  intro routeId _
  cases routeId <;> assumption

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (equilibriumSetup : context.framework.RelativisticEquilibriumSetup)
    (equilibriumCalculation :
      context.framework.RelativisticEquilibriumCalculation)
    (neutronSetup : context.framework.ColdNeutronIntegrationLocalSetup)
    (neutronCalculation :
      context.framework.ColdNeutronIntegrationCalculation)
    (massCurveCalculation :
      context.framework.EquilibriumMassCurveCalculation)
    (stabilitySetup : context.framework.StabilityLocalSetup)
    (stabilityCalculation : context.framework.StabilityCalculation)
    (tolmanSetup : context.framework.TolmanComparisonLocalSetup)
    (tolmanCalculation : context.framework.TolmanComparisonCalculation)
    (scopeSetup : context.framework.StellarMatterScopeLocalSetup)
    (scopeAssessment : context.framework.StellarMatterScopeAssessment) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context equilibriumSetup
      equilibriumCalculation neutronSetup neutronCalculation
        massCurveCalculation stabilitySetup stabilityCalculation
          tolmanSetup tolmanCalculation scopeSetup scopeAssessment
  intro routeId
  exact routesCertified routeId (by cases routeId <;> native_decide)

end SemanticContext

end PhysicsLogic.Papers.OppenheimerVolkoff1939
