import PhysicsLogic.Papers.Stanley1968
import PhysicsLogic.Papers.Stanley1968.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Stanley 1968

Every source-map atom is interpreted by the paper-local spin-model,
partition-function, large-parameter, special-case, heuristic, utility, or
critical-scope semantics.  Every declared route has a checked realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Stanley1968

open PhysicsLogic.Logic

structure SemanticContext (T : StanleyTypes) where
  framework : SphericalLimitFramework T
  selectedMethod : T.ApproximationMethod

namespace SemanticContext

variable {T : StanleyTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .modelDefinitions => context.framework.ModelDefinitions
  | .spinFamilyVaries => context.framework.SpinDimensionFamilyVaries
  | .noncriticalTemperatureSetup =>
      context.framework.SelectedNoncriticalTemperatureSetup
  | .sharedLargeParameterSetup =>
      context.framework.toLargeParameterContext.LargeParameterSetupAt
        () context.framework.NoncriticalFreeEnergySector
  | .normalizedPartitionSetup => context.framework.NormalizedPartitionSetup
  | .constraintIntegralCalculation =>
      context.framework.ConstraintIntegralCalculation
  | .constraintIntegralResult => context.framework.ConstraintIntegralResult
  | .stationaryPointCalculation =>
      context.framework.StationaryPointCalculation
  | .stationaryPointResult => context.framework.StationaryPointResult
  | .normalizationCalculation =>
      context.framework.FreeEnergyNormalizationCalculation
  | .normalizationResult => context.framework.FreeEnergyNormalizationResult
  | .remainderCalculation => context.framework.RemainderCalculation
  | .vanishingRemainder => context.framework.JointRemainderVanishes
  | .sharedAsymptoticOrganization =>
      context.framework.toAsymptoticContributionContext
        |>.AsymptoticallyOrganizedAt
          () context.framework.NoncriticalFreeEnergySector
  | .freeEnergyLimitIdentification =>
      context.framework.FreeEnergyLimitIdentification
  | .establishedSphericalFreeEnergyLimit =>
      context.framework.EstablishedSphericalFreeEnergyLimit
  | .completeFreeEnergyDerivation =>
      context.framework.CompleteFreeEnergyDerivation
  | .highTemperatureCalculation =>
      context.framework.HighTemperatureSeriesCalculation
  | .tenTermAgreement =>
      context.framework.HighTemperatureAgreementThrough
        10 context.framework.selectedLattice
  | .linearChainSetup => context.framework.LinearChainSetup
  | .besselAsymptotic =>
      context.framework.besselAsymptoticCalculated
        context.framework.linearChainLattice
  | .linearChainCalculation => context.framework.LinearChainBesselCalculation
  | .exactLinearChainLimit =>
      LinearChainFormulaReadout.limitingFreeEnergyValue
          (context.framework.linearChainFormulaReadoutAt 1
            context.framework.selectedNoncriticalTemperature) =
        context.framework.limitingFreeEnergyValueAt
          context.framework.selectedNoncriticalTemperature /\
        LinearChainFormulaReadout.EquationTwentyNineAt
            (context.framework.linearChainFormulaReadoutAt 1
              context.framework.selectedNoncriticalTemperature) /\
          context.framework.exactLinearChainLimitMatchesSpherical
            context.framework.linearChainLattice
  | .mSphericalTheorem =>
      context.framework.mSphericalThermodynamicEquivalenceTheoremApplies
        context.framework.selectedLattice
  | .inverseSiteEnergyCalculation =>
      context.framework.InverseSiteEnergyCalculation
  | .inverseSiteEnergyChange =>
      context.framework.removedAuxiliaryCouplingsChangeEnergyByInverseSiteOrder
        context.framework.selectedLattice
  | .continuationAssessment =>
      context.framework.MSphericalContinuationAssessment
  | .continuationExpectation =>
      context.framework.mSphericalContinuationExpected
        context.framework.selectedLattice
  | .utilityAssessment =>
      context.framework.UtilityAssessment context.selectedMethod
  | .utilityAnchor =>
      context.framework.largeDimensionLimitIsAnchorFor context.selectedMethod
  | .approximationTest =>
      context.framework.methodTestedAgainstExactSphericalValues
        context.selectedMethod
  | .heisenbergApproximationExpectation =>
      context.framework.largeDimensionExpansionMayApproximateHeisenberg
        context.framework.selectedLattice
  | .finiteDimensionControlOpen =>
      ¬context.framework.finiteDimensionQuantitativeControlEstablished
        context.framework.selectedLattice
  | .criticalScopeAssessment =>
      context.framework.CriticalIndexScopeAssessment
  | .criticalOrderCommutationOpen =>
      ¬context.framework.criticalLimitOrderCommutationEstablished
        context.framework.selectedLattice
  | .criticalIndexAgreementOpen =>
      ¬context.framework.criticalIndexAgreementEstablished
        context.framework.selectedLattice
  | .discontinuityNotRuledOut =>
      ¬context.framework.discontinuousCriticalIndexBehaviorRuledOut
        context.framework.selectedLattice
  | .criticalScopeResult =>
      context.framework.NoncriticalFreeEnergyConvergence /\
        context.framework.CriticalTemperatureSetup /\
          ¬context.framework.criticalLimitOrderCommutationEstablished
              context.framework.selectedLattice /\
            ¬context.framework.criticalIndexAgreementEstablished
                context.framework.selectedLattice /\
              ¬context.framework.discontinuousCriticalIndexBehaviorRuledOut
                context.framework.selectedLattice

theorem the_remainder_atom_has_actual_rectangular_error_control
    (context : SemanticContext T)
    (vanishing : context.interpretAtom .vanishingRemainder)
    (tolerance : Real) (positive : 0 < tolerance) :
    ∃ dimensionBound siteBound : Nat, ∀ dimension : Nat,
      ∀ site : context.framework.fluctuationRemainderFamily.AdmissibleSite,
      dimensionBound ≤ dimension ->
        siteBound ≤ context.framework.siteCountCardinality site.val ->
          |context.framework.normalizedLogFluctuationRemainder dimension site.val
            context.framework.selectedLattice| < tolerance := by
  simpa only [sub_zero] using
    context.framework.fluctuationRemainderFamily.a_joint_limit_has_rectangular_error_control
      0 vanishing tolerance positive

theorem the_critical_scope_result_atom_retains_actual_free_energy_convergence
    (context : SemanticContext T)
    (result : context.interpretAtom .criticalScopeResult)
    (temperature : Real) (positive : 0 < temperature)
    (noncritical : context.framework.NoncriticalFreeEnergySector
      (context.framework.temperatureAtReal temperature))
    (domain : context.framework.temperatureInThermodynamicDomain
      (context.framework.temperatureAtReal temperature)) :
    context.framework.criticalFreeEnergyFamily.FixedTemperatureConvergenceAt temperature :=
  context.framework.represented_noncritical_convergence_is_an_actual_limit_of_the_appendix_free_energies
    result.2.1.2 result.1 temperature positive noncritical domain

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
    (stepId : StepId) (claimId : ClaimId)
    (stepLookup : argument.stepRule? stepId = some ([], claimId))
    (holds : argument.ClaimHolds context.interpretAtom claimId) :
    argument.StepSound context.interpretAtom stepId :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom stepId claimId
      (by decide) stepLookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (stepId : StepId) (claimId : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? stepId = some ([], claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  certifyPremiseFreeStep context stepId claimId stepLookup
    (atomClaim context claimId atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem atomOfPremiseIn
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

private theorem certifyPremiseAwareAtomStep
    (context : SemanticContext T)
    (stepId : StepId) (premiseIds : List ClaimId)
    (claimId : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? stepId = some (premiseIds, claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds ->
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom stepId premiseIds claimId
      (by decide) stepLookup (fun premises =>
        atomClaim context claimId atom formulaLookup (derive premises))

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

theorem model_family_setup_route_is_semantically_realized
    (context : SemanticContext T)
    (definitions : context.framework.ModelDefinitions)
    (varies : context.framework.SpinDimensionFamilyVaries)
    (temperature : context.framework.SelectedNoncriticalTemperatureSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modelFamilySetup := by
  have stepsSound :
      argument.StepsSound context.interpretAtom modelSetupRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateModelDefinitions, .stateFamilyVariation,
        .stateNoncriticalTemperature, .realizeSharedSetup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateModelDefinitions
        .definitions .modelDefinitions (by decide) (by rfl) definitions
    · exact certifyPremiseFreeAtomStep context .stateFamilyVariation
        .familyVariation .spinFamilyVaries (by decide) (by rfl) varies
    · exact certifyPremiseFreeAtomStep context .stateNoncriticalTemperature
        .temperatureSetup .noncriticalTemperatureSetup
          (by decide) (by rfl) temperature
    · apply certifyPremiseAwareAtomStep context .realizeSharedSetup
        [.familyVariation, .temperatureSetup]
          .sharedSetup .sharedLargeParameterSetup (by decide) (by rfl)
      intro premises
      have selectedVaries := atomOfPremiseIn context premises
        .familyVariation .spinFamilyVaries (by simp) (by rfl)
      have selectedTemperature := atomOfPremiseIn context premises
        .temperatureSetup .noncriticalTemperatureSetup (by simp) (by rfl)
      exact context.framework
        |>.model_family_realizes_shared_large_parameter_setup
          selectedVaries selectedTemperature
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds modelSetupRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .modelFamilySetup modelSetupRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem normalized_partition_free_energy_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modelFamilySetup)
    (partition : context.framework.NormalizedPartitionSetup)
    (constraintCalculation :
      context.framework.ConstraintIntegralCalculation)
    (stationaryCalculation : context.framework.StationaryPointCalculation)
    (normalizationCalculation :
      context.framework.FreeEnergyNormalizationCalculation)
    (remainderCalculation : context.framework.RemainderCalculation)
    (identification : context.framework.FreeEnergyLimitIdentification) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .normalizedPartitionFreeEnergy := by
  have stepsSound :
      argument.StepsSound context.interpretAtom freeEnergyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNormalizedPartition, .supplyConstraintCalculation,
        .deriveConstraintResult, .supplyStationaryCalculation,
        .deriveStationaryResult, .supplyNormalizationCalculation,
        .deriveNormalizationResult, .supplyRemainderCalculation,
        .deriveVanishingRemainder, .realizeAsymptoticOrganization,
        .supplyLimitIdentification,
        .establishSphericalLimit, .retainCompleteDerivation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateNormalizedPartition
        .partitionSetup .normalizedPartitionSetup
          (by decide) (by rfl) partition
    · exact certifyPremiseFreeAtomStep context .supplyConstraintCalculation
        .constraintCalculation .constraintIntegralCalculation
          (by decide) (by rfl) constraintCalculation
    · apply certifyPremiseAwareAtomStep context .deriveConstraintResult
        [.definitions, .partitionSetup, .constraintCalculation]
          .constraintResult .constraintIntegralResult (by decide) (by rfl)
      intro premises
      have definitions := atomOfPremiseIn context premises
        .definitions .modelDefinitions (by simp) (by rfl)
      have selectedPartition := atomOfPremiseIn context premises
        .partitionSetup .normalizedPartitionSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .constraintCalculation .constraintIntegralCalculation
          (by simp) (by rfl)
      exact selectedCalculation definitions selectedPartition
    · exact certifyPremiseFreeAtomStep context .supplyStationaryCalculation
        .stationaryCalculation .stationaryPointCalculation
          (by decide) (by rfl) stationaryCalculation
    · apply certifyPremiseAwareAtomStep context .deriveStationaryResult
        [.constraintResult, .stationaryCalculation] .stationaryResult
          .stationaryPointResult (by decide) (by rfl)
      intro premises
      have constraintResult := atomOfPremiseIn context premises
        .constraintResult .constraintIntegralResult (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .stationaryCalculation .stationaryPointCalculation
          (by simp) (by rfl)
      exact selectedCalculation constraintResult
    · exact certifyPremiseFreeAtomStep context
        .supplyNormalizationCalculation .normalizationCalculation
          .normalizationCalculation
          (by decide) (by rfl) normalizationCalculation
    · apply certifyPremiseAwareAtomStep context .deriveNormalizationResult
        [.partitionSetup, .normalizationCalculation] .normalizationResult
          .normalizationResult (by decide) (by rfl)
      intro premises
      have selectedPartition := atomOfPremiseIn context premises
        .partitionSetup .normalizedPartitionSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .normalizationCalculation .normalizationCalculation
          (by simp) (by rfl)
      exact selectedCalculation selectedPartition
    · exact certifyPremiseFreeAtomStep context .supplyRemainderCalculation
        .remainderCalculation .remainderCalculation
          (by decide) (by rfl) remainderCalculation
    · apply certifyPremiseAwareAtomStep context .deriveVanishingRemainder
        [.stationaryResult, .remainderCalculation] .remainderResult
          .vanishingRemainder (by decide) (by rfl)
      intro premises
      have stationaryResult := atomOfPremiseIn context premises
        .stationaryResult .stationaryPointResult (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .remainderCalculation .remainderCalculation (by simp) (by rfl)
      exact selectedCalculation stationaryResult
    · apply certifyPremiseAwareAtomStep context
        .realizeAsymptoticOrganization
        [.familyVariation, .temperatureSetup, .remainderResult]
          .asymptoticOrganization .sharedAsymptoticOrganization
          (by decide) (by rfl)
      intro premises
      have varies := atomOfPremiseIn context premises
        .familyVariation .spinFamilyVaries (by simp) (by rfl)
      have temperature := atomOfPremiseIn context premises
        .temperatureSetup .noncriticalTemperatureSetup (by simp) (by rfl)
      have remainder := atomOfPremiseIn context premises
        .remainderResult .vanishingRemainder (by simp) (by rfl)
      exact context.framework
        |>.normalized_remainder_realizes_shared_asymptotic_organization
          varies temperature remainder
    · exact certifyPremiseFreeAtomStep context .supplyLimitIdentification
        .limitIdentification .freeEnergyLimitIdentification
          (by decide) (by rfl) identification
    · apply certifyPremiseAwareAtomStep context .establishSphericalLimit
        [.sharedSetup, .asymptoticOrganization, .constraintResult,
          .stationaryResult, .normalizationResult, .remainderResult,
          .limitIdentification]
          .establishedLimit .establishedSphericalFreeEnergyLimit
          (by decide) (by rfl)
      intro premises
      have sharedSetup := atomOfPremiseIn context premises
        .sharedSetup .sharedLargeParameterSetup (by simp) (by rfl)
      have organization := atomOfPremiseIn context premises
        .asymptoticOrganization .sharedAsymptoticOrganization
          (by simp) (by rfl)
      have constraintResult := atomOfPremiseIn context premises
        .constraintResult .constraintIntegralResult (by simp) (by rfl)
      have stationaryResult := atomOfPremiseIn context premises
        .stationaryResult .stationaryPointResult (by simp) (by rfl)
      have normalizationResult := atomOfPremiseIn context premises
        .normalizationResult .normalizationResult (by simp) (by rfl)
      have remainder := atomOfPremiseIn context premises
        .remainderResult .vanishingRemainder (by simp) (by rfl)
      have selectedIdentification := atomOfPremiseIn context premises
        .limitIdentification .freeEnergyLimitIdentification
          (by simp) (by rfl)
      exact context.framework
        |>.selected_free_energy_outputs_establish_spherical_free_energy_limit
          sharedSetup organization constraintResult stationaryResult
            normalizationResult remainder selectedIdentification
    · apply certifyPremiseAwareAtomStep context .retainCompleteDerivation
        [.constraintResult, .stationaryResult, .normalizationResult,
          .remainderResult, .establishedLimit] .completeDerivation
          .completeFreeEnergyDerivation (by decide) (by rfl)
      intro premises
      have constraintResult := atomOfPremiseIn context premises
        .constraintResult .constraintIntegralResult (by simp) (by rfl)
      have stationaryResult := atomOfPremiseIn context premises
        .stationaryResult .stationaryPointResult (by simp) (by rfl)
      have normalizationResult := atomOfPremiseIn context premises
        .normalizationResult .normalizationResult (by simp) (by rfl)
      have remainder := atomOfPremiseIn context premises
        .remainderResult .vanishingRemainder (by simp) (by rfl)
      have established := atomOfPremiseIn context premises
        .establishedLimit .establishedSphericalFreeEnergyLimit
          (by simp) (by rfl)
      exact context.framework
        |>.selected_free_energy_outputs_retain_complete_derivation
          constraintResult stationaryResult normalizationResult
            remainder established.2.2.1 established
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds freeEnergyRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.modelFamilySetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact setupCertificate
  exact certifyRoute context .normalizedPartitionFreeEnergy
    freeEnergyRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem high_temperature_support_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modelFamilySetup)
    (calculation : context.framework.HighTemperatureSeriesCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .highTemperatureSupport := by
  have stepsSound :
      argument.StepsSound context.interpretAtom highTemperatureRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyHighTemperatureCalculation, .deriveTenTermAgreement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .supplyHighTemperatureCalculation .highTemperatureCalculation
          .highTemperatureCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveTenTermAgreement
        [.definitions, .highTemperatureCalculation]
          .highTemperatureAgreement .tenTermAgreement (by decide) (by rfl)
      intro premises
      have definitions := atomOfPremiseIn context premises
        .definitions .modelDefinitions (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .highTemperatureCalculation .highTemperatureCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.high_temperature_series_supplies_finite_order_support
          definitions selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds highTemperatureRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.modelFamilySetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact setupCertificate
  exact certifyRoute context .highTemperatureSupport highTemperatureRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem exact_linear_chain_check_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.LinearChainSetup)
    (bessel :
      context.framework.besselAsymptoticCalculated
        context.framework.linearChainLattice)
    (calculation : context.framework.LinearChainBesselCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactLinearChainCheck := by
  have stepsSound :
      argument.StepsSound context.interpretAtom linearChainRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLinearChainSetup, .supplyBesselAsymptotic,
        .supplyLinearChainCalculation, .deriveExactLinearChainLimit]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateLinearChainSetup
        .chainSetup .linearChainSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyBesselAsymptotic
        .besselAsymptotic .besselAsymptotic (by decide) (by rfl) bessel
    · exact certifyPremiseFreeAtomStep context .supplyLinearChainCalculation
        .chainCalculation .linearChainCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveExactLinearChainLimit
        [.chainSetup, .besselAsymptotic, .chainCalculation] .chainLimit
          .exactLinearChainLimit (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .chainSetup .linearChainSetup (by simp) (by rfl)
      have selectedBessel := atomOfPremiseIn context premises
        .besselAsymptotic .besselAsymptotic (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .chainCalculation .linearChainCalculation (by simp) (by rfl)
      exact context.framework
        |>.exact_linear_chain_calculation_matches_spherical_limit
          selectedSetup selectedBessel selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds linearChainRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .exactLinearChainCheck linearChainRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem m_spherical_heuristic_route_is_semantically_realized
    (context : SemanticContext T)
    (theoremInput :
      context.framework.mSphericalThermodynamicEquivalenceTheoremApplies
        context.framework.selectedLattice)
    (inverseCalculation : context.framework.InverseSiteEnergyCalculation)
    (continuationAssessment :
      context.framework.MSphericalContinuationAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .mSphericalHeuristic := by
  have stepsSound :
      argument.StepsSound context.interpretAtom mSphericalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.importMSphericalTheorem, .supplyInverseSiteEnergyCalculation,
        .calculateInverseSiteEnergy, .supplyContinuationAssessment,
        .retainContinuationExpectation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .importMSphericalTheorem
        .mSphericalTheorem .mSphericalTheorem
          (by decide) (by rfl) theoremInput
    · exact certifyPremiseFreeAtomStep context
        .supplyInverseSiteEnergyCalculation .inverseSiteEnergyCalculation
          .inverseSiteEnergyCalculation
          (by decide) (by rfl) inverseCalculation
    · apply certifyPremiseAwareAtomStep context .calculateInverseSiteEnergy
        [.mSphericalTheorem, .inverseSiteEnergyCalculation]
          .inverseSiteEnergy .inverseSiteEnergyChange (by decide) (by rfl)
      intro premises
      have selectedTheorem := atomOfPremiseIn context premises
        .mSphericalTheorem .mSphericalTheorem (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .inverseSiteEnergyCalculation .inverseSiteEnergyCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.m_spherical_theorem_and_inverse_calculation_establish_energy_change
          selectedTheorem selectedCalculation
    · exact certifyPremiseFreeAtomStep context .supplyContinuationAssessment
        .continuationAssessment .continuationAssessment
          (by decide) (by rfl) continuationAssessment
    · apply certifyPremiseAwareAtomStep context
        .retainContinuationExpectation
        [.mSphericalTheorem, .inverseSiteEnergy, .continuationAssessment]
          .continuationExpectation .continuationExpectation
          (by decide) (by rfl)
      intro premises
      have selectedTheorem := atomOfPremiseIn context premises
        .mSphericalTheorem .mSphericalTheorem (by simp) (by rfl)
      have energy := atomOfPremiseIn context premises
        .inverseSiteEnergy .inverseSiteEnergyChange (by simp) (by rfl)
      have selectedAssessment := atomOfPremiseIn context premises
        .continuationAssessment .continuationAssessment
          (by simp) (by rfl)
      exact context.framework
        |>.selected_m_spherical_inputs_retain_heuristic_status
          selectedTheorem energy selectedAssessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds mSphericalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .mSphericalHeuristic mSphericalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem proposed_uses_route_is_semantically_realized
    (context : SemanticContext T)
    (assessment : context.framework.UtilityAssessment context.selectedMethod) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .proposedUses := by
  have stepsSound :
      argument.StepsSound context.interpretAtom utilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateUtilityAssessment, .stateUtilityAnchor, .stateApproximationTest,
        .retainHeisenbergExpectation, .retainFiniteControlScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateUtilityAssessment
        .utilityAssessment .utilityAssessment (by decide) (by rfl) assessment
    · apply certifyPremiseAwareAtomStep context .stateUtilityAnchor
        [.utilityAssessment] .utilityAnchor .utilityAnchor
          (by decide) (by rfl)
      intro premises
      have selectedAssessment := atomOfPremiseIn context premises
        .utilityAssessment .utilityAssessment (by simp) (by rfl)
      exact context.framework.utility_assessment_establishes_anchor
        context.selectedMethod selectedAssessment
    · apply certifyPremiseAwareAtomStep context .stateApproximationTest
        [.utilityAssessment] .approximationTest .approximationTest
          (by decide) (by rfl)
      intro premises
      have selectedAssessment := atomOfPremiseIn context premises
        .utilityAssessment .utilityAssessment (by simp) (by rfl)
      exact context.framework.utility_assessment_establishes_approximation_test
        context.selectedMethod selectedAssessment
    · apply certifyPremiseAwareAtomStep context .retainHeisenbergExpectation
        [.utilityAssessment] .heisenbergExpectation
          .heisenbergApproximationExpectation (by decide) (by rfl)
      intro premises
      have selectedAssessment := atomOfPremiseIn context premises
        .utilityAssessment .utilityAssessment (by simp) (by rfl)
      exact context.framework
        |>.utility_assessment_establishes_heisenberg_expectation
          context.selectedMethod selectedAssessment
    · apply certifyPremiseAwareAtomStep context .retainFiniteControlScope
        [.utilityAssessment] .finiteControlScope .finiteDimensionControlOpen
          (by decide) (by rfl)
      intro premises
      have selectedAssessment := atomOfPremiseIn context premises
        .utilityAssessment .utilityAssessment (by simp) (by rfl)
      exact context.framework.utility_assessment_establishes_finite_control_scope
        context.selectedMethod selectedAssessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds utilityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .proposedUses utilityRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem critical_index_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modelFamilySetup)
    (freeEnergyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .normalizedPartitionFreeEnergy)
    (scope : context.framework.CriticalIndexScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .criticalIndexScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom criticalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCriticalScopeAssessment, .retainCriticalOrderScope,
        .retainCriticalAgreementScope, .retainDiscontinuityScope,
        .deriveCriticalScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateCriticalScopeAssessment
        .criticalScopeAssessment .criticalScopeAssessment
          (by decide) (by rfl) scope
    · apply certifyPremiseAwareAtomStep context .retainCriticalOrderScope
        [.criticalScopeAssessment] .criticalOrderScope
          .criticalOrderCommutationOpen (by decide) (by rfl)
      intro premises
      have selectedScope := atomOfPremiseIn context premises
        .criticalScopeAssessment .criticalScopeAssessment (by simp) (by rfl)
      exact context.framework.critical_scope_assessment_retains_order_open
        selectedScope
    · apply certifyPremiseAwareAtomStep context .retainCriticalAgreementScope
        [.criticalScopeAssessment] .criticalAgreementScope
          .criticalIndexAgreementOpen (by decide) (by rfl)
      intro premises
      have selectedScope := atomOfPremiseIn context premises
        .criticalScopeAssessment .criticalScopeAssessment (by simp) (by rfl)
      exact context.framework
        |>.critical_scope_assessment_retains_index_agreement_open
          selectedScope
    · apply certifyPremiseAwareAtomStep context .retainDiscontinuityScope
        [.criticalScopeAssessment] .discontinuityScope
          .discontinuityNotRuledOut (by decide) (by rfl)
      intro premises
      have selectedScope := atomOfPremiseIn context premises
        .criticalScopeAssessment .criticalScopeAssessment (by simp) (by rfl)
      exact context.framework
        |>.critical_scope_assessment_retains_discontinuity_open
          selectedScope
    · apply certifyPremiseAwareAtomStep context .deriveCriticalScopeResult
        [.establishedLimit, .criticalScopeAssessment, .criticalOrderScope,
          .criticalAgreementScope, .discontinuityScope]
          .criticalResult .criticalScopeResult (by decide) (by rfl)
      intro premises
      have established := atomOfPremiseIn context premises
        .establishedLimit .establishedSphericalFreeEnergyLimit
          (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .criticalScopeAssessment .criticalScopeAssessment (by simp) (by rfl)
      have orderOpen := atomOfPremiseIn context premises
        .criticalOrderScope .criticalOrderCommutationOpen (by simp) (by rfl)
      have agreementOpen := atomOfPremiseIn context premises
        .criticalAgreementScope .criticalIndexAgreementOpen
          (by simp) (by rfl)
      have discontinuityOpen := atomOfPremiseIn context premises
        .discontinuityScope .discontinuityNotRuledOut (by simp) (by rfl)
      exact context.framework
        |>.selected_critical_outputs_establish_scope_result
          established selectedScope orderOpen agreementOpen
            discontinuityOpen
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds criticalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.normalizedPartitionFreeEnergy, .modelFamilySetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact freeEnergyCertificate
    · exact setupCertificate
  exact certifyRoute context .criticalIndexScope criticalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (definitions : context.framework.ModelDefinitions)
    (varies : context.framework.SpinDimensionFamilyVaries)
    (temperature : context.framework.SelectedNoncriticalTemperatureSetup)
    (partition : context.framework.NormalizedPartitionSetup)
    (constraintCalculation :
      context.framework.ConstraintIntegralCalculation)
    (stationaryCalculation : context.framework.StationaryPointCalculation)
    (normalizationCalculation :
      context.framework.FreeEnergyNormalizationCalculation)
    (remainderCalculation : context.framework.RemainderCalculation)
    (identification : context.framework.FreeEnergyLimitIdentification)
    (highTemperatureCalculation :
      context.framework.HighTemperatureSeriesCalculation)
    (chainSetup : context.framework.LinearChainSetup)
    (bessel :
      context.framework.besselAsymptoticCalculated
        context.framework.linearChainLattice)
    (chainCalculation : context.framework.LinearChainBesselCalculation)
    (mSphericalTheorem :
      context.framework.mSphericalThermodynamicEquivalenceTheoremApplies
        context.framework.selectedLattice)
    (inverseCalculation : context.framework.InverseSiteEnergyCalculation)
    (continuationAssessment :
      context.framework.MSphericalContinuationAssessment)
    (utilityAssessment :
      context.framework.UtilityAssessment context.selectedMethod)
    (criticalScope : context.framework.CriticalIndexScopeAssessment) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have setup :=
    model_family_setup_route_is_semantically_realized
      context definitions varies temperature
  have freeEnergy :=
    normalized_partition_free_energy_route_is_semantically_realized
      context setup partition constraintCalculation stationaryCalculation
        normalizationCalculation remainderCalculation identification
  have highTemperature :=
    high_temperature_support_route_is_semantically_realized
      context setup highTemperatureCalculation
  have linearChain :=
    exact_linear_chain_check_route_is_semantically_realized
      context chainSetup bessel chainCalculation
  have mSpherical :=
    m_spherical_heuristic_route_is_semantically_realized
      context mSphericalTheorem inverseCalculation continuationAssessment
  have utility :=
    proposed_uses_route_is_semantically_realized
      context utilityAssessment
  have critical :=
    critical_index_scope_route_is_semantically_realized
      context setup freeEnergy criticalScope
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.Stanley1968
