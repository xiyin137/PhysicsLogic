import PhysicsLogic.Papers.Young1979
import PhysicsLogic.Papers.Young1979.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Young 1979

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every declared route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Young1979

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : MeltingTypes) where
  framework : VectorCoulombGasFramework T

namespace SemanticContext

variable {T : MeltingTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .solidSetup =>
      context.framework.SolidSetup
  | .solidCalculation =>
      context.framework.SolidCalculation
  | .solidResult =>
      context.framework.boundPairsScreenAndRenormalizeCoupling
          context.framework.dislocation context.framework.renormalizedCoupling
          context.framework.lowTemperature /\
        context.framework.harmonicDescriptionExactAtLongDistanceWithRenormalizedConstants
          context.framework.triangularSolid
          context.framework.lowTemperature /\
        context.framework.powerLawDecay context.framework.positionalCorrelation
          context.framework.triangularSolid context.framework.lowTemperature
  | .recursionLocalSetup =>
      context.framework.RecursionLocalSetup
  | .recursionSetup =>
      context.framework.RecursionSetup
  | .recursionCalculation =>
      context.framework.RecursionCalculation
  | .recursionFormula =>
      context.framework.EquationsTwentyFiveRecursionFormulaAt
  | .recursionResult =>
      (context.framework.couplingEquationMadeSelfConsistent
          context.framework.renormalizedCoupling /\
        context.framework.fugacityEquationMadeSelfConsistent
          context.framework.dislocationFugacity /\
        context.framework.twoUnitBurgersVectorsFormThirdUnitVector
          context.framework.dislocation /\
        context.framework.physicalTriangularRecursionRelationsDerived
          context.framework.renormalizedCoupling
          context.framework.dislocationFugacity /\
        context.framework.generalVectorGasRecursionRelationsDerived
          context.framework.radialInteraction context.framework.angularInteraction
          context.framework.renormalizedCoupling
          context.framework.dislocationFugacity /\
        context.framework.physicalRecursionRecoveredFromGeneralCase
          context.framework.radialInteraction context.framework.angularInteraction) /\
        context.framework.OriginalTriangularRecursionValuesAt
  | .periodicSubstrateSetup =>
      context.framework.PeriodicSubstrateSetup
  | .periodicSubstrateCalculation =>
      context.framework.PeriodicSubstrateCalculation
  | .periodicSubstrateResult =>
      context.framework.periodicSubstrateRecursionRelationsDerived
        context.framework.periodicSubstrateDescription
        context.framework.radialInteraction context.framework.angularInteraction
        context.framework.renormalizedCoupling
        context.framework.dislocationFugacity
  | .periodicSubstrateConsistencyBridge =>
      context.framework.PeriodicSubstrateConsistencyBridge
  | .periodicSubstrateConsistencyResult =>
      context.framework.periodicSubstrateDerivationGivesSameRecursions
        context.framework.periodicSubstrateDescription
        context.framework.radialInteraction context.framework.angularInteraction
        context.framework.renormalizedCoupling
        context.framework.dislocationFugacity
  | .flowCalculation =>
      context.framework.FlowCalculation
  | .unbindingBridge =>
      context.framework.UnbindingBridge
  | .transitionResult =>
      context.framework.defectPairsUnbind context.framework.dislocation
          context.framework.aboveTransition /\
        context.framework.freeDefectsPermitShearRelaxation
          context.framework.dislocation context.framework.aboveTransition /\
        context.framework.elasticModulusZero context.framework.shearModulus
          context.framework.orientationalLiquidCrystal
          context.framework.aboveTransition /\
        context.framework.exponentialDecay
          context.framework.positionalCorrelation
          context.framework.orientationalLiquidCrystal
          context.framework.aboveTransition /\
        context.framework.powerLawDecay context.framework.angularCorrelation
          context.framework.orientationalLiquidCrystal
          context.framework.aboveTransition /\
        context.framework.phaseOccursIn
          context.framework.orientationalLiquidCrystal
          context.framework.aboveTransition
  | .criticalCalculation =>
      context.framework.CriticalBehaviorCalculation
  | .criticalFormula =>
      context.framework.EquationsTwentySixThroughTwentyNineCriticalFormulaAt
  | .criticalResult =>
      (context.framework.criticalCouplingHasFiniteUniversalValue
          context.framework.renormalizedCoupling context.framework.twoOverPi /\
        context.framework.criticalApproachHasExponent
          context.framework.renormalizedCoupling
          context.framework.physicalExponent /\
        context.framework.exponentVariesWithInteractionRatio
          context.framework.radialInteraction context.framework.angularInteraction /\
        context.framework.shearAndBulkApproachWithSameExponent
          context.framework.shearModulus context.framework.bulkModulus
          context.framework.physicalExponent /\
        context.framework.criticalElasticModuliFiniteAndNonuniversal
          context.framework.shearModulus context.framework.bulkModulus /\
        context.framework.universalInverseElasticRelationAtTransition
          context.framework.shearModulus context.framework.bulkModulus /\
        context.framework.correlationLengthHasEssentialSingularity
          context.framework.criticalRegion /\
        context.framework.freeEnergyHasOnlyEssentialSingularity
          context.framework.criticalRegion) /\
        context.framework.originalMeltingCriticalScopeReadout.HasPrintedEqualForceCriticalExponent /\
          context.framework.originalMeltingCriticalScopeReadout.HasDislocationDrivenShearLoss /\
            context.framework.originalMeltingCriticalScopeReadout.HasVacancyCorrectedTrueBulkModulus
  | .scopeSetup =>
      context.framework.ScopeSetup
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .scopeResult =>
      context.framework.toValidityContext.validAt
          context.framework.perturbativeDescription
          context.framework.diluteDislocationRegime /\
        context.framework.lowVectorChargeDensityAssumed
          context.framework.perturbativeDescription
          context.framework.diluteDislocationRegime /\
        context.framework.continuumApproximationAtLargeDistance
          context.framework.perturbativeDescription
          context.framework.diluteDislocationRegime /\
        Not (context.framework.squareLatticeCalculationComplete
          context.framework.squareLattice) /\
        Not (context.framework.largerBurgersVectorsAffectCriticalResults
          context.framework.dislocation) /\
        Not (context.framework.diluteInitialDensityGuaranteedForRealSolid
          context.framework.dislocation) /\
        Not (context.framework.alternateHighDensityFlowExcluded
          context.framework.perturbativeDescription) /\
        context.framework.discussionRestrictedToSolidSideThroughTransition
          context.framework.longDistanceDescription /\
        Not (context.framework.higherDisclinationTransitionAnalyzed
          context.framework.disclination) /\
        context.framework.originalMeltingCriticalScopeReadout.HasRestrictedSolidSideScope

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
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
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
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds ->
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyIndependentRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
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
    routedArgument.RouteSemanticallyCertified context.interpretAtom id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom id route lookup
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputs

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

theorem solid_setup_atom_retains_shared_neutral_dislocation_configuration
    (context : SemanticContext T)
    (setup : context.framework.SolidSetup) :
    context.framework.toNeutralDefectConfigurationContext
      |>.ScopedNeutralDefectConfigurationAt :=
  context.framework
    |>.solid_setup_realizes_shared_neutral_dislocation_configuration setup

theorem solid_setup_atom_retains_shared_logarithmic_defect_thermodynamics
    (context : SemanticContext T)
    (setup : context.framework.SolidSetup) :
    context.framework.toLogarithmicDefectThermodynamicsContext
      |>.ScopedLogarithmicDefectThermodynamicsAt :=
  context.framework
    |>.solid_setup_realizes_shared_logarithmic_defect_thermodynamics setup

theorem solid_setup_atom_retains_shared_dipole_screening_response
    (context : SemanticContext T)
    (setup : context.framework.SolidSetup) :
    context.framework.toDipoleScreeningResponseContext
      |>.ScopedDipoleScreeningResponseAt :=
  context.framework
    |>.solid_setup_realizes_shared_dipole_screening_response setup

theorem renormalized_solid_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SolidSetup)
    (calculation : context.framework.SolidCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .renormalizedSolid := by
  apply certifyIndependentRoute context .renormalizedSolid solidRoute
    (by rfl) (by rfl)
  ·
    change argument.StepsSound context.interpretAtom
      [.stateSolidSetup, .supplySolidCalculation, .deriveSolidResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateSolidSetup
        .solidSetup .solidSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplySolidCalculation
        .solidCalculation .solidCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveSolidResult
        [.solidSetup, .solidCalculation] .solidResult .solidResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.bound_dislocation_pairs_yield_the_renormalized_solid
                (atomOfPremise context premises .solidSetup
                  .solidSetup (by simp) (by rfl))
                (atomOfPremise context premises .solidCalculation
                  .solidCalculation (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem self_consistent_recursions_route_is_semantically_realized
    (context : SemanticContext T)
    (solidCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .renormalizedSolid)
    (localSetup : context.framework.RecursionLocalSetup)
    (calculation : context.framework.RecursionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .selfConsistentRecursions := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds recursionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.renormalizedSolid]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact solidCertificate
  apply certifyRoute context .selfConsistentRecursions recursionRoute
    (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateRecursionLocalSetup, .deriveRecursionSetup,
        .supplyRecursionCalculation, .retainRecursionFormula,
        .deriveRecursionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateRecursionLocalSetup .recursionLocalSetup
          .recursionLocalSetup (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveRecursionSetup
        [.solidSetup, .recursionLocalSetup]
          .recursionSetup .recursionSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.solid_setup_and_recursion_local_setup_yield_recursion_setup
                  (atomOfPremise context premises .solidSetup
                    .solidSetup (by simp) (by rfl))
                  (atomOfPremise context premises .recursionLocalSetup
                    .recursionLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .supplyRecursionCalculation .recursionCalculation
          .recursionCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .retainRecursionFormula
        [.recursionSetup, .recursionCalculation]
          .recursionFormula .recursionFormula
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.recursion_calculation_retains_equations_twenty_five_a_and_b
                  (atomOfPremise context premises .recursionSetup
                    .recursionSetup (by simp) (by rfl))
                  (atomOfPremise context premises .recursionCalculation
                    .recursionCalculation (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .deriveRecursionResult
        [.recursionSetup, .recursionCalculation]
          .recursionResult .recursionResult
            (by decide) (by rfl) fun premises =>
              ⟨context.framework
                  |>.self_consistent_screening_yields_physical_and_general_recursions
                    (atomOfPremise context premises .recursionSetup
                      .recursionSetup (by simp) (by rfl))
                    (atomOfPremise context premises .recursionCalculation
                      .recursionCalculation (by simp) (by rfl)),
                context.framework
                  |>.recursion_route_retains_triangular_burgers_fusion_and_genuine_quadratic_channel
                    (atomOfPremise context premises .recursionSetup
                      .recursionSetup (by simp) (by rfl))
                    (atomOfPremise context premises .recursionCalculation
                      .recursionCalculation (by simp) (by rfl))⟩
  · rfl
  · rfl
  · rfl

theorem periodic_substrate_derivation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.PeriodicSubstrateSetup)
    (calculation : context.framework.PeriodicSubstrateCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .periodicSubstrateDerivation := by
  apply certifyIndependentRoute context .periodicSubstrateDerivation
    periodicSubstrateDerivationRoute (by rfl) (by rfl)
  ·
    change argument.StepsSound context.interpretAtom
      [.statePeriodicSubstrateSetup,
        .supplyPeriodicSubstrateCalculation,
        .derivePeriodicSubstrateResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .statePeriodicSubstrateSetup .periodicSubstrateSetup
          .periodicSubstrateSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyPeriodicSubstrateCalculation .periodicSubstrateCalculation
          .periodicSubstrateCalculation
            (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .derivePeriodicSubstrateResult
        [.periodicSubstrateSetup, .periodicSubstrateCalculation]
          .periodicSubstrateResult .periodicSubstrateResult
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.periodic_substrate_elasticity_independently_yields_recursions
                  (atomOfPremise context premises .periodicSubstrateSetup
                    .periodicSubstrateSetup (by simp) (by rfl))
                  (atomOfPremise context premises
                    .periodicSubstrateCalculation
                      .periodicSubstrateCalculation (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem periodic_substrate_consistency_check_route_is_semantically_realized
    (context : SemanticContext T)
    (solidCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .renormalizedSolid)
    (recursionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .selfConsistentRecursions)
    (substrateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicSubstrateDerivation)
    (bridge : context.framework.PeriodicSubstrateConsistencyBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .periodicSubstrateConsistencyCheck := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          periodicSubstrateConsistencyRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.selfConsistentRecursions, .periodicSubstrateDerivation,
          .renormalizedSolid]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact recursionCertificate
    · exact substrateCertificate
    · exact solidCertificate
  apply certifyRoute context .periodicSubstrateConsistencyCheck
    periodicSubstrateConsistencyRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.statePeriodicSubstrateConsistencyBridge,
        .derivePeriodicSubstrateConsistencyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .statePeriodicSubstrateConsistencyBridge
          .periodicSubstrateConsistencyBridge
            .periodicSubstrateConsistencyBridge
              (by decide) (by rfl) bridge
    · exact certifyPremiseAwareStep context
        .derivePeriodicSubstrateConsistencyResult
          [.recursionResult, .periodicSubstrateResult,
            .periodicSubstrateConsistencyBridge]
            .periodicSubstrateConsistencyResult
              .periodicSubstrateConsistencyResult
                (by decide) (by rfl) fun premises =>
                  context.framework
                    |>.periodic_substrate_derivation_checks_general_vector_gas_recursions
                      (atomOfPremise context premises .recursionResult
                        .recursionResult (by simp) (by rfl)).1.2.2.2.2.1
                      (atomOfPremise context premises
                        .periodicSubstrateResult .periodicSubstrateResult
                          (by simp) (by rfl))
                      (atomOfPremise context premises
                        .periodicSubstrateConsistencyBridge
                          .periodicSubstrateConsistencyBridge
                            (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem dislocation_transition_route_is_semantically_realized
    (context : SemanticContext T)
    (solidCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .renormalizedSolid)
    (recursionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .selfConsistentRecursions)
    (flowCalculation : context.framework.FlowCalculation)
    (bridge : context.framework.UnbindingBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dislocationTransition := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds transitionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.selfConsistentRecursions, .renormalizedSolid]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact recursionCertificate
    · exact solidCertificate
  apply certifyRoute context .dislocationTransition transitionRoute
    (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.supplyFlowCalculation, .stateUnbindingBridge,
        .deriveTransitionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyFlowCalculation
        .flowCalculation .flowCalculation
          (by decide) (by rfl) flowCalculation
    · exact certifyPremiseFreeAtomStep context .stateUnbindingBridge
        .unbindingBridge .unbindingBridge (by decide) (by rfl) bridge
    · exact certifyPremiseAwareStep context .deriveTransitionResult
        [.recursionResult, .flowCalculation, .unbindingBridge]
          .transitionResult .transitionResult
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.recursion_result_flow_and_unbinding_bridge_yield_the_nonrigid_orientational_phase
                  (atomOfPremise context premises .recursionResult
                    .recursionResult (by simp) (by rfl)).1
                  (atomOfPremise context premises .flowCalculation
                    .flowCalculation (by simp) (by rfl))
                  (atomOfPremise context premises .unbindingBridge
                    .unbindingBridge (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem critical_behavior_route_is_semantically_realized
    (context : SemanticContext T)
    (solidCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .renormalizedSolid)
    (recursionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .selfConsistentRecursions)
    (calculation : context.framework.CriticalBehaviorCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .criticalBehavior := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds criticalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.selfConsistentRecursions, .renormalizedSolid]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact recursionCertificate
    · exact solidCertificate
  apply certifyRoute context .criticalBehavior criticalRoute
    (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.supplyCriticalCalculation, .retainCriticalFormula,
        .deriveCriticalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .supplyCriticalCalculation .criticalCalculation
          .criticalCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .retainCriticalFormula
        [.recursionResult, .criticalCalculation]
          .criticalFormula .criticalFormula
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.critical_calculation_retains_equations_twenty_six_through_twenty_nine
                  (atomOfPremise context premises .recursionResult
                    .recursionResult (by simp) (by rfl)).1
                  (atomOfPremise context premises .criticalCalculation
                    .criticalCalculation (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .deriveCriticalResult
        [.recursionResult, .criticalCalculation]
          .criticalResult .criticalResult
            (by decide) (by rfl) fun premises =>
              ⟨context.framework
                  |>.recursion_result_and_critical_calculation_yield_critical_behavior
                    (atomOfPremise context premises .recursionResult
                      .recursionResult (by simp) (by rfl)).1
                    (atomOfPremise context premises .criticalCalculation
                      .criticalCalculation (by simp) (by rfl)),
                context.framework
                  |>.critical_route_retains_original_exponent_shear_loss_and_true_bulk_correction
                    (atomOfPremise context premises .recursionResult
                      .recursionResult (by simp) (by rfl)).1
                    (atomOfPremise context premises .criticalCalculation
                      .criticalCalculation (by simp) (by rfl))⟩
  · rfl
  · rfl
  · rfl

theorem scope_and_caveats_route_is_semantically_realized
    (context : SemanticContext T)
    (solidCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .renormalizedSolid)
    (recursionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .selfConsistentRecursions)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAndCaveats := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.selfConsistentRecursions, .renormalizedSolid]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact recursionCertificate
    · exact solidCertificate
  apply certifyRoute context .scopeAndCaveats scopeRoute
    (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.retainScopeSetup, .stateScopeAssessment, .deriveScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseAwareStep context .retainScopeSetup
        [.recursionSetup] .scopeSetup .scopeSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.recursion_setup_yields_scope_setup
                (atomOfPremise context premises .recursionSetup
                  .recursionSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .stateScopeAssessment
        .scopeAssessment .scopeAssessment
          (by decide) (by rfl) assessment
    · exact certifyPremiseAwareStep context .deriveScopeResult
        [.scopeSetup, .scopeAssessment] .scopeResult .scopeResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.paper_scope_retains_caveats_and_the_unanalyzed_second_transition
                (atomOfPremise context premises .scopeSetup
                  .scopeSetup (by simp) (by rfl))
                (atomOfPremise context premises .scopeAssessment
                  .scopeAssessment (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (solidCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .renormalizedSolid)
    (recursionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .selfConsistentRecursions)
    (substrateDerivationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicSubstrateDerivation)
    (substrateConsistencyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicSubstrateConsistencyCheck)
    (transitionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dislocationTransition)
    (criticalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .criticalBehavior)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scopeAndCaveats) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | renormalizedSolid => exact solidCertificate
  | selfConsistentRecursions => exact recursionCertificate
  | periodicSubstrateDerivation => exact substrateDerivationCertificate
  | periodicSubstrateConsistencyCheck => exact substrateConsistencyCertificate
  | dislocationTransition => exact transitionCertificate
  | criticalBehavior => exact criticalCertificate
  | scopeAndCaveats => exact scopeCertificate

end SemanticContext

end PhysicsLogic.Papers.Young1979
