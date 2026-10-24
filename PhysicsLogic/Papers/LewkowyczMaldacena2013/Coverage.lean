import PhysicsLogic.Papers.LewkowyczMaldacena2013
import PhysicsLogic.Papers.LewkowyczMaldacena2013.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Lewkowycz-Maldacena 2013

Every source-map atom is interpreted by paper-local replica-gravity
semantics. Every route has a checked realization with replica symmetry,
analytic continuation, Einstein equations, cone localization, and AdS/CFT
translation kept as visible premises.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LewkowyczMaldacena2013

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : LMTypes) where
  framework : ReplicaGravityFramework T

namespace SemanticContext

variable {T : LMTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .euclideanDensityMatrixSetup =>
      context.framework.EuclideanDensityMatrixSetup
  | .integerReplicaConstruction =>
      context.framework.IntegerReplicaConstruction
  | .replicaEntropyContinuation =>
      context.framework.ReplicaEntropyContinuationAssumption
  | .replicaEntropyCalculation =>
      context.framework.ReplicaEntropyCalculation
  | .densityMatrixEntropyResult =>
      context.framework.DensityMatrixEntropyResult
  | .scalarExampleLocalSetup =>
      context.framework.ScalarExampleLocalSetup
  | .scalarExampleSetup =>
      context.framework.ScalarExampleSetup
  | .scalarExampleCalculation =>
      context.framework.ScalarExampleCalculation
  | .scalarEntropyAreaAgreement =>
      context.framework.ScalarEntropyAreaAgreement
  | .replicaSymmetricFixedSurfaceLocalSetup =>
      context.framework.ReplicaSymmetricFixedSurfaceSetup
  | .replicaSymmetricFixedSurfaceSetup =>
      context.framework.IntegerReplicaGeometrySetup
  | .analyticContinuationAssumptions =>
      context.framework.AnalyticContinuationAssumptions
  | .nearDefectEinsteinEquations =>
      context.framework.NearDefectEinsteinEquationAssumption
  | .nearDefectEinsteinCalculation =>
      context.framework.NearDefectEinsteinCalculation
  | .minimalSurfaceCondition =>
      context.framework.MinimalSurfaceCondition
  | .coneAreaCalculation =>
      context.framework.ConeAreaCalculation
  | .generalizedGravityAreaEntropy =>
      context.framework.GeneralizedGravityAreaEntropy
  | .adsCftSubregionSetup =>
      context.framework.AdSCFTSubregionSetup
  | .adsCftEntropyBridge =>
      context.framework.AdSCFTEntropyInterpretationBridge
  | .adsCftOutputLocalData =>
      context.framework.AdSCFTOutputLocalData
  | .sharedHolographicRegionEntropy =>
      context.framework.toHolographicRegionEntropyContext
        |>.TheoryModelGroundedHolographicRegionEntropyAt
          context.framework.toHolographicRegionEntropyInterpretation
          context.framework context.framework.selectedRegion
          context.framework.holographicEntropyModel
  | .reflectionEntanglementSetup =>
      context.framework.ReflectionEntanglementSetup
  | .reflectionEntanglementBridge =>
      context.framework.ReflectionEntanglementBridge
  | .reflectionEntanglementInterpretation =>
      context.framework.entanglementInterpretation
        context.framework.generalizedGravitationalEntropy
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .qualifiedDerivationScope =>
      context.framework.QualifiedDerivationScope

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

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
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom id := by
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

theorem euclidean_density_matrix_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.EuclideanDensityMatrixSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .euclideanDensityMatrix := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        euclideanDensityMatrixRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.prepareEuclideanDensityMatrix]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeAtomStep context .prepareEuclideanDensityMatrix
      .densitySetup .euclideanDensityMatrixSetup
        (by decide) (by rfl) setup
  exact
    certifyIndependentRoute context .euclideanDensityMatrix
      euclideanDensityMatrixRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem replica_construction_route_is_semantically_realized
    (context : SemanticContext T)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .euclideanDensityMatrix)
    (replicas : context.framework.IntegerReplicaConstruction)
    (continuation : context.framework.ReplicaEntropyContinuationAssumption)
    (calculation : context.framework.ReplicaEntropyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .replicaConstruction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        replicaConstructionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.constructIntegerReplicas, .stateReplicaEntropyContinuation,
        .supplyReplicaEntropyCalculation, .deriveDensityMatrixEntropy]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .constructIntegerReplicas
        .integerReplicas .integerReplicaConstruction
          (by decide) (by rfl) replicas
    · exact certifyPremiseFreeAtomStep context
        .stateReplicaEntropyContinuation .replicaContinuation
          .replicaEntropyContinuation
            (by decide) (by rfl) continuation
    · exact certifyPremiseFreeAtomStep context
        .supplyReplicaEntropyCalculation .replicaEntropyCalculation
          .replicaEntropyCalculation
            (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveDensityMatrixEntropy
        [.densitySetup, .integerReplicas, .replicaContinuation,
          .replicaEntropyCalculation]
          .densityEntropy .densityMatrixEntropyResult
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.integer_replicas_and_continuation_compute_density_matrix_entropy
                  (atomOfPremise context premises .densitySetup
                    .euclideanDensityMatrixSetup (by simp) (by rfl))
                  (atomOfPremise context premises .integerReplicas
                    .integerReplicaConstruction (by simp) (by rfl))
                  (atomOfPremise context premises .replicaContinuation
                    .replicaEntropyContinuation (by simp) (by rfl))
                  (atomOfPremise context premises .replicaEntropyCalculation
                    .replicaEntropyCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds replicaConstructionRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.euclideanDensityMatrix]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact densityCertificate
  exact
    certifyRoute context .replicaConstruction
      replicaConstructionRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem scalar_example_route_is_semantically_realized
    (context : SemanticContext T)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .euclideanDensityMatrix)
    (replicaCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .replicaConstruction)
    (localSetup : context.framework.ScalarExampleLocalSetup)
    (calculation : context.framework.ScalarExampleCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scalarExample := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scalarExampleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScalarLocalSetup, .deriveScalarSetup,
        .supplyScalarCalculation, .deriveScalarAgreement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateScalarLocalSetup
        .scalarLocalSetup .scalarExampleLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveScalarSetup
        [.densityEntropy, .scalarLocalSetup]
          .scalarSetup .scalarExampleSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.density_entropy_and_scalar_local_setup_yield_scalar_example_setup
                  (atomOfPremise context premises .densityEntropy
                    .densityMatrixEntropyResult (by simp) (by rfl))
                  (atomOfPremise context premises .scalarLocalSetup
                    .scalarExampleLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyScalarCalculation
        .scalarCalculation .scalarExampleCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveScalarAgreement
        [.scalarSetup, .scalarCalculation] .scalarAgreement
          .scalarEntropyAreaAgreement
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.scalar_example_matches_replica_entropy_change_to_area_change
                  (atomOfPremise context premises .scalarSetup
                    .scalarExampleSetup (by simp) (by rfl))
                  (atomOfPremise context premises .scalarCalculation
                    .scalarExampleCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds scalarExampleRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.replicaConstruction, .euclideanDensityMatrix]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact replicaCertificate
    · exact densityCertificate
  exact
    certifyRoute context .scalarExample scalarExampleRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem integer_replica_geometry_route_is_semantically_realized
    (context : SemanticContext T)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .euclideanDensityMatrix)
    (replicaCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .replicaConstruction)
    (localSetup :
      context.framework.ReplicaSymmetricFixedSurfaceSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .integerReplicaGeometry := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        integerReplicaGeometryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateReplicaFixedSurfaceLocalSetup, .deriveReplicaFixedSurface]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateReplicaFixedSurfaceLocalSetup .fixedSurfaceLocalSetup
          .replicaSymmetricFixedSurfaceLocalSetup
            (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveReplicaFixedSurface
        [.integerReplicas, .fixedSurfaceLocalSetup]
          .fixedSurface .replicaSymmetricFixedSurfaceSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.integer_replicas_and_fixed_surface_local_setup_yield_geometry_setup
                  (atomOfPremise context premises .integerReplicas
                    .integerReplicaConstruction (by simp) (by rfl))
                  (atomOfPremise context premises .fixedSurfaceLocalSetup
                    .replicaSymmetricFixedSurfaceLocalSetup
                      (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds integerReplicaGeometryRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.replicaConstruction, .euclideanDensityMatrix]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact replicaCertificate
    · exact densityCertificate
  exact
    certifyRoute context .integerReplicaGeometry
      integerReplicaGeometryRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem minimal_surface_condition_route_is_semantically_realized
    (context : SemanticContext T)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .euclideanDensityMatrix)
    (replicaCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .replicaConstruction)
    (geometryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .integerReplicaGeometry)
    (continuation : context.framework.AnalyticContinuationAssumptions)
    (einstein : context.framework.NearDefectEinsteinEquationAssumption)
    (calculation : context.framework.NearDefectEinsteinCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .minimalSurfaceCondition := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        minimalSurfaceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateContinuationAssumptions, .stateNearDefectEinsteinEquations,
        .supplyEinsteinCalculation, .deriveMinimalSurface]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateContinuationAssumptions .continuationAssumptions
          .analyticContinuationAssumptions
            (by decide) (by rfl) continuation
    · exact certifyPremiseFreeAtomStep context
        .stateNearDefectEinsteinEquations .einsteinEquations
          .nearDefectEinsteinEquations
            (by decide) (by rfl) einstein
    · exact certifyPremiseFreeAtomStep context .supplyEinsteinCalculation
        .einsteinCalculation .nearDefectEinsteinCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveMinimalSurface
        [.fixedSurface, .continuationAssumptions,
          .einsteinEquations, .einsteinCalculation]
          .minimalSurface .minimalSurfaceCondition
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.integer_replica_geometry_continuation_einstein_and_calculation_select_minimal_surface
                  (atomOfPremise context premises .fixedSurface
                    .replicaSymmetricFixedSurfaceSetup (by simp) (by rfl))
                  (atomOfPremise context premises .continuationAssumptions
                    .analyticContinuationAssumptions (by simp) (by rfl))
                  (atomOfPremise context premises .einsteinEquations
                    .nearDefectEinsteinEquations (by simp) (by rfl))
                  (atomOfPremise context premises .einsteinCalculation
                    .nearDefectEinsteinCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds minimalSurfaceRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.integerReplicaGeometry, .replicaConstruction,
          .euclideanDensityMatrix]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact geometryCertificate
    · exact replicaCertificate
    · exact densityCertificate
  exact
    certifyRoute context .minimalSurfaceCondition
      minimalSurfaceRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem cone_area_entropy_route_is_semantically_realized
    (context : SemanticContext T)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .euclideanDensityMatrix)
    (replicaCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .replicaConstruction)
    (geometryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .integerReplicaGeometry)
    (minimalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .minimalSurfaceCondition)
    (calculation : context.framework.ConeAreaCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coneAreaEntropy := by
  have stepsSound :
      argument.StepsSound context.interpretAtom coneAreaRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyConeCalculation, .deriveGravityAreaEntropy]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyConeCalculation
        .coneCalculation .coneAreaCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveGravityAreaEntropy
        [.continuationAssumptions, .minimalSurface,
          .coneCalculation] .gravityAreaEntropy
          .generalizedGravityAreaEntropy
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.cone_method_computes_generalized_gravitational_entropy
                  (atomOfPremise context premises .continuationAssumptions
                    .analyticContinuationAssumptions (by simp) (by rfl))
                  (atomOfPremise context premises .minimalSurface
                    .minimalSurfaceCondition (by simp) (by rfl)).2.2
                  (atomOfPremise context premises .coneCalculation
                    .coneAreaCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds coneAreaRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.minimalSurfaceCondition, .integerReplicaGeometry,
          .replicaConstruction, .euclideanDensityMatrix]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact minimalCertificate
    · exact geometryCertificate
    · exact replicaCertificate
    · exact densityCertificate
  exact
    certifyRoute context .coneAreaEntropy coneAreaRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem ads_cft_entanglement_route_is_semantically_realized
    (context : SemanticContext T)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .euclideanDensityMatrix)
    (replicaCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .replicaConstruction)
    (geometryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .integerReplicaGeometry)
    (minimalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .minimalSurfaceCondition)
    (coneCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .coneAreaEntropy)
    (subregion : context.framework.AdSCFTSubregionSetup)
    (adsCft : context.framework.AdSCFTEntropyInterpretationBridge)
    (outputData : context.framework.AdSCFTOutputLocalData) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .adsCftEntanglement := by
  have stepsSound :
      argument.StepsSound context.interpretAtom adsCftRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.translateBoundarySubregion, .stateAdsCftEntropyBridge,
        .stateAdsCftOutputLocalData, .deriveHolographicEntropy]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .translateBoundarySubregion
        .adsCftSetup .adsCftSubregionSetup
          (by decide) (by rfl) subregion
    · exact certifyPremiseFreeAtomStep context .stateAdsCftEntropyBridge
        .adsCftBridge .adsCftEntropyBridge
          (by decide) (by rfl) adsCft
    · exact certifyPremiseFreeAtomStep context .stateAdsCftOutputLocalData
        .adsCftOutputLocalData .adsCftOutputLocalData
          (by decide) (by rfl) outputData
    · exact certifyPremiseAwareStep context .deriveHolographicEntropy
        [.minimalSurface, .gravityAreaEntropy,
          .adsCftSetup, .adsCftBridge, .adsCftOutputLocalData]
          .holographicEntropy .sharedHolographicRegionEntropy
            (by decide) (by rfl) fun premises =>
              let data :=
                atomOfPremise context premises .adsCftOutputLocalData
                  .adsCftOutputLocalData (by simp) (by rfl)
              context.framework
                |>.replica_route_establishes_theory_model_grounded_holographic_entropy
                  (atomOfPremise context premises .adsCftSetup
                    .adsCftSubregionSetup (by simp) (by rfl))
                  (atomOfPremise context premises .minimalSurface
                    .minimalSurfaceCondition (by simp) (by rfl))
                  (atomOfPremise context premises .gravityAreaEntropy
                    .generalizedGravityAreaEntropy (by simp) (by rfl))
                  (atomOfPremise context premises .adsCftBridge
                    .adsCftEntropyBridge (by simp) (by rfl))
                  data.1 data.2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds adsCftRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.coneAreaEntropy, .minimalSurfaceCondition,
          .integerReplicaGeometry, .replicaConstruction,
          .euclideanDensityMatrix]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact coneCertificate
    · exact minimalCertificate
    · exact geometryCertificate
    · exact replicaCertificate
    · exact densityCertificate
  exact
    certifyRoute context .adsCftEntanglement adsCftRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem reflection_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ReflectionEntanglementSetup)
    (bridge : context.framework.ReflectionEntanglementBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reflectionInterpretation := by
  have stepsSound :
      argument.StepsSound context.interpretAtom reflectionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateReflectionSetup, .stateReflectionBridge,
        .deriveReflectionInterpretation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateReflectionSetup
        .reflectionSetup .reflectionEntanglementSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .stateReflectionBridge
        .reflectionBridge .reflectionEntanglementBridge
          (by decide) (by rfl) bridge
    · exact certifyPremiseAwareStep context .deriveReflectionInterpretation
        [.reflectionSetup, .reflectionBridge]
          .reflectionInterpretation .reflectionEntanglementInterpretation
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.reflection_symmetric_euclidean_preparation_has_entanglement_interpretation
                  (atomOfPremise context premises .reflectionSetup
                    .reflectionEntanglementSetup (by simp) (by rfl))
                  (atomOfPremise context premises .reflectionBridge
                    .reflectionEntanglementBridge (by simp) (by rfl))
  exact
    certifyIndependentRoute context .reflectionInterpretation
      reflectionRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .euclideanDensityMatrix)
    (replicaCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .replicaConstruction)
    (geometryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .integerReplicaGeometry)
    (minimalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .minimalSurfaceCondition)
    (coneCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .coneAreaEntropy)
    (adsCftCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adsCftEntanglement)
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .retainQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateScopeAssessment
        .scopeAssessment .scopeAssessment
          (by decide) (by rfl) scope
    · exact certifyPremiseAwareStep context .retainQualifiedScope
        [.minimalSurface, .holographicEntropy,
          .scopeAssessment] .scopeConclusion .qualifiedDerivationScope
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.paper_scope_retains_continuation_and_extension_obligations
                  (atomOfPremise context premises .minimalSurface
                    .minimalSurfaceCondition (by simp) (by rfl))
                  (atomOfPremise context premises .holographicEntropy
                    .sharedHolographicRegionEntropy (by simp) (by rfl)).1
                  (atomOfPremise context premises .scopeAssessment
                    .scopeAssessment (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds scopeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.adsCftEntanglement, .coneAreaEntropy,
          .minimalSurfaceCondition, .integerReplicaGeometry,
          .replicaConstruction, .euclideanDensityMatrix]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact adsCftCertificate
    · exact coneCertificate
    · exact minimalCertificate
    · exact geometryCertificate
    · exact replicaCertificate
    · exact densityCertificate
  exact
    certifyRoute context .scope scopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (density :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .euclideanDensityMatrix)
    (replica :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .replicaConstruction)
    (scalar :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scalarExample)
    (geometry :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .integerReplicaGeometry)
    (minimal :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .minimalSurfaceCondition)
    (cone :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .coneAreaEntropy)
    (adsCft :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adsCftEntanglement)
    (reflection :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .reflectionInterpretation)
    (scope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scope) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.LewkowyczMaldacena2013
