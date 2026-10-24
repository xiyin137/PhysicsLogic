import PhysicsLogic.Papers.NachtergaeleSims2006
import PhysicsLogic.Papers.NachtergaeleSims2006.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Nachtergaele-Sims 2006

Every source-map atom is interpreted through the paper-local metric quantum
system, commutator-cone, spectral-gap, thermodynamic-limit, and fermionic
semantics. Every named route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.NachtergaeleSims2006

open PhysicsLogic.Logic

structure SemanticContext where
  framework : PaperFramework

namespace SemanticContext

def interpretAtom (context : SemanticContext) : Atom → Prop
  | .dynamicsSetup =>
      context.framework.InteractionAndDynamicsSetup
  | .dynamicsConstruction =>
      context.framework.DynamicsConstruction
  | .dynamicsResult =>
      context.framework.EstablishedDynamics
  | .localCommutatorSetup =>
      context.framework.LocalCommutatorSetup
  | .commutatorIdentity =>
      context.framework.CommutatorIdentityCalculation
  | .matrixUnitCalculation =>
      context.framework.MatrixUnitCalculation
  | .integralInequality =>
      context.framework.IntegralInequalityCalculation
  | .positiveIteration =>
      context.framework.PositiveIterationCalculation
  | .explicitConeCalculation =>
      context.framework.ExplicitConeCalculation
  | .coneInterpretation =>
      context.framework.ConePhysicalInterpretation
  | .coneScope =>
      context.framework.ConeScopeAssessment
  | .finiteVelocityCone =>
      context.framework.EstablishedFiniteVelocityCone
  | .complexTimeSetup =>
      context.framework.ComplexTimeSetup
  | .complexTimeSubstitution =>
      context.framework.ComplexTimeSubstitutionCalculation
  | .complexTimeOpenBound =>
      context.framework.ComplexTimeScopeAssessment
  | .complexTimeAssessment =>
      context.framework.EstablishedComplexTimeAssessment
  | .gappedRepresentationSetup =>
      context.framework.GappedRepresentationSetup
  | .analyticApproximation =>
      context.framework.AnalyticApproximationCalculation
  | .cauchyContour =>
      context.framework.CauchyContourCalculation
  | .spectralGapEstimate =>
      context.framework.SpectralGapEstimateCalculation
  | .gaussianSplit =>
      context.framework.GaussianSplitCalculation
  | .commutatorIntegral =>
      context.framework.CommutatorIntegralCalculation
  | .correlationOptimization =>
      context.framework.CorrelationOptimizationCalculation
  | .exponentialClustering =>
      context.framework.EstablishedExponentialClustering
  | .nondegenerateSetup =>
      context.framework.NondegenerateGroundStateSetup
  | .connectedCorrelationInterpretation =>
      context.framework.ConnectedCorrelationInterpretation
  | .connectedClustering =>
      context.framework.EstablishedConnectedEqualTimeClustering
  | .finiteVolumeLimitSetup =>
      context.framework.FiniteVolumeThermodynamicSetup
  | .finiteVolumeTransfer =>
      context.framework.FiniteVolumeThermodynamicTransfer
  | .finiteVolumeLimitResult =>
      context.framework.EstablishedFiniteVolumeThermodynamicClustering
  | .directInfiniteSetup =>
      context.framework.DirectInfiniteSystemSetup
  | .directInfiniteCalculation =>
      context.framework.DirectInfiniteSystemCalculation
  | .directInfiniteResult =>
      context.framework.EstablishedDirectInfiniteSystemClustering
  | .quasiDegenerateSetup =>
      context.framework.QuasiDegenerateExtensionSetup
  | .quasiDegenerateCalculation =>
      context.framework.QuasiDegenerateExtensionCalculation
  | .quasiDegenerateScope =>
      context.framework.QuasiDegenerateScopeAssessment
  | .quasiDegenerateAssessment =>
      context.framework.EstablishedQuasiDegenerateAssessment
  | .fermionicSetup =>
      context.framework.FermionicExtensionSetup
  | .sourceEvenParity =>
      context.framework.observableHasEvenFermionParity
        context.framework.sourceObservable
  | .targetEvenParity =>
      context.framework.observableHasEvenFermionParity
        context.framework.targetObservable
  | .fermionicParityCalculation =>
      context.framework.FermionicParityCalculation
  | .fermionicExtension =>
      context.framework.EstablishedFermionicParityExtension
  | .completeScopedResult =>
      context.framework.CompleteScopedResult

def interpretFormula
    (context : SemanticContext) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext)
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
    (context : SemanticContext)
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds →
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyIndependentRoute
    (context : SemanticContext)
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

private theorem certifyDependentRoute
    (context : SemanticContext)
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

theorem quantum_dynamics_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.InteractionAndDynamicsSetup)
    (construction : context.framework.DynamicsConstruction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantumDynamics := by
  apply certifyIndependentRoute context .quantumDynamics
    dynamicsRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [dynamicsRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateDynamicsSetup
        .dynamicsSetup .dynamicsSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyDynamicsConstruction
        .dynamicsConstruction .dynamicsConstruction
          (by decide) (by rfl) construction
    · apply certifyPremiseAwareStep context .deriveDynamicsResult
        [.dynamicsSetup, .dynamicsConstruction]
        .dynamicsResult .dynamicsResult (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .dynamicsSetup .dynamicsSetup
          (by simp) (by rfl)
      have selectedConstruction :=
        atomOfPremise context premises .dynamicsConstruction
          .dynamicsConstruction (by simp) (by rfl)
      exact
        context.framework
          |>.standard_infinite_volume_construction_establishes_dynamics
            selectedSetup selectedConstruction
  · rfl
  · rfl
  · rfl

theorem actual_operator_limits_realize_source_dynamics_route
    (context : SemanticContext)
    (setup : context.framework.InteractionAndDynamicsSetup)
    (convergence : context.framework.InteractionAndDynamicsSetup →
      context.framework.operatorModel.FiniteVolumeConvergenceAt context.framework.selectedInteraction)
    (continuity : context.framework.InteractionAndDynamicsSetup →
      context.framework.operatorModel.StronglyContinuousAt context.framework.selectedInteraction) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .quantumDynamics :=
  quantum_dynamics_route_is_semantically_realized context setup
    (context.framework.actual_operator_limits_realize_dynamics_construction convergence continuity)

theorem finite_velocity_commutator_cone_route_is_semantically_realized
    (context : SemanticContext)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds coneRoute))
    (setup : context.framework.LocalCommutatorSetup)
    (identity : context.framework.CommutatorIdentityCalculation)
    (matrixUnits : context.framework.MatrixUnitCalculation)
    (integral : context.framework.IntegralInequalityCalculation)
    (iteration : context.framework.PositiveIterationCalculation)
    (explicitBound : context.framework.ExplicitConeCalculation)
    (interpretation : context.framework.ConePhysicalInterpretation)
    (scope : context.framework.ConeScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteVelocityCommutatorCone := by
  apply certifyDependentRoute context .finiteVelocityCommutatorCone
    coneRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [coneRoute] at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateLocalCommutatorSetup
        .localCommutatorSetup .localCommutatorSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyCommutatorIdentity
        .commutatorIdentity .commutatorIdentity
          (by decide) (by rfl) identity
    · exact certifyPremiseFreeAtomStep context .supplyMatrixUnitCalculation
        .matrixUnitCalculation .matrixUnitCalculation
          (by decide) (by rfl) matrixUnits
    · exact certifyPremiseFreeAtomStep context .supplyIntegralInequality
        .integralInequality .integralInequality
          (by decide) (by rfl) integral
    · exact certifyPremiseFreeAtomStep context .supplyPositiveIteration
        .positiveIteration .positiveIteration
          (by decide) (by rfl) iteration
    · exact certifyPremiseFreeAtomStep context .supplyExplicitConeCalculation
        .explicitConeCalculation .explicitConeCalculation
          (by decide) (by rfl) explicitBound
    · exact certifyPremiseFreeAtomStep context .supplyConeInterpretation
        .coneInterpretation .coneInterpretation
          (by decide) (by rfl) interpretation
    · exact certifyPremiseFreeAtomStep context .supplyConeScope
        .coneScope .coneScope (by decide) (by rfl) scope
    · apply certifyPremiseAwareStep context .deriveFiniteVelocityCone
        [.localCommutatorSetup, .commutatorIdentity,
          .matrixUnitCalculation, .integralInequality,
          .positiveIteration, .explicitConeCalculation,
          .coneInterpretation, .coneScope]
        .finiteVelocityCone .finiteVelocityCone (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .localCommutatorSetup
          .localCommutatorSetup (by simp) (by rfl)
      have selectedIdentity :=
        atomOfPremise context premises .commutatorIdentity
          .commutatorIdentity (by simp) (by rfl)
      have selectedMatrixUnits :=
        atomOfPremise context premises .matrixUnitCalculation
          .matrixUnitCalculation (by simp) (by rfl)
      have selectedIntegral :=
        atomOfPremise context premises .integralInequality
          .integralInequality (by simp) (by rfl)
      have selectedIteration :=
        atomOfPremise context premises .positiveIteration
          .positiveIteration (by simp) (by rfl)
      have selectedExplicitBound :=
        atomOfPremise context premises .explicitConeCalculation
          .explicitConeCalculation (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremise context premises .coneInterpretation
          .coneInterpretation (by simp) (by rfl)
      have selectedScope :=
        atomOfPremise context premises .coneScope .coneScope
          (by simp) (by rfl)
      exact
        context.framework
          |>.iterated_commutator_estimate_establishes_finite_velocity_cone
            selectedSetup selectedIdentity selectedMatrixUnits
              selectedIntegral selectedIteration selectedExplicitBound
                selectedInterpretation selectedScope
  · rfl
  · rfl
  · rfl

theorem complex_time_assessment_route_is_semantically_realized
    (context : SemanticContext)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds complexTimeRoute))
    (setup : context.framework.ComplexTimeSetup)
    (calculation : context.framework.ComplexTimeSubstitutionCalculation)
    (scope : context.framework.ComplexTimeScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .complexTimeAssessment := by
  apply certifyDependentRoute context .complexTimeAssessment
    complexTimeRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [complexTimeRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateComplexTimeSetup
        .complexTimeSetup .complexTimeSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyComplexTimeSubstitution .complexTimeSubstitution
        .complexTimeSubstitution (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context .supplyComplexTimeOpenBound
        .complexTimeOpenBound .complexTimeOpenBound
          (by decide) (by rfl) scope
    · apply certifyPremiseAwareStep context .deriveComplexTimeAssessment
        [.complexTimeSetup, .complexTimeSubstitution,
          .complexTimeOpenBound]
        .complexTimeAssessment .complexTimeAssessment (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .complexTimeSetup .complexTimeSetup
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .complexTimeSubstitution
          .complexTimeSubstitution (by simp) (by rfl)
      have selectedScope :=
        atomOfPremise context premises .complexTimeOpenBound
          .complexTimeOpenBound (by simp) (by rfl)
      exact
        context.framework
          |>.complex_time_substitution_retains_open_initial_bound
            selectedSetup selectedCalculation selectedScope
  · rfl
  · rfl
  · rfl

theorem exponential_clustering_route_is_semantically_realized
    (context : SemanticContext)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds clusteringRoute))
    (setup : context.framework.GappedRepresentationSetup)
    (analytic : context.framework.AnalyticApproximationCalculation)
    (contour : context.framework.CauchyContourCalculation)
    (spectral : context.framework.SpectralGapEstimateCalculation)
    (gaussian : context.framework.GaussianSplitCalculation)
    (commutator : context.framework.CommutatorIntegralCalculation)
    (optimization : context.framework.CorrelationOptimizationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exponentialClustering := by
  apply certifyDependentRoute context .exponentialClustering
    clusteringRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [clusteringRoute] at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateGappedRepresentationSetup .gappedRepresentationSetup
        .gappedRepresentationSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyAnalyticApproximation
        .analyticApproximation .analyticApproximation
          (by decide) (by rfl) analytic
    · exact certifyPremiseFreeAtomStep context .supplyCauchyContour
        .cauchyContour .cauchyContour (by decide) (by rfl) contour
    · exact certifyPremiseFreeAtomStep context .supplySpectralGapEstimate
        .spectralGapEstimate .spectralGapEstimate
          (by decide) (by rfl) spectral
    · exact certifyPremiseFreeAtomStep context .supplyGaussianSplit
        .gaussianSplit .gaussianSplit (by decide) (by rfl) gaussian
    · exact certifyPremiseFreeAtomStep context .supplyCommutatorIntegral
        .commutatorIntegral .commutatorIntegral
          (by decide) (by rfl) commutator
    · exact certifyPremiseFreeAtomStep context .supplyCorrelationOptimization
        .correlationOptimization .correlationOptimization
          (by decide) (by rfl) optimization
    · apply certifyPremiseAwareStep context .deriveExponentialClustering
        [.gappedRepresentationSetup, .analyticApproximation,
          .cauchyContour, .spectralGapEstimate, .gaussianSplit,
          .commutatorIntegral, .correlationOptimization]
        .exponentialClustering .exponentialClustering (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .gappedRepresentationSetup
          .gappedRepresentationSetup (by simp) (by rfl)
      have selectedAnalytic :=
        atomOfPremise context premises .analyticApproximation
          .analyticApproximation (by simp) (by rfl)
      have selectedContour :=
        atomOfPremise context premises .cauchyContour .cauchyContour
          (by simp) (by rfl)
      have selectedSpectral :=
        atomOfPremise context premises .spectralGapEstimate
          .spectralGapEstimate (by simp) (by rfl)
      have selectedGaussian :=
        atomOfPremise context premises .gaussianSplit .gaussianSplit
          (by simp) (by rfl)
      have selectedCommutator :=
        atomOfPremise context premises .commutatorIntegral
          .commutatorIntegral (by simp) (by rfl)
      have selectedOptimization :=
        atomOfPremise context premises .correlationOptimization
          .correlationOptimization (by simp) (by rfl)
      exact
        context.framework
          |>.spectral_gap_and_commutator_cone_establish_exponential_clustering
            selectedSetup selectedAnalytic selectedContour
              selectedSpectral selectedGaussian selectedCommutator
                selectedOptimization
  · rfl
  · rfl
  · rfl

theorem connected_equal_time_clustering_route_is_semantically_realized
    (context : SemanticContext)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds connectedRoute))
    (setup : context.framework.NondegenerateGroundStateSetup)
    (interpretation :
      context.framework.ConnectedCorrelationInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .connectedEqualTimeClustering := by
  apply certifyDependentRoute context .connectedEqualTimeClustering
    connectedRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [connectedRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateNondegenerateSetup
        .nondegenerateSetup .nondegenerateSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyConnectedCorrelationInterpretation
        .connectedCorrelationInterpretation .connectedCorrelationInterpretation
          (by decide) (by rfl) interpretation
    · apply certifyPremiseAwareStep context .deriveConnectedClustering
        [.nondegenerateSetup, .connectedCorrelationInterpretation]
        .connectedClustering .connectedClustering (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .nondegenerateSetup
          .nondegenerateSetup (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremise context premises .connectedCorrelationInterpretation
          .connectedCorrelationInterpretation (by simp) (by rfl)
      exact
        context.framework
          |>.nondegenerate_ground_state_yields_connected_equal_time_clustering
            selectedSetup selectedInterpretation
  · rfl
  · rfl
  · rfl

theorem finite_volume_thermodynamic_limit_route_is_semantically_realized
    (context : SemanticContext)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteLimitRoute))
    (setup : context.framework.FiniteVolumeThermodynamicSetup)
    (transfer : context.framework.FiniteVolumeThermodynamicTransfer) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteVolumeThermodynamicLimit := by
  apply certifyDependentRoute context .finiteVolumeThermodynamicLimit
    finiteLimitRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [finiteLimitRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateFiniteVolumeLimitSetup
        .finiteVolumeLimitSetup .finiteVolumeLimitSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyFiniteVolumeTransfer
        .finiteVolumeTransfer .finiteVolumeTransfer
          (by decide) (by rfl) transfer
    · apply certifyPremiseAwareStep context .deriveFiniteVolumeLimitResult
        [.finiteVolumeLimitSetup, .finiteVolumeTransfer]
        .finiteVolumeLimitResult .finiteVolumeLimitResult (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .finiteVolumeLimitSetup
          .finiteVolumeLimitSetup (by simp) (by rfl)
      have selectedTransfer :=
        atomOfPremise context premises .finiteVolumeTransfer
          .finiteVolumeTransfer (by simp) (by rfl)
      exact
        context.framework
          |>.uniform_finite_volume_bounds_transfer_clustering_to_limit
            selectedSetup selectedTransfer
  · rfl
  · rfl
  · rfl

theorem direct_infinite_system_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.DirectInfiniteSystemSetup)
    (calculation : context.framework.DirectInfiniteSystemCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .directInfiniteSystem := by
  apply certifyIndependentRoute context .directInfiniteSystem
    directInfiniteRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [directInfiniteRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateDirectInfiniteSetup
        .directInfiniteSetup .directInfiniteSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyDirectInfiniteCalculation
        .directInfiniteCalculation .directInfiniteCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveDirectInfiniteResult
        [.directInfiniteSetup, .directInfiniteCalculation]
        .directInfiniteResult .directInfiniteResult (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .directInfiniteSetup
          .directInfiniteSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .directInfiniteCalculation
          .directInfiniteCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.direct_infinite_system_gap_yields_clustering
            selectedSetup selectedCalculation
  · rfl
  · rfl
  · rfl

theorem quasi_degenerate_extension_route_is_semantically_realized
    (context : SemanticContext)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quasiDegenerateRoute))
    (setup : context.framework.QuasiDegenerateExtensionSetup)
    (calculation : context.framework.QuasiDegenerateExtensionCalculation)
    (scope : context.framework.QuasiDegenerateScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiDegenerateExtension := by
  apply certifyDependentRoute context .quasiDegenerateExtension
    quasiDegenerateRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [quasiDegenerateRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateQuasiDegenerateSetup
        .quasiDegenerateSetup .quasiDegenerateSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyQuasiDegenerateCalculation .quasiDegenerateCalculation
        .quasiDegenerateCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context .supplyQuasiDegenerateScope
        .quasiDegenerateScope .quasiDegenerateScope
          (by decide) (by rfl) scope
    · apply certifyPremiseAwareStep context
        .deriveQuasiDegenerateAssessment
        [.quasiDegenerateSetup, .quasiDegenerateCalculation,
          .quasiDegenerateScope]
        .quasiDegenerateAssessment .quasiDegenerateAssessment
          (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .quasiDegenerateSetup
          .quasiDegenerateSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .quasiDegenerateCalculation
          .quasiDegenerateCalculation (by simp) (by rfl)
      have selectedScope :=
        atomOfPremise context premises .quasiDegenerateScope
          .quasiDegenerateScope (by simp) (by rfl)
      exact
        context.framework
          |>.quasi_degenerate_extension_retains_projection_condition_scope
            selectedSetup selectedCalculation selectedScope
  · rfl
  · rfl
  · rfl

theorem fermionic_parity_extension_route_is_semantically_realized
    (context : SemanticContext)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fermionicRoute))
    (setup : context.framework.FermionicExtensionSetup)
    (sourceEven :
      context.framework.observableHasEvenFermionParity
        context.framework.sourceObservable)
    (targetEven :
      context.framework.observableHasEvenFermionParity
        context.framework.targetObservable)
    (calculation : context.framework.FermionicParityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fermionicParityExtension := by
  apply certifyDependentRoute context .fermionicParityExtension
    fermionicRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [fermionicRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateFermionicSetup
        .fermionicSetup .fermionicSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .stateSourceEvenParity
        .sourceEvenParity .sourceEvenParity
          (by decide) (by rfl) sourceEven
    · exact certifyPremiseFreeAtomStep context .stateTargetEvenParity
        .targetEvenParity .targetEvenParity
          (by decide) (by rfl) targetEven
    · exact certifyPremiseFreeAtomStep context
        .supplyFermionicParityCalculation .fermionicParityCalculation
        .fermionicParityCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveFermionicExtension
        [.fermionicSetup, .sourceEvenParity,
          .targetEvenParity, .fermionicParityCalculation]
        .fermionicExtension .fermionicExtension (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .fermionicSetup .fermionicSetup
          (by simp) (by rfl)
      have selectedSourceEven :=
        atomOfPremise context premises .sourceEvenParity .sourceEvenParity
          (by simp) (by rfl)
      have selectedTargetEven :=
        atomOfPremise context premises .targetEvenParity .targetEvenParity
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .fermionicParityCalculation
          .fermionicParityCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.fermionic_parity_selects_commutator_or_anticommutator_bound
            selectedSetup selectedSourceEven selectedTargetEven
              selectedCalculation
  · rfl
  · rfl
  · rfl

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  apply certifyDependentRoute context .completeScopedResult
    completeRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [completeRoute] at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.dynamicsResult, .finiteVelocityCone,
        .complexTimeAssessment, .exponentialClustering,
        .connectedClustering, .finiteVolumeLimitResult,
        .directInfiniteResult, .quasiDegenerateAssessment,
        .fermionicExtension]
      .completeResult .completeScopedResult (by decide) (by rfl)
    intro premises
    have selectedDynamics :=
      atomOfPremise context premises .dynamicsResult .dynamicsResult
        (by simp) (by rfl)
    have selectedCone :=
      atomOfPremise context premises .finiteVelocityCone .finiteVelocityCone
        (by simp) (by rfl)
    have selectedComplexTime :=
      atomOfPremise context premises .complexTimeAssessment
        .complexTimeAssessment (by simp) (by rfl)
    have selectedClustering :=
      atomOfPremise context premises .exponentialClustering
        .exponentialClustering (by simp) (by rfl)
    have selectedConnected :=
      atomOfPremise context premises .connectedClustering
        .connectedClustering (by simp) (by rfl)
    have selectedFiniteLimit :=
      atomOfPremise context premises .finiteVolumeLimitResult
        .finiteVolumeLimitResult (by simp) (by rfl)
    have selectedDirectInfinite :=
      atomOfPremise context premises .directInfiniteResult
        .directInfiniteResult (by simp) (by rfl)
    have selectedQuasiDegenerate :=
      atomOfPremise context premises .quasiDegenerateAssessment
        .quasiDegenerateAssessment (by simp) (by rfl)
    have selectedFermionic :=
      atomOfPremise context premises .fermionicExtension
        .fermionicExtension (by simp) (by rfl)
    exact
      context.framework
        |>.independent_routes_establish_complete_scoped_result
          selectedDynamics selectedCone selectedComplexTime
            selectedClustering selectedConnected selectedFiniteLimit
              selectedDirectInfinite selectedQuasiDegenerate
                selectedFermionic
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext)
    (dynamics :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quantumDynamics)
    (cone :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteVelocityCommutatorCone)
    (complexTime :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .complexTimeAssessment)
    (clustering :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exponentialClustering)
    (connected :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .connectedEqualTimeClustering)
    (finiteLimit :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteVolumeThermodynamicLimit)
    (directInfinite :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .directInfiniteSystem)
    (quasiDegenerate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiDegenerateExtension)
    (fermionic :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fermionicParityExtension)
    (complete :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completeScopedResult) :
    ∀ routeId,
      routeId ∈ routedArgument.routeIds →
        routedArgument.RouteSemanticallyCertified
          context.interpretAtom routeId := by
  intro routeId routeMem
  change routeId ∈
    [.quantumDynamics, .finiteVelocityCommutatorCone,
      .complexTimeAssessment, .exponentialClustering,
      .connectedEqualTimeClustering, .finiteVolumeThermodynamicLimit,
      .directInfiniteSystem, .quasiDegenerateExtension,
      .fermionicParityExtension, .completeScopedResult] at routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dynamics
  · exact cone
  · exact complexTime
  · exact clustering
  · exact connected
  · exact finiteLimit
  · exact directInfinite
  · exact quasiDegenerate
  · exact fermionic
  · exact complete

theorem actual_ground_representation_inputs_realize_source_clustering_route
    (context : SemanticContext)
    (dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds clusteringRoute))
    (cone : context.framework.EstablishedFiniteVelocityCone)
    (ground : context.framework.groundRepresentation.AdmissibleAt context.framework.selectedInteraction
      context.framework.selectedGroundState context.framework.selectedGroundProjection context.framework.selectedGap)
    (target : context.framework.groundRepresentation.TargetComponentsVanishAt
      context.framework.selectedGroundProjection context.framework.targetObservable context.framework.selectedGroundState)
    (analytic : context.framework.AnalyticApproximationCalculation)
    (contour : context.framework.CauchyContourCalculation)
    (spectral : context.framework.SpectralGapEstimateCalculation)
    (gaussian : context.framework.GaussianSplitCalculation)
    (commutator : context.framework.CommutatorIntegralCalculation)
    (optimization : context.framework.CorrelationOptimizationCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .exponentialClustering :=
  context.exponential_clustering_route_is_semantically_realized dependencies
    (context.framework.actual_ground_representation_realizes_source_gapped_setup cone ground target)
    analytic contour spectral gaussian commutator optimization

theorem exponential_clustering_atom_retains_actual_ground_representation
    (context : SemanticContext) (clustering : context.interpretAtom .exponentialClustering) :
    context.framework.groundRepresentation.AdmissibleAt context.framework.selectedInteraction
        context.framework.selectedGroundState context.framework.selectedGroundProjection context.framework.selectedGap ∧
      context.framework.groundRepresentation.TargetComponentsVanishAt
        context.framework.selectedGroundProjection context.framework.targetObservable context.framework.selectedGroundState :=
  context.framework.gapped_setup_retains_actual_ground_representation clustering.1

theorem actual_nondegenerate_semantics_realize_source_connected_route
    (context : SemanticContext)
    (dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds connectedRoute))
    (setup : context.framework.NondegenerateGroundStateSetup)
    (interpretation : context.framework.NondegenerateGroundStateSetup →
      context.framework.connectedEqualTimeCorrelationDecaysExponentially
        context.framework.selectedGroundState context.framework.sourceObservable context.framework.targetObservable
        context.framework.sourceRegion context.framework.targetRegion context.framework.selectedCorrelationBound) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .connectedEqualTimeClustering :=
  context.connected_equal_time_clustering_route_is_semantically_realized dependencies setup
    (context.framework.actual_ground_semantics_supply_connected_interpretation interpretation)

end SemanticContext

end PhysicsLogic.Papers.NachtergaeleSims2006
