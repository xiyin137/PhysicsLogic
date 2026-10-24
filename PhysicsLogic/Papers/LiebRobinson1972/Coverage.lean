import PhysicsLogic.Papers.LiebRobinson1972
import PhysicsLogic.Papers.LiebRobinson1972.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Lieb-Robinson 1972

Every source-map atom is interpreted through the paper-local quantum-spin,
commutator-cone, interaction-tail, quasi-local, and invariant-state
semantics. Every named route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LiebRobinson1972

open PhysicsLogic.Logic

structure SemanticContext where
  framework : PaperFramework

namespace SemanticContext

def interpretAtom (context : SemanticContext) : Atom → Prop
  | .dynamicsSetup =>
      context.framework.FiniteRangeDynamicsSetup
  | .dynamicsConstruction =>
      context.framework.DynamicsConstruction
  | .dynamicsResult =>
      context.framework.EstablishedFiniteRangeDynamics
  | .localSetup =>
      context.framework.LocalCommutatorSetup
  | .basisReductionCalculation =>
      context.framework.OneSiteBasisReductionCalculation
  | .basisReductionResult =>
      context.framework.OneSiteBasisReductionResult
  | .differentialInequalityCalculation =>
      context.framework.DifferentialInequalityCalculation
  | .differentialInequalityResult =>
      context.framework.DifferentialInequalityResult
  | .greenFunctionCalculation =>
      context.framework.GreenFunctionCalculation
  | .greenFunctionResult =>
      context.framework.GreenFunctionResult
  | .contourEstimateCalculation =>
      context.framework.ContourEstimateCalculation
  | .contourEstimateResult =>
      context.framework.ContourEstimateResult
  | .localConeBound =>
      context.framework.EstablishedStrictLocalCommutatorCone
  | .physicalInterpretationBridge =>
      context.framework.LocalConePhysicalInterpretation
  | .finiteInformationVelocity =>
      context.framework.informationPropagationHasFiniteGroupVelocity
        context.framework.finiteRangeInteraction context.framework.localBound
  | .exactZeroScope =>
      context.framework.LocalConeScopeAssessment
  | .finiteGroupVelocity =>
      context.framework.EstablishedFiniteGroupVelocity
  | .exponentialTailSetup =>
      context.framework.ExponentialTailSetup
  | .exponentialTailRefinement =>
      context.framework.ExponentialTailRefinement
  | .exponentialTailConeResult =>
      context.framework.ExponentialTailConeResult
  | .exponentialTailInterpretationBridge =>
      context.framework.ExponentialTailPhysicalInterpretation
  | .exponentialTailVelocity =>
      context.framework.informationPropagationHasFiniteGroupVelocity
        context.framework.exponentialTailInteraction
          context.framework.exponentialTailBound
  | .exponentialTailCalculationScope =>
      context.framework.ExponentialTailCalculationScope
  | .exponentialTailResult =>
      context.framework.EstablishedExponentialTailFiniteVelocity
  | .slowerTailSetup =>
      context.framework.SlowerTailSetup
  | .slowerTailRefinement =>
      context.framework.SlowerTailRefinement
  | .slowerTailDecreaseResult =>
      context.framework.SlowerTailResult
  | .slowerTailCalculationScope =>
      context.framework.SlowerTailScopeAssessment
  | .slowerTailAssessment =>
      context.framework.EstablishedSlowerTailAssessment
  | .velocityUpperBoundCalculation =>
      context.framework.VelocityUpperBoundAssessmentCalculation
  | .velocityUpperBoundAssessment =>
      context.framework.VelocityUpperBoundAssessment
  | .hierarchyConvergenceOpen =>
      context.framework.HierarchyConvergenceOpen
  | .qualifiedVelocityAssessment =>
      context.framework.EstablishedQualifiedVelocityEstimate
  | .quasiLocalSetup =>
      context.framework.QuasiLocalExtensionSetup
  | .quasiLocalCalculation =>
      context.framework.QuasiLocalExtensionCalculation
  | .quasiLocalResult =>
      context.framework.EstablishedQuasiLocalAsymptoticAbelianness
  | .invariantRepresentationSetup =>
      context.framework.InvariantRepresentationSetup
  | .coneMeanCalculation =>
      context.framework.ConeMeanCalculation
  | .gAbelianInference =>
      context.framework.GAbelianInference
  | .gAbelianResult =>
      context.framework.EstablishedGAbelianness
  | .decompositionSetup =>
      context.framework.InvariantStateDecompositionSetup
  | .decompositionTheorem =>
      context.framework.InvariantStateDecompositionTheorem
  | .decompositionResult =>
      context.framework.EstablishedUniqueInvariantStateDecomposition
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

private theorem atomOfPremise
    (context : SemanticContext)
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
    (context : SemanticContext)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

private theorem certifyPremiseAwareAtomStep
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

private theorem certifyRoute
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

theorem quasi_local_dynamics_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.FiniteRangeDynamicsSetup)
    (construction : context.framework.DynamicsConstruction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiLocalDynamics := by
  have setupClaim :=
    atomClaim context .dynamicsSetup .dynamicsSetup (by rfl) setup
  have constructionClaim :=
    atomClaim context .dynamicsConstruction .dynamicsConstruction
      (by rfl) construction
  have stepsSound :
      argument.StepsSound context.interpretAtom dynamicsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDynamicsSetup, .supplyDynamicsConstruction,
        .deriveDynamicsResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDynamicsSetup
        .dynamicsSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyDynamicsConstruction
        .dynamicsConstruction (by decide) constructionClaim
    · apply certifyPremiseAwareAtomStep context .deriveDynamicsResult
        [.dynamicsSetup, .dynamicsConstruction]
          .dynamicsResult .dynamicsResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .dynamicsSetup .dynamicsSetup (by simp) (by rfl)
      have selectedConstruction := atomOfPremiseIn context premises
        .dynamicsConstruction .dynamicsConstruction (by simp) (by rfl)
      exact context.framework
        |>.earlier_dynamics_construction_establishes_quasi_local_time_evolution
          selectedSetup selectedConstruction
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dynamicsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .quasiLocalDynamics dynamicsRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem actual_operator_regularity_realizes_source_dynamics_route
    (context : SemanticContext)
    (setup : context.framework.FiniteRangeDynamicsSetup)
    (regularity : context.framework.FiniteRangeDynamicsSetup →
      context.framework.operatorModel.StronglyContinuousAt context.framework.finiteRangeInteraction ∧
        context.framework.localTimeEvolutionIsAnalytic context.framework.finiteRangeInteraction ∧
        context.framework.operatorModel.FiniteVolumeConvergenceAt context.framework.finiteRangeInteraction) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .quasiLocalDynamics :=
  quasi_local_dynamics_route_is_semantically_realized context setup
    (context.framework.actual_operator_regularity_realizes_dynamics_construction regularity)

theorem actual_cubic_lattice_inputs_realize_source_dynamics_route
    (context : SemanticContext)
    (operators : context.framework.OperatorKinematicsAt)
    (lattice : context.framework.CubicLatticeKinematicsAt)
    (interaction : context.framework.operatorModel.LocalSelfAdjointInteractionAt
      context.framework.finiteRangeInteraction)
    (invariant : context.framework.latticeGeometry.TranslationInvariantAt
      context.framework.finiteRangeInteraction)
    (finiteRange : context.framework.latticeGeometry.FiniteRangeAt
      context.framework.finiteRangeInteraction)
    (regularity : context.framework.FiniteRangeDynamicsSetup →
      context.framework.operatorModel.StronglyContinuousAt context.framework.finiteRangeInteraction ∧
        context.framework.localTimeEvolutionIsAnalytic context.framework.finiteRangeInteraction ∧
        context.framework.operatorModel.FiniteVolumeConvergenceAt context.framework.finiteRangeInteraction) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .quasiLocalDynamics :=
  context.actual_operator_regularity_realizes_source_dynamics_route
    (context.framework.actual_cubic_interaction_realizes_finite_range_setup
      operators lattice interaction invariant finiteRange) regularity

theorem certified_dynamics_retains_actual_cubic_lattice
    (context : SemanticContext)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .quasiLocalDynamics) :
    context.framework.CubicLatticeKinematicsAt ∧
    context.framework.latticeGeometry.TranslationInvariantAt context.framework.finiteRangeInteraction ∧
    context.framework.latticeGeometry.FiniteRangeAt context.framework.finiteRangeInteraction ∧
    context.framework.latticeGeometry.DynamicsTranslationCovariantAt
      context.framework.finiteRangeInteraction := by
  have dynamics : context.framework.EstablishedFiniteRangeDynamics :=
    RoutedArgument.formula_eval_of_route_certificate routedArgument context.interpretAtom
      .quasiLocalDynamics .dynamicsResult (.atom .dynamicsResult) certificate
      (RoutedArgument.routeDeclaresOutput_of_lookup routedArgument
        .quasiLocalDynamics .dynamicsResult dynamicsRoute (by rfl) (by decide)) (by rfl)
  exact context.framework.established_dynamics_derives_actual_spacetime_covariance dynamics

theorem local_commutator_cone_route_is_semantically_realized
    (context : SemanticContext)
    (dynamicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiLocalDynamics)
    (setup : context.framework.LocalCommutatorLocalSetup)
    (basis : context.framework.OneSiteBasisReductionCalculation)
    (differential : context.framework.DifferentialInequalityCalculation)
    (green : context.framework.GreenFunctionCalculation)
    (contour : context.framework.ContourEstimateCalculation)
    (interpretation : context.framework.LocalConePhysicalInterpretation)
    (scope : context.framework.LocalConeScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localCommutatorCone := by
  have basisCalculationClaim :=
    atomClaim context .basisReductionCalculation
      .basisReductionCalculation (by rfl) basis
  have differentialCalculationClaim :=
    atomClaim context .differentialInequalityCalculation
      .differentialInequalityCalculation (by rfl) differential
  have greenCalculationClaim :=
    atomClaim context .greenFunctionCalculation
      .greenFunctionCalculation (by rfl) green
  have contourCalculationClaim :=
    atomClaim context .contourEstimateCalculation
      .contourEstimateCalculation (by rfl) contour
  have interpretationBridgeClaim :=
    atomClaim context .physicalInterpretationBridge
      .physicalInterpretationBridge
      (by rfl) interpretation
  have scopeClaim :=
    atomClaim context .exactZeroScope .exactZeroScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom localConeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLocalSetup, .supplyBasisReductionCalculation,
        .deriveBasisReductionResult,
        .supplyDifferentialInequalityCalculation,
        .deriveDifferentialInequalityResult,
        .supplyGreenFunctionCalculation, .deriveGreenFunctionResult,
        .supplyContourEstimateCalculation, .deriveContourEstimateResult,
        .assembleLocalConeBound, .statePhysicalInterpretationBridge,
        .deriveFiniteInformationVelocity, .recordExactZeroScope,
        .deriveFiniteGroupVelocity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareAtomStep context .stateLocalSetup
        [.dynamicsResult] .localSetup .localSetup (by decide) (by rfl)
      intro premises
      have selectedDynamics := atomOfPremiseIn context premises
        .dynamicsResult .dynamicsResult (by simp) (by rfl)
      exact ⟨selectedDynamics, setup⟩
    · exact certifyPremiseFreeStep context .supplyBasisReductionCalculation
        .basisReductionCalculation (by decide) basisCalculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveBasisReductionResult
        [.localSetup, .basisReductionCalculation]
          .basisReductionResult .basisReductionResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .localSetup .localSetup (by simp) (by rfl)
      have selectedBasis := atomOfPremiseIn context premises
        .basisReductionCalculation .basisReductionCalculation
          (by simp) (by rfl)
      exact selectedBasis selectedSetup
    · exact certifyPremiseFreeStep context
        .supplyDifferentialInequalityCalculation
        .differentialInequalityCalculation
          (by decide) differentialCalculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveDifferentialInequalityResult
        [.localSetup, .basisReductionResult,
          .differentialInequalityCalculation]
        .differentialInequalityResult .differentialInequalityResult
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .localSetup .localSetup (by simp) (by rfl)
      have selectedBasis := atomOfPremiseIn context premises
        .basisReductionResult .basisReductionResult (by simp) (by rfl)
      have selectedDifferential := atomOfPremiseIn context premises
        .differentialInequalityCalculation
          .differentialInequalityCalculation (by simp) (by rfl)
      exact selectedDifferential selectedSetup selectedBasis
    · exact certifyPremiseFreeStep context .supplyGreenFunctionCalculation
        .greenFunctionCalculation (by decide) greenCalculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveGreenFunctionResult
        [.differentialInequalityResult, .greenFunctionCalculation]
          .greenFunctionResult .greenFunctionResult (by decide) (by rfl)
      intro premises
      have selectedDifferential := atomOfPremiseIn context premises
        .differentialInequalityResult .differentialInequalityResult
          (by simp) (by rfl)
      have selectedGreen := atomOfPremiseIn context premises
        .greenFunctionCalculation .greenFunctionCalculation
          (by simp) (by rfl)
      exact selectedGreen selectedDifferential
    · exact certifyPremiseFreeStep context
        .supplyContourEstimateCalculation .contourEstimateCalculation
          (by decide) contourCalculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveContourEstimateResult
        [.greenFunctionResult, .contourEstimateCalculation]
          .contourEstimateResult .contourEstimateResult
          (by decide) (by rfl)
      intro premises
      have selectedGreen := atomOfPremiseIn context premises
        .greenFunctionResult .greenFunctionResult (by simp) (by rfl)
      have selectedContour := atomOfPremiseIn context premises
        .contourEstimateCalculation .contourEstimateCalculation
          (by simp) (by rfl)
      exact selectedContour selectedGreen
    · apply certifyPremiseAwareAtomStep context .assembleLocalConeBound
        [.localSetup, .basisReductionResult,
          .differentialInequalityResult, .greenFunctionResult,
          .contourEstimateResult]
        .localConeBound .localConeBound (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .localSetup .localSetup (by simp) (by rfl)
      have selectedBasis := atomOfPremiseIn context premises
        .basisReductionResult .basisReductionResult (by simp) (by rfl)
      have selectedDifferential := atomOfPremiseIn context premises
        .differentialInequalityResult .differentialInequalityResult
          (by simp) (by rfl)
      have selectedGreen := atomOfPremiseIn context premises
        .greenFunctionResult .greenFunctionResult (by simp) (by rfl)
      have selectedContour := atomOfPremiseIn context premises
        .contourEstimateResult .contourEstimateResult (by simp) (by rfl)
      exact
        ⟨selectedSetup, selectedBasis, selectedDifferential,
          selectedGreen.1, selectedGreen.2.1, selectedGreen.2.2,
          selectedContour.1, selectedContour.2.1,
          selectedContour.2.2.1, selectedContour.2.2.2.1,
          selectedContour.2.2.2.2⟩
    · exact certifyPremiseFreeStep context
        .statePhysicalInterpretationBridge .physicalInterpretationBridge
          (by decide) interpretationBridgeClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveFiniteInformationVelocity
        [.contourEstimateResult, .physicalInterpretationBridge]
          .finiteInformationVelocity .finiteInformationVelocity
          (by decide) (by rfl)
      intro premises
      have selectedContour := atomOfPremiseIn context premises
        .contourEstimateResult .contourEstimateResult (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .physicalInterpretationBridge .physicalInterpretationBridge
          (by simp) (by rfl)
      exact selectedInterpretation selectedContour
    · exact certifyPremiseFreeStep context .recordExactZeroScope
        .exactZeroScope (by decide) scopeClaim
    · apply certifyPremiseAwareAtomStep context .deriveFiniteGroupVelocity
        [.localConeBound, .finiteInformationVelocity, .exactZeroScope]
        .finiteGroupVelocity .finiteGroupVelocity (by decide) (by rfl)
      intro premises
      have selectedCone := atomOfPremiseIn context premises
        .localConeBound .localConeBound (by simp) (by rfl)
      have selectedVelocity := atomOfPremiseIn context premises
        .finiteInformationVelocity .finiteInformationVelocity
          (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .exactZeroScope .exactZeroScope (by simp) (by rfl)
      exact ⟨selectedCone, selectedVelocity, selectedScope⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds localConeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.quasiLocalDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact dynamicsCertificate
  exact
    certifyRoute context .localCommutatorCone localConeRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem exponential_tail_extension_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.ExponentialTailSetup)
    (refinement : context.framework.ExponentialTailRefinement)
    (interpretation :
      context.framework.ExponentialTailPhysicalInterpretation)
    (scope : context.framework.ExponentialTailCalculationScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exponentialTailExtension := by
  have setupClaim :=
    atomClaim context .exponentialTailSetup .exponentialTailSetup
      (by rfl) setup
  have refinementClaim :=
    atomClaim context .exponentialTailRefinement
      .exponentialTailRefinement (by rfl) refinement
  have interpretationClaim :=
    atomClaim context .exponentialTailInterpretationBridge
      .exponentialTailInterpretationBridge (by rfl) interpretation
  have scopeClaim :=
    atomClaim context .exponentialTailCalculationScope
      .exponentialTailCalculationScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom
        exponentialTailRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExponentialTailSetup, .deferExponentialTailRefinement,
        .deriveExponentialTailConeResult,
        .stateExponentialTailInterpretationBridge,
        .deriveExponentialTailVelocity,
        .recordExponentialTailCalculationScope,
        .deriveExponentialTailResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateExponentialTailSetup
        .exponentialTailSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .deferExponentialTailRefinement
        .exponentialTailRefinement (by decide) refinementClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveExponentialTailConeResult
        [.exponentialTailSetup, .exponentialTailRefinement]
        .exponentialTailConeResult .exponentialTailConeResult
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .exponentialTailSetup .exponentialTailSetup (by simp) (by rfl)
      have selectedRefinement := atomOfPremiseIn context premises
        .exponentialTailRefinement .exponentialTailRefinement
          (by simp) (by rfl)
      exact selectedRefinement selectedSetup
    · exact certifyPremiseFreeStep context
        .stateExponentialTailInterpretationBridge
        .exponentialTailInterpretationBridge
          (by decide) interpretationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveExponentialTailVelocity
        [.exponentialTailConeResult,
          .exponentialTailInterpretationBridge]
        .exponentialTailVelocity .exponentialTailVelocity
          (by decide) (by rfl)
      intro premises
      have selectedCone := atomOfPremiseIn context premises
        .exponentialTailConeResult .exponentialTailConeResult
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .exponentialTailInterpretationBridge
          .exponentialTailInterpretationBridge (by simp) (by rfl)
      exact selectedInterpretation selectedCone
    · exact certifyPremiseFreeStep context
        .recordExponentialTailCalculationScope
        .exponentialTailCalculationScope (by decide) scopeClaim
    · apply certifyPremiseAwareAtomStep context .deriveExponentialTailResult
        [.exponentialTailSetup, .exponentialTailConeResult,
          .exponentialTailVelocity, .exponentialTailCalculationScope]
        .exponentialTailResult .exponentialTailResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .exponentialTailSetup .exponentialTailSetup (by simp) (by rfl)
      have selectedCone := atomOfPremiseIn context premises
        .exponentialTailConeResult .exponentialTailConeResult
          (by simp) (by rfl)
      have selectedVelocity := atomOfPremiseIn context premises
        .exponentialTailVelocity .exponentialTailVelocity
          (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .exponentialTailCalculationScope .exponentialTailCalculationScope
          (by simp) (by rfl)
      exact ⟨selectedSetup, selectedCone, selectedVelocity, selectedScope⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds exponentialTailRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .exponentialTailExtension exponentialTailRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem slower_tail_assessment_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.SlowerTailSetup)
    (refinement : context.framework.SlowerTailRefinement)
    (scope : context.framework.SlowerTailScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .slowerTailAssessment := by
  have setupClaim :=
    atomClaim context .slowerTailSetup .slowerTailSetup (by rfl) setup
  have refinementClaim :=
    atomClaim context .slowerTailRefinement .slowerTailRefinement
      (by rfl) refinement
  have scopeClaim :=
    atomClaim context .slowerTailCalculationScope
      .slowerTailCalculationScope
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom slowerTailRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSlowerTailSetup, .deferSlowerTailRefinement,
        .deriveSlowerTailDecreaseResult,
        .recordSlowerTailCalculationScope, .deriveSlowerTailAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSlowerTailSetup
        .slowerTailSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .deferSlowerTailRefinement
        .slowerTailRefinement (by decide) refinementClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveSlowerTailDecreaseResult
        [.slowerTailSetup, .slowerTailRefinement]
          .slowerTailDecreaseResult .slowerTailDecreaseResult
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .slowerTailSetup .slowerTailSetup (by simp) (by rfl)
      have selectedRefinement := atomOfPremiseIn context premises
        .slowerTailRefinement .slowerTailRefinement (by simp) (by rfl)
      exact selectedRefinement selectedSetup
    · exact certifyPremiseFreeStep context .recordSlowerTailCalculationScope
        .slowerTailCalculationScope
          (by decide) scopeClaim
    · apply certifyPremiseAwareAtomStep context .deriveSlowerTailAssessment
        [.slowerTailSetup, .slowerTailDecreaseResult,
          .slowerTailCalculationScope]
        .slowerTailAssessment .slowerTailAssessment (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .slowerTailSetup .slowerTailSetup (by simp) (by rfl)
      have selectedDecrease := atomOfPremiseIn context premises
        .slowerTailDecreaseResult .slowerTailDecreaseResult
          (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .slowerTailCalculationScope .slowerTailCalculationScope
          (by simp) (by rfl)
      exact ⟨selectedSetup, selectedDecrease, selectedScope⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds slowerTailRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .slowerTailAssessment slowerTailRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem velocity_estimate_assessment_route_is_semantically_realized
    (context : SemanticContext)
    (dynamicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiLocalDynamics)
    (localConeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localCommutatorCone)
    (calculation :
      context.framework.VelocityUpperBoundAssessmentCalculation)
    (convergenceOpen : context.framework.HierarchyConvergenceOpen) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .velocityEstimateAssessment := by
  have calculationClaim :=
    atomClaim context .velocityUpperBoundCalculation
      .velocityUpperBoundCalculation (by rfl) calculation
  have openClaim :=
    atomClaim context .hierarchyConvergenceOpen
      .hierarchyConvergenceOpen (by rfl) convergenceOpen
  have stepsSound :
      argument.StepsSound context.interpretAtom
        velocityAssessmentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyVelocityUpperBoundCalculation,
        .deriveVelocityUpperBoundAssessment,
        .recordHierarchyConvergenceOpen,
        .deriveQualifiedVelocityAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyVelocityUpperBoundCalculation .velocityUpperBoundCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveVelocityUpperBoundAssessment
        [.finiteGroupVelocity, .velocityUpperBoundCalculation]
          .velocityUpperBoundAssessment .velocityUpperBoundAssessment
          (by decide) (by rfl)
      intro premises
      have selectedVelocity := atomOfPremiseIn context premises
        .finiteGroupVelocity .finiteGroupVelocity (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .velocityUpperBoundCalculation .velocityUpperBoundCalculation
          (by simp) (by rfl)
      exact selectedCalculation selectedVelocity
    · exact certifyPremiseFreeStep context
        .recordHierarchyConvergenceOpen .hierarchyConvergenceOpen
          (by decide) openClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveQualifiedVelocityAssessment
        [.finiteGroupVelocity, .velocityUpperBoundAssessment,
          .hierarchyConvergenceOpen]
        .qualifiedVelocityAssessment .qualifiedVelocityAssessment
          (by decide) (by rfl)
      intro premises
      have selectedVelocity := atomOfPremiseIn context premises
        .finiteGroupVelocity .finiteGroupVelocity (by simp) (by rfl)
      have selectedUpper := atomOfPremiseIn context premises
        .velocityUpperBoundAssessment .velocityUpperBoundAssessment
          (by simp) (by rfl)
      have selectedOpen := atomOfPremiseIn context premises
        .hierarchyConvergenceOpen .hierarchyConvergenceOpen
          (by simp) (by rfl)
      exact ⟨selectedVelocity, selectedUpper, selectedOpen⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds velocityAssessmentRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.localCommutatorCone, .quasiLocalDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact localConeCertificate
    · exact dynamicsCertificate
  exact
    certifyRoute context .velocityEstimateAssessment velocityAssessmentRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem quasi_local_asymptotic_abelianness_route_is_semantically_realized
    (context : SemanticContext)
    (dynamicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiLocalDynamics)
    (localConeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localCommutatorCone)
    (setup : context.framework.QuasiLocalExtensionLocalSetup)
    (calculation : context.framework.QuasiLocalExtensionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiLocalAsymptoticAbelianness := by
  have calculationClaim :=
    atomClaim context .quasiLocalCalculation .quasiLocalCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom quasiLocalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateQuasiLocalSetup, .supplyQuasiLocalExtensionCalculation,
        .deriveQuasiLocalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareAtomStep context .stateQuasiLocalSetup
        [.finiteGroupVelocity] .quasiLocalSetup .quasiLocalSetup
          (by decide) (by rfl)
      intro premises
      have selectedVelocity := atomOfPremiseIn context premises
        .finiteGroupVelocity .finiteGroupVelocity (by simp) (by rfl)
      exact ⟨selectedVelocity.1, setup⟩
    · exact certifyPremiseFreeStep context
        .supplyQuasiLocalExtensionCalculation .quasiLocalCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveQuasiLocalResult
        [.quasiLocalSetup, .quasiLocalCalculation]
        .quasiLocalResult .quasiLocalResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .quasiLocalSetup .quasiLocalSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .quasiLocalCalculation .quasiLocalCalculation (by simp) (by rfl)
      exact ⟨selectedSetup, selectedCalculation selectedSetup⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quasiLocalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.localCommutatorCone, .quasiLocalDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact localConeCertificate
    · exact dynamicsCertificate
  exact
    certifyRoute context .quasiLocalAsymptoticAbelianness quasiLocalRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem g_abelianness_route_is_semantically_realized
    (context : SemanticContext)
    (dynamicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiLocalDynamics)
    (localConeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localCommutatorCone)
    (quasiLocalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiLocalAsymptoticAbelianness)
    (setup : context.framework.InvariantRepresentationLocalSetup)
    (meanCalculation : context.framework.ConeMeanCalculation)
    (inference : context.framework.GAbelianInference) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gAbelianness := by
  have meanClaim :=
    atomClaim context .coneMeanCalculation .coneMeanCalculation
      (by rfl) meanCalculation
  have inferenceClaim :=
    atomClaim context .gAbelianInference .gAbelianInference
      (by rfl) inference
  have stepsSound :
      argument.StepsSound context.interpretAtom gAbelianRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInvariantRepresentationSetup, .supplyConeMeanCalculation,
        .supplyGAbelianInference, .deriveGAbelianResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareAtomStep context
        .stateInvariantRepresentationSetup
        [.quasiLocalResult] .invariantRepresentationSetup
          .invariantRepresentationSetup (by decide) (by rfl)
      intro premises
      have selectedQuasiLocal := atomOfPremiseIn context premises
        .quasiLocalResult .quasiLocalResult (by simp) (by rfl)
      exact ⟨selectedQuasiLocal, setup⟩
    · exact certifyPremiseFreeStep context .supplyConeMeanCalculation
        .coneMeanCalculation (by decide) meanClaim
    · exact certifyPremiseFreeStep context .supplyGAbelianInference
        .gAbelianInference (by decide) inferenceClaim
    · apply certifyPremiseAwareAtomStep context .deriveGAbelianResult
        [.invariantRepresentationSetup, .coneMeanCalculation,
          .gAbelianInference]
        .gAbelianResult .gAbelianResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .invariantRepresentationSetup .invariantRepresentationSetup
          (by simp) (by rfl)
      have selectedMean := atomOfPremiseIn context premises
        .coneMeanCalculation .coneMeanCalculation (by simp) (by rfl)
      have selectedInference := atomOfPremiseIn context premises
        .gAbelianInference .gAbelianInference (by simp) (by rfl)
      have meanResult := selectedMean selectedSetup
      have result := selectedInference selectedSetup meanResult
      exact ⟨selectedSetup, meanResult, result.1, result.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gAbelianRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.quasiLocalAsymptoticAbelianness, .localCommutatorCone,
          .quasiLocalDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact quasiLocalCertificate
    · exact localConeCertificate
    · exact dynamicsCertificate
  exact
    certifyRoute context .gAbelianness gAbelianRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem invariant_state_decomposition_route_is_semantically_realized
    (context : SemanticContext)
    (dynamicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiLocalDynamics)
    (localConeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localCommutatorCone)
    (quasiLocalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiLocalAsymptoticAbelianness)
    (gAbelianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gAbelianness)
    (decomposition :
      context.framework.InvariantStateDecompositionTheorem) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .invariantStateDecomposition := by
  have theoremClaim :=
    atomClaim context .decompositionTheorem .decompositionTheorem
      (by rfl) decomposition
  have stepsSound :
      argument.StepsSound context.interpretAtom
        decompositionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDecompositionSetup, .supplyDecompositionTheorem,
        .deriveDecompositionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareAtomStep context .stateDecompositionSetup
        [.gAbelianResult] .decompositionSetup .decompositionSetup
          (by decide) (by rfl)
      intro premises
      exact atomOfPremiseIn context premises
        .gAbelianResult .gAbelianResult (by simp) (by rfl)
    · exact certifyPremiseFreeStep context .supplyDecompositionTheorem
        .decompositionTheorem (by decide) theoremClaim
    · apply certifyPremiseAwareAtomStep context .deriveDecompositionResult
        [.decompositionSetup, .decompositionTheorem]
        .decompositionResult .decompositionResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .decompositionSetup .decompositionSetup (by simp) (by rfl)
      have selectedTheorem := atomOfPremiseIn context premises
        .decompositionTheorem .decompositionTheorem (by simp) (by rfl)
      exact ⟨selectedSetup, selectedTheorem selectedSetup⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds decompositionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.gAbelianness, .quasiLocalAsymptoticAbelianness,
          .localCommutatorCone, .quasiLocalDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact gAbelianCertificate
    · exact quasiLocalCertificate
    · exact localConeCertificate
    · exact dynamicsCertificate
  exact
    certifyRoute context .invariantStateDecomposition decompositionRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext)
    (dynamicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiLocalDynamics)
    (localConeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localCommutatorCone)
    (exponentialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exponentialTailExtension)
    (slowerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .slowerTailAssessment)
    (velocityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .velocityEstimateAssessment)
    (quasiLocalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiLocalAsymptoticAbelianness)
    (gAbelianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gAbelianness)
    (decompositionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .invariantStateDecomposition) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareAtomStep context .assembleCompleteResult
      [.dynamicsResult, .finiteGroupVelocity,
        .exponentialTailResult, .slowerTailAssessment,
        .qualifiedVelocityAssessment, .quasiLocalResult,
        .gAbelianResult, .decompositionResult]
      .completeResult .completeScopedResult (by decide) (by rfl)
    intro premises
    have selectedDynamics := atomOfPremiseIn context premises
      .dynamicsResult .dynamicsResult (by simp) (by rfl)
    have selectedVelocity := atomOfPremiseIn context premises
      .finiteGroupVelocity .finiteGroupVelocity (by simp) (by rfl)
    have selectedExponential := atomOfPremiseIn context premises
      .exponentialTailResult .exponentialTailResult (by simp) (by rfl)
    have selectedSlower := atomOfPremiseIn context premises
      .slowerTailAssessment .slowerTailAssessment (by simp) (by rfl)
    have selectedAssessment := atomOfPremiseIn context premises
      .qualifiedVelocityAssessment .qualifiedVelocityAssessment
        (by simp) (by rfl)
    have selectedQuasiLocal := atomOfPremiseIn context premises
      .quasiLocalResult .quasiLocalResult (by simp) (by rfl)
    have selectedGAbelian := atomOfPremiseIn context premises
      .gAbelianResult .gAbelianResult (by simp) (by rfl)
    have selectedDecomposition := atomOfPremiseIn context premises
      .decompositionResult .decompositionResult (by simp) (by rfl)
    exact context.framework
      |>.independent_routes_establish_complete_scoped_result
        selectedDynamics selectedVelocity selectedExponential selectedSlower
          selectedAssessment selectedQuasiLocal selectedGAbelian
            selectedDecomposition
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.quasiLocalDynamics, .localCommutatorCone,
          .exponentialTailExtension, .slowerTailAssessment,
          .velocityEstimateAssessment, .quasiLocalAsymptoticAbelianness,
          .gAbelianness, .invariantStateDecomposition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dynamicsCertificate
    · exact localConeCertificate
    · exact exponentialCertificate
    · exact slowerCertificate
    · exact velocityCertificate
    · exact quasiLocalCertificate
    · exact gAbelianCertificate
    · exact decompositionCertificate
  exact
    certifyRoute context .completeScopedResult completeRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Lieb-Robinson route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext)
    (dynamicsSetup : context.framework.FiniteRangeDynamicsSetup)
    (dynamicsConstruction : context.framework.DynamicsConstruction)
    (localSetup : context.framework.LocalCommutatorLocalSetup)
    (basisCalculation :
      context.framework.OneSiteBasisReductionCalculation)
    (differentialCalculation :
      context.framework.DifferentialInequalityCalculation)
    (greenCalculation : context.framework.GreenFunctionCalculation)
    (contourCalculation : context.framework.ContourEstimateCalculation)
    (localInterpretation :
      context.framework.LocalConePhysicalInterpretation)
    (localScope : context.framework.LocalConeScopeAssessment)
    (exponentialSetup : context.framework.ExponentialTailSetup)
    (exponentialRefinement :
      context.framework.ExponentialTailRefinement)
    (exponentialInterpretation :
      context.framework.ExponentialTailPhysicalInterpretation)
    (exponentialScope :
      context.framework.ExponentialTailCalculationScope)
    (slowerSetup : context.framework.SlowerTailSetup)
    (slowerRefinement : context.framework.SlowerTailRefinement)
    (slowerScope : context.framework.SlowerTailScopeAssessment)
    (velocityCalculation :
      context.framework.VelocityUpperBoundAssessmentCalculation)
    (hierarchyOpen : context.framework.HierarchyConvergenceOpen)
    (quasiLocalSetup : context.framework.QuasiLocalExtensionLocalSetup)
    (quasiLocalCalculation :
      context.framework.QuasiLocalExtensionCalculation)
    (invariantSetup :
      context.framework.InvariantRepresentationLocalSetup)
    (meanCalculation : context.framework.ConeMeanCalculation)
    (gAbelianInference : context.framework.GAbelianInference)
    (decompositionTheorem :
      context.framework.InvariantStateDecompositionTheorem) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have dynamics :=
    quasi_local_dynamics_route_is_semantically_realized
      context dynamicsSetup dynamicsConstruction
  have localCone :=
    local_commutator_cone_route_is_semantically_realized
      context dynamics localSetup basisCalculation differentialCalculation
        greenCalculation contourCalculation localInterpretation localScope
  have exponential :=
    exponential_tail_extension_route_is_semantically_realized
      context exponentialSetup exponentialRefinement
        exponentialInterpretation exponentialScope
  have slower :=
    slower_tail_assessment_route_is_semantically_realized
      context slowerSetup slowerRefinement slowerScope
  have velocity :=
    velocity_estimate_assessment_route_is_semantically_realized
      context dynamics localCone velocityCalculation hierarchyOpen
  have quasiLocal :=
    quasi_local_asymptotic_abelianness_route_is_semantically_realized
      context dynamics localCone quasiLocalSetup quasiLocalCalculation
  have gAbelian :=
    g_abelianness_route_is_semantically_realized
      context dynamics localCone quasiLocal invariantSetup meanCalculation
        gAbelianInference
  have decomposition :=
    invariant_state_decomposition_route_is_semantically_realized
      context dynamics localCone quasiLocal gAbelian decompositionTheorem
  have complete :=
    complete_scoped_result_route_is_semantically_realized
      context dynamics localCone exponential slower velocity quasiLocal
        gAbelian decomposition
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dynamics
  · exact localCone
  · exact exponential
  · exact slower
  · exact velocity
  · exact quasiLocal
  · exact gAbelian
  · exact decomposition
  · exact complete

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext)
    (dynamicsSetup : context.framework.FiniteRangeDynamicsSetup)
    (dynamicsConstruction : context.framework.DynamicsConstruction)
    (localSetup : context.framework.LocalCommutatorLocalSetup)
    (basisCalculation :
      context.framework.OneSiteBasisReductionCalculation)
    (differentialCalculation :
      context.framework.DifferentialInequalityCalculation)
    (greenCalculation : context.framework.GreenFunctionCalculation)
    (contourCalculation : context.framework.ContourEstimateCalculation)
    (localInterpretation :
      context.framework.LocalConePhysicalInterpretation)
    (localScope : context.framework.LocalConeScopeAssessment)
    (exponentialSetup : context.framework.ExponentialTailSetup)
    (exponentialRefinement :
      context.framework.ExponentialTailRefinement)
    (exponentialInterpretation :
      context.framework.ExponentialTailPhysicalInterpretation)
    (exponentialScope :
      context.framework.ExponentialTailCalculationScope)
    (slowerSetup : context.framework.SlowerTailSetup)
    (slowerRefinement : context.framework.SlowerTailRefinement)
    (slowerScope : context.framework.SlowerTailScopeAssessment)
    (velocityCalculation :
      context.framework.VelocityUpperBoundAssessmentCalculation)
    (hierarchyOpen : context.framework.HierarchyConvergenceOpen)
    (quasiLocalSetup : context.framework.QuasiLocalExtensionLocalSetup)
    (quasiLocalCalculation :
      context.framework.QuasiLocalExtensionCalculation)
    (invariantSetup :
      context.framework.InvariantRepresentationLocalSetup)
    (meanCalculation : context.framework.ConeMeanCalculation)
    (gAbelianInference : context.framework.GAbelianInference)
    (decompositionTheorem :
      context.framework.InvariantStateDecompositionTheorem) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context dynamicsSetup
      dynamicsConstruction localSetup basisCalculation
        differentialCalculation greenCalculation contourCalculation
          localInterpretation localScope exponentialSetup
            exponentialRefinement exponentialInterpretation
              exponentialScope slowerSetup slowerRefinement slowerScope
                velocityCalculation hierarchyOpen quasiLocalSetup
                  quasiLocalCalculation invariantSetup meanCalculation
                    gAbelianInference decompositionTheorem
  intro routeId
  cases routeId with
  | quasiLocalDynamics =>
      exact routesCertified .quasiLocalDynamics (by native_decide)
  | localCommutatorCone =>
      exact routesCertified .localCommutatorCone (by native_decide)
  | exponentialTailExtension =>
      exact routesCertified .exponentialTailExtension (by native_decide)
  | slowerTailAssessment =>
      exact routesCertified .slowerTailAssessment (by native_decide)
  | velocityEstimateAssessment =>
      exact routesCertified .velocityEstimateAssessment (by native_decide)
  | quasiLocalAsymptoticAbelianness =>
      exact routesCertified .quasiLocalAsymptoticAbelianness (by native_decide)
  | gAbelianness =>
      exact routesCertified .gAbelianness (by native_decide)
  | invariantStateDecomposition =>
      exact routesCertified .invariantStateDecomposition (by native_decide)
  | completeScopedResult =>
      exact routesCertified .completeScopedResult (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.LiebRobinson1972
