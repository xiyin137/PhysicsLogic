import PhysicsLogic.Papers.Raychaudhuri1955
import PhysicsLogic.Papers.Raychaudhuri1955.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Raychaudhuri 1955

Every source-map atom has paper-local proposition-valued semantics. Separate
route certificates preserve the general expansion equation, time-scale
comparison, finite-past focusing, static classification, local spatial
isotropy, and the paper's qualified cosmological scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Raychaudhuri1955

open PhysicsLogic.Logic

structure SemanticContext (T : RaychaudhuriTypes) where
  framework : CosmologyFramework T

namespace SemanticContext

variable {T : RaychaudhuriTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .generalCongruenceSetup =>
      context.framework.GeneralCongruenceSetup
  | .generalExpansionEquationCalculation =>
      context.framework.GeneralExpansionEquationCalculation
  | .sourceTermInterpretation =>
      context.framework.SourceTermInterpretation
  | .generalEvolutionScope =>
      context.framework.GeneralEvolutionScope
  | .establishedExpansionDynamics =>
      context.framework.EstablishedExpansionDynamics
  | .nonspinningComparisonSetup =>
      context.framework.NonspinningComparisonSetup
  | .timeScaleComparisonCalculation =>
      context.framework.TimeScaleComparisonCalculation
  | .nonspinningTimeScaleSourceFormula =>
      context.framework.NonspinningTimeScaleSourceFormulaAt
  | .maximalTimeScaleInterpretation =>
      context.framework.MaximalTimeScaleInterpretation
  | .nonspinningTimeScaleResult =>
      context.framework.EstablishedNonspinningTimeScaleComparison
  | .lambdaFreedomSetup =>
      context.framework.LambdaFreedomSetup
  | .lambdaFreedomCalculation =>
      context.framework.LambdaFreedomCalculation
  | .lambdaFreedomInterpretation =>
      context.framework.LambdaFreedomInterpretation
  | .lambdaFreedomAssessment =>
      context.framework.EstablishedLambdaFreedomAssessment
  | .zeroLambdaNonspinningSetup =>
      context.framework.ZeroLambdaNonspinningFocusingSetup
  | .nonpositiveEvolutionCalculation =>
      context.framework.NonpositiveEvolutionCalculation
  | .finitePastVolumeCollapseCalculation =>
      context.framework.FinitePastVolumeCollapseCalculation
  | .volumeCollapseFocusingInterpretation =>
      context.framework.VolumeCollapseFocusingInterpretation
  | .initialSingularityInterpretation =>
      context.framework.InitialSingularityInterpretation
  | .finitePastVolumeSingularity =>
      context.framework.EstablishedFinitePastVolumeSingularity
  | .sharedCongruenceFocusing =>
      context.framework.toCongruenceFocusingContext
        |>.EstablishedCongruenceFocusingAt
          context.framework.sharedFocusingModel
  | .staticNonspinningSetup =>
      context.framework.StaticNonspinningSetup
  | .staticBalanceCalculation =>
      context.framework.StaticBalanceCalculation
  | .globalStaticClassification =>
      context.framework.GlobalStaticClassification
  | .staticAssessment =>
      context.framework.EstablishedStaticAssessment
  | .isotropicExpansionSetup =>
      context.framework.IsotropicExpansionSetup
  | .spatialCurvatureCalculation =>
      context.framework.SpatialCurvatureCalculation
  | .spatialIsotropyInterpretation =>
      context.framework.SpatialIsotropyInterpretation
  | .localSpatialIsotropy =>
      context.framework.EstablishedLocalSpatialIsotropy
  | .paperScope =>
      context.framework.ScopedCosmologicalAssessment
  | .completePaperResult =>
      context.framework.CompletePaperResult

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

theorem expansion_dynamics_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.GeneralCongruenceSetup)
    (calculation :
      context.framework.GeneralExpansionEquationCalculation)
    (interpretation : context.framework.SourceTermInterpretation)
    (scope : context.framework.GeneralEvolutionScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .expansionDynamics := by
  have setupClaim :=
    atomClaim context .generalSetup .generalCongruenceSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .expansionEquation
      .generalExpansionEquationCalculation (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .sourceTerms .sourceTermInterpretation
      (by rfl) interpretation
  have scopeClaim :=
    atomClaim context .evolutionScope .generalEvolutionScope
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom expansionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGeneralSetup, .supplyExpansionEquation,
        .interpretSourceTerms, .stateGeneralEvolutionScope,
        .deriveExpansionDynamics]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGeneralSetup
        .generalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyExpansionEquation
        .expansionEquation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .interpretSourceTerms
        .sourceTerms (by decide) interpretationClaim
    · exact certifyPremiseFreeStep context .stateGeneralEvolutionScope
        .evolutionScope (by decide) scopeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveExpansionDynamics
          [.generalSetup, .expansionEquation, .sourceTerms,
            .evolutionScope]
          .expansionResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .generalSetup
          .generalCongruenceSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .expansionEquation
          .generalExpansionEquationCalculation (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremiseIn context premises .sourceTerms
          .sourceTermInterpretation (by simp) (by rfl)
      have selectedScope :=
        atomOfPremiseIn context premises .evolutionScope
          .generalEvolutionScope (by simp) (by rfl)
      exact atomClaim context .expansionResult
        .establishedExpansionDynamics (by rfl)
          (context.framework
            |>.field_equations_yield_general_local_expansion_dynamics
              selectedSetup selectedCalculation selectedInterpretation
                selectedScope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds expansionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .expansionDynamics expansionRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem nonspinning_time_scale_route_is_semantically_realized
    (context : SemanticContext T)
    (expansionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .expansionDynamics)
    (rotation :
      context.framework.rotationVanishingAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (states :
      context.framework.statesShareAssignedDensityAndExpansionAt
        context.framework.assignedState context.framework.comparisonState
          context.framework.selectedMatter
            context.framework.matterCongruence
              context.framework.selectedRegime)
    (ratio :
      context.framework.assignedVolumeRatioBetweenAt
        context.framework.assignedState context.framework.comparisonState
          context.framework.localVolumeProfile
            context.framework.selectedRegime)
    (noZero :
      context.framework.noIntermediateVolumeZeroAt
        context.framework.localVolumeProfile context.framework.assignedState
          context.framework.comparisonState
            context.framework.selectedRegime)
    (isotropic :
      context.framework.profileIsLocallyIsotropicAt
        context.framework.isotropicComparisonProfile
          context.framework.matterCongruence
            context.framework.selectedRegime)
    (calculation : context.framework.TimeScaleComparisonCalculation)
    (interpretation : context.framework.MaximalTimeScaleInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonspinningTimeScale := by
  have setup : context.framework.NonspinningComparisonSetup :=
    ⟨rotation, states, ratio, noZero, isotropic⟩
  have setupClaim :=
    atomClaim context .comparisonSetup .nonspinningComparisonSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .timeScaleCalculation
      .timeScaleComparisonCalculation (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .maximalInterpretation
      .maximalTimeScaleInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom comparisonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateComparisonSetup, .supplyTimeScaleCalculation,
        .retainTimeScaleSourceFormula, .interpretMaximalTimeScale,
        .deriveComparisonResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateComparisonSetup
        .comparisonSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyTimeScaleCalculation
        .timeScaleCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainTimeScaleSourceFormula
          [.expansionResult, .comparisonSetup, .timeScaleCalculation]
          .timeScaleSourceFormula (by decide) (by decide)
      intro premises
      have expansion :=
        atomOfPremiseIn context premises .expansionResult
          .establishedExpansionDynamics (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .comparisonSetup
          .nonspinningComparisonSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .timeScaleCalculation
          .timeScaleComparisonCalculation (by simp) (by rfl)
      exact atomClaim context .timeScaleSourceFormula
        .nonspinningTimeScaleSourceFormula (by rfl)
          (context.framework
            |>.nonspinning_time_scale_calculation_retains_equations_thirteen_through_sixteen
              expansion selectedSetup selectedCalculation)
    · exact certifyPremiseFreeStep context .interpretMaximalTimeScale
        .maximalInterpretation (by decide) interpretationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveComparisonResult
          [.expansionResult, .comparisonSetup, .timeScaleCalculation,
            .maximalInterpretation]
          .comparisonResult (by decide) (by decide)
      intro premises
      have expansion :=
        atomOfPremiseIn context premises .expansionResult
          .establishedExpansionDynamics (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .comparisonSetup
          .nonspinningComparisonSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .timeScaleCalculation
          .timeScaleComparisonCalculation (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremiseIn context premises .maximalInterpretation
          .maximalTimeScaleInterpretation (by simp) (by rfl)
      exact atomClaim context .comparisonResult .nonspinningTimeScaleResult
        (by rfl)
          (context.framework
            |>.nonspinning_anisotropy_cannot_lengthen_the_time_scale
              expansion selectedSetup selectedCalculation
                selectedInterpretation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds comparisonRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.expansionDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact expansionCertificate
  exact
    certifyRoute context .nonspinningTimeScale comparisonRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem nonspinning_time_scale_route_exposes_source_formula
    (context : SemanticContext T)
    (expansion : context.framework.EstablishedExpansionDynamics)
    (setup : context.framework.NonspinningComparisonSetup)
    (calculation : context.framework.TimeScaleComparisonCalculation) :
    context.interpretAtom .nonspinningTimeScaleSourceFormula :=
  context.framework
    |>.nonspinning_time_scale_calculation_retains_equations_thirteen_through_sixteen
      expansion setup calculation

theorem lambda_freedom_route_is_semantically_realized
    (context : SemanticContext T)
    (expansionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .expansionDynamics)
    (comparisonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonspinningTimeScale)
    (isotropicBound :
      context.framework.isotropicSecondOrderDataBoundLambdaAt
        context.framework.einsteinEquations
          context.framework.cosmologicalDescription
            context.framework.selectedRegime)
    (additionalParameters :
      context.framework.anisotropicDescriptionIntroducesAdditionalParametersAt
        context.framework.cosmologicalDescription
          context.framework.selectedRegime)
    (calculation : context.framework.LambdaFreedomCalculation)
    (interpretation : context.framework.LambdaFreedomInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lambdaFreedomAssessment := by
  have setup : context.framework.LambdaFreedomSetup :=
    ⟨isotropicBound, additionalParameters⟩
  have setupClaim :=
    atomClaim context .lambdaSetup .lambdaFreedomSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .lambdaCalculation .lambdaFreedomCalculation
      (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .lambdaInterpretation .lambdaFreedomInterpretation
      (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom lambdaRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLambdaFreedomSetup, .supplyLambdaFreedomCalculation,
        .supplyLambdaFreedomInterpretation,
        .deriveLambdaFreedomAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLambdaFreedomSetup
        .lambdaSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyLambdaFreedomCalculation
        .lambdaCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context
        .supplyLambdaFreedomInterpretation .lambdaInterpretation
          (by decide) interpretationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLambdaFreedomAssessment
          [.comparisonResult, .lambdaSetup, .lambdaCalculation,
            .lambdaInterpretation]
          .lambdaResult (by decide) (by decide)
      intro premises
      have comparison :=
        atomOfPremiseIn context premises .comparisonResult
          .nonspinningTimeScaleResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .lambdaSetup
          .lambdaFreedomSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .lambdaCalculation
          .lambdaFreedomCalculation (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremiseIn context premises .lambdaInterpretation
          .lambdaFreedomInterpretation (by simp) (by rfl)
      exact atomClaim context .lambdaResult .lambdaFreedomAssessment
        (by rfl)
          (context.framework
            |>.anisotropic_longer_time_scales_come_from_lambda_freedom
              comparison selectedSetup selectedCalculation
                selectedInterpretation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds lambdaRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.nonspinningTimeScale, .expansionDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact comparisonCertificate
    · exact expansionCertificate
  exact
    certifyRoute context .lambdaFreedomAssessment lambdaRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem zero_lambda_focusing_route_is_semantically_realized
    (context : SemanticContext T)
    (expansionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .expansionDynamics)
    (selectedSection :
      context.framework.sectionOfCongruenceAt
        context.framework.localSpatialSection
          context.framework.matterCongruence
            context.framework.presentParameter
              context.framework.selectedRegime)
    (represented :
      context.framework.profileRepresentsLocalSpatialVolumeAt
        context.framework.localVolumeProfile
          context.framework.localSpatialSection
            context.framework.matterCongruence
              context.framework.presentParameter
                context.framework.selectedRegime)
    (positive :
      context.framework.profilePositiveAt
        context.framework.localVolumeProfile
          context.framework.presentParameter
            context.framework.selectedRegime)
    (rotation :
      context.framework.rotationVanishingAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (zeroLambda :
      context.framework.cosmologicalConstantVanishingAt
        context.framework.einsteinEquations
          context.framework.selectedRegime)
    (density :
      context.framework.densityNonnegativeAt
        context.framework.selectedMatter context.framework.selectedSpacetime
          context.framework.selectedRegime)
    (anisotropy :
      context.framework.anisotropyNonnegativeAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (contraction :
      context.framework.initiallyContractingTowardAt
        context.framework.localVolumeProfile
          context.framework.matterCongruence
            context.framework.pastDirection
              context.framework.presentParameter
                context.framework.selectedRegime)
    (evolution : context.framework.NonpositiveEvolutionCalculation)
    (collapse : context.framework.FinitePastVolumeCollapseCalculation)
    (focusingInterpretation :
      context.framework.VolumeCollapseFocusingInterpretation)
    (singularityInterpretation :
      context.framework.InitialSingularityInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .zeroLambdaFocusing := by
  have transverse : context.framework.TransverseVolumeSetup :=
    ⟨selectedSection, represented, positive⟩
  have setup : context.framework.ZeroLambdaNonspinningFocusingSetup :=
    ⟨transverse, rotation, zeroLambda, density, anisotropy, contraction⟩
  have setupClaim :=
    atomClaim context .focusingSetup .zeroLambdaNonspinningSetup
      (by rfl) setup
  have evolutionClaim :=
    atomClaim context .nonpositiveEvolution
      .nonpositiveEvolutionCalculation (by rfl) evolution
  have collapseClaim :=
    atomClaim context .finitePastCollapse
      .finitePastVolumeCollapseCalculation (by rfl) collapse
  have focusingClaim :=
    atomClaim context .focusingInterpretation
      .volumeCollapseFocusingInterpretation
        (by rfl) focusingInterpretation
  have singularityClaim :=
    atomClaim context .singularityInterpretation
      .initialSingularityInterpretation
        (by rfl) singularityInterpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom focusingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFocusingSetup, .supplyNonpositiveEvolution,
        .supplyFinitePastCollapse, .interpretVolumeCollapse,
        .interpretInitialSingularity, .deriveFinitePastSingularity,
        .realizeSharedFocusing]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFocusingSetup
        .focusingSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyNonpositiveEvolution
        .nonpositiveEvolution (by decide) evolutionClaim
    · exact certifyPremiseFreeStep context .supplyFinitePastCollapse
        .finitePastCollapse (by decide) collapseClaim
    · exact certifyPremiseFreeStep context .interpretVolumeCollapse
        .focusingInterpretation (by decide) focusingClaim
    · exact certifyPremiseFreeStep context .interpretInitialSingularity
        .singularityInterpretation (by decide) singularityClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveFinitePastSingularity
          [.expansionResult, .focusingSetup, .nonpositiveEvolution,
            .finitePastCollapse, .focusingInterpretation,
            .singularityInterpretation]
          .focusingResult (by decide) (by decide)
      intro premises
      have expansion :=
        atomOfPremiseIn context premises .expansionResult
          .establishedExpansionDynamics (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .focusingSetup
          .zeroLambdaNonspinningSetup (by simp) (by rfl)
      have selectedEvolution :=
        atomOfPremiseIn context premises .nonpositiveEvolution
          .nonpositiveEvolutionCalculation (by simp) (by rfl)
      have selectedCollapse :=
        atomOfPremiseIn context premises .finitePastCollapse
          .finitePastVolumeCollapseCalculation (by simp) (by rfl)
      have selectedFocusing :=
        atomOfPremiseIn context premises .focusingInterpretation
          .volumeCollapseFocusingInterpretation (by simp) (by rfl)
      have selectedSingularity :=
        atomOfPremiseIn context premises .singularityInterpretation
          .initialSingularityInterpretation (by simp) (by rfl)
      exact atomClaim context .focusingResult .finitePastVolumeSingularity
        (by rfl)
          (context.framework
            |>.zero_lambda_nonspinning_expansion_reaches_finite_past_zero
              expansion selectedSetup selectedEvolution selectedCollapse
                selectedFocusing selectedSingularity)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .realizeSharedFocusing
          [.focusingResult] .sharedFocusingResult
          (by decide) (by decide)
      intro premises
      have result :=
        atomOfPremiseIn context premises .focusingResult
          .finitePastVolumeSingularity (by simp) (by rfl)
      exact atomClaim context .sharedFocusingResult
        .sharedCongruenceFocusing (by rfl)
          (context.framework
            |>.finite_past_singularity_realizes_shared_congruence_focusing
              result)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds focusingRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.expansionDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact expansionCertificate
  exact
    certifyRoute context .zeroLambdaFocusing focusingRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem static_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (expansionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .expansionDynamics)
    (rotation :
      context.framework.rotationVanishingAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (locallyStatic :
      context.framework.locallyStaticAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (balance : context.framework.StaticBalanceCalculation)
    (classification : context.framework.GlobalStaticClassification) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .staticAssessment := by
  have setup : context.framework.StaticNonspinningSetup :=
    ⟨rotation, locallyStatic⟩
  have setupClaim :=
    atomClaim context .staticSetup .staticNonspinningSetup
      (by rfl) setup
  have balanceClaim :=
    atomClaim context .staticBalance .staticBalanceCalculation
      (by rfl) balance
  have classificationClaim :=
    atomClaim context .staticClassification .globalStaticClassification
      (by rfl) classification
  have stepsSound :
      argument.StepsSound context.interpretAtom staticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStaticSetup, .supplyStaticBalance,
        .supplyGlobalClassification, .deriveStaticAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateStaticSetup
        .staticSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyStaticBalance
        .staticBalance (by decide) balanceClaim
    · exact certifyPremiseFreeStep context .supplyGlobalClassification
        .staticClassification (by decide) classificationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveStaticAssessment
          [.expansionResult, .staticSetup, .staticBalance,
            .staticClassification]
          .staticResult (by decide) (by decide)
      intro premises
      have expansion :=
        atomOfPremiseIn context premises .expansionResult
          .establishedExpansionDynamics (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .staticSetup
          .staticNonspinningSetup (by simp) (by rfl)
      have selectedBalance :=
        atomOfPremiseIn context premises .staticBalance
          .staticBalanceCalculation (by simp) (by rfl)
      have selectedClassification :=
        atomOfPremiseIn context premises .staticClassification
          .globalStaticClassification (by simp) (by rfl)
      exact atomClaim context .staticResult .staticAssessment
        (by rfl)
          (context.framework
            |>.nonspinning_static_behavior_requires_density_lambda_balance
              expansion selectedSetup selectedBalance
                selectedClassification)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds staticRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.expansionDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact expansionCertificate
  exact
    certifyRoute context .staticAssessment staticRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem local_spatial_isotropy_route_is_semantically_realized
    (context : SemanticContext T)
    (expansionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .expansionDynamics)
    (rotation :
      context.framework.rotationVanishingAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (isotropicExpansion :
      context.framework.locallyIsotropicExpansionAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (calculation : context.framework.SpatialCurvatureCalculation)
    (interpretation : context.framework.SpatialIsotropyInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localSpatialIsotropy := by
  have setup : context.framework.IsotropicExpansionSetup :=
    ⟨rotation, isotropicExpansion⟩
  have setupClaim :=
    atomClaim context .isotropySetup .isotropicExpansionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .spatialCurvature .spatialCurvatureCalculation
      (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .spatialInterpretation
      .spatialIsotropyInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom isotropyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateIsotropicExpansion, .supplySpatialCurvature,
        .interpretSpatialIsotropy, .deriveLocalSpatialIsotropy]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateIsotropicExpansion
        .isotropySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySpatialCurvature
        .spatialCurvature (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .interpretSpatialIsotropy
        .spatialInterpretation (by decide) interpretationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLocalSpatialIsotropy
          [.expansionResult, .isotropySetup, .spatialCurvature,
            .spatialInterpretation]
          .isotropyResult (by decide) (by decide)
      intro premises
      have expansion :=
        atomOfPremiseIn context premises .expansionResult
          .establishedExpansionDynamics (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .isotropySetup
          .isotropicExpansionSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .spatialCurvature
          .spatialCurvatureCalculation (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremiseIn context premises .spatialInterpretation
          .spatialIsotropyInterpretation (by simp) (by rfl)
      exact atomClaim context .isotropyResult .localSpatialIsotropy
        (by rfl)
          (context.framework
            |>.isotropic_expansion_without_rotation_yields_local_spatial_isotropy
              expansion selectedSetup selectedCalculation
                selectedInterpretation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds isotropyRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.expansionDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact expansionCertificate
  exact
    certifyRoute context .localSpatialIsotropy isotropyRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.ScopedCosmologicalAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have scopeClaim :=
    atomClaim context .scope .paperScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.statePaperScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .statePaperScope
      .scope (by decide) scopeClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .scope scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_result_route_is_semantically_realized
    (context : SemanticContext T)
    (expansionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .expansionDynamics)
    (comparisonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonspinningTimeScale)
    (lambdaCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lambdaFreedomAssessment)
    (focusingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .zeroLambdaFocusing)
    (staticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .staticAssessment)
    (isotropyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localSpatialIsotropy)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply PaperArgument.stepSound_of_rule_lookup
      argument context.interpretAtom .assembleCompleteResult
        [.expansionResult, .comparisonResult, .lambdaResult,
          .focusingResult, .staticResult, .isotropyResult, .scope]
        .completeResult (by decide) (by decide)
    intro premises
    have expansion :=
      atomOfPremiseIn context premises .expansionResult
        .establishedExpansionDynamics (by simp) (by rfl)
    have comparison :=
      atomOfPremiseIn context premises .comparisonResult
        .nonspinningTimeScaleResult (by simp) (by rfl)
    have lambdaAssessment :=
      atomOfPremiseIn context premises .lambdaResult
        .lambdaFreedomAssessment (by simp) (by rfl)
    have focusing :=
      atomOfPremiseIn context premises .focusingResult
        .finitePastVolumeSingularity (by simp) (by rfl)
    have staticAssessment :=
      atomOfPremiseIn context premises .staticResult
        .staticAssessment (by simp) (by rfl)
    have spatialIsotropy :=
      atomOfPremiseIn context premises .isotropyResult
        .localSpatialIsotropy (by simp) (by rfl)
    have scope :=
      atomOfPremiseIn context premises .scope
        .paperScope (by simp) (by rfl)
    exact atomClaim context .completeResult .completePaperResult
      (by rfl)
        (context.framework
          |>.complete_raychaudhuri_logic_from_independent_routes
            expansion comparison lambdaAssessment focusing staticAssessment
              spatialIsotropy scope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.expansionDynamics, .nonspinningTimeScale,
        .lambdaFreedomAssessment, .zeroLambdaFocusing, .staticAssessment,
        .localSpatialIsotropy, .scope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact expansionCertificate
    · exact comparisonCertificate
    · exact lambdaCertificate
    · exact focusingCertificate
    · exact staticCertificate
    · exact isotropyCertificate
    · exact scopeCertificate
  exact
    certifyRoute context .completeResult completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

/-- Raw paper-local inputs construct every Raychaudhuri route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (generalSetup : context.framework.GeneralCongruenceSetup)
    (expansionCalculation :
      context.framework.GeneralExpansionEquationCalculation)
    (sourceInterpretation : context.framework.SourceTermInterpretation)
    (evolutionScope : context.framework.GeneralEvolutionScope)
    (comparisonRotation :
      context.framework.rotationVanishingAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (comparisonStates :
      context.framework.statesShareAssignedDensityAndExpansionAt
        context.framework.assignedState context.framework.comparisonState
          context.framework.selectedMatter
            context.framework.matterCongruence
              context.framework.selectedRegime)
    (comparisonRatio :
      context.framework.assignedVolumeRatioBetweenAt
        context.framework.assignedState context.framework.comparisonState
          context.framework.localVolumeProfile
            context.framework.selectedRegime)
    (comparisonNoZero :
      context.framework.noIntermediateVolumeZeroAt
        context.framework.localVolumeProfile context.framework.assignedState
          context.framework.comparisonState
            context.framework.selectedRegime)
    (comparisonIsotropic :
      context.framework.profileIsLocallyIsotropicAt
        context.framework.isotropicComparisonProfile
          context.framework.matterCongruence
            context.framework.selectedRegime)
    (timeScaleCalculation : context.framework.TimeScaleComparisonCalculation)
    (maximalInterpretation : context.framework.MaximalTimeScaleInterpretation)
    (lambdaIsotropicBound :
      context.framework.isotropicSecondOrderDataBoundLambdaAt
        context.framework.einsteinEquations
          context.framework.cosmologicalDescription
            context.framework.selectedRegime)
    (lambdaAdditionalParameters :
      context.framework.anisotropicDescriptionIntroducesAdditionalParametersAt
        context.framework.cosmologicalDescription
          context.framework.selectedRegime)
    (lambdaCalculation : context.framework.LambdaFreedomCalculation)
    (lambdaInterpretation : context.framework.LambdaFreedomInterpretation)
    (focusingSection :
      context.framework.sectionOfCongruenceAt
        context.framework.localSpatialSection
          context.framework.matterCongruence
            context.framework.presentParameter
              context.framework.selectedRegime)
    (focusingRepresentation :
      context.framework.profileRepresentsLocalSpatialVolumeAt
        context.framework.localVolumeProfile
          context.framework.localSpatialSection
            context.framework.matterCongruence
              context.framework.presentParameter
                context.framework.selectedRegime)
    (focusingPositive :
      context.framework.profilePositiveAt
        context.framework.localVolumeProfile
          context.framework.presentParameter
            context.framework.selectedRegime)
    (focusingRotation :
      context.framework.rotationVanishingAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (zeroLambda :
      context.framework.cosmologicalConstantVanishingAt
        context.framework.einsteinEquations
          context.framework.selectedRegime)
    (density :
      context.framework.densityNonnegativeAt
        context.framework.selectedMatter context.framework.selectedSpacetime
          context.framework.selectedRegime)
    (anisotropy :
      context.framework.anisotropyNonnegativeAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (contraction :
      context.framework.initiallyContractingTowardAt
        context.framework.localVolumeProfile
          context.framework.matterCongruence
            context.framework.pastDirection
              context.framework.presentParameter
                context.framework.selectedRegime)
    (nonpositiveEvolution : context.framework.NonpositiveEvolutionCalculation)
    (finitePastCollapse :
      context.framework.FinitePastVolumeCollapseCalculation)
    (focusingInterpretation :
      context.framework.VolumeCollapseFocusingInterpretation)
    (singularityInterpretation :
      context.framework.InitialSingularityInterpretation)
    (staticRotation :
      context.framework.rotationVanishingAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (locallyStatic :
      context.framework.locallyStaticAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (staticBalance : context.framework.StaticBalanceCalculation)
    (staticClassification : context.framework.GlobalStaticClassification)
    (isotropyRotation :
      context.framework.rotationVanishingAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (isotropicExpansion :
      context.framework.locallyIsotropicExpansionAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (spatialCalculation : context.framework.SpatialCurvatureCalculation)
    (spatialInterpretation : context.framework.SpatialIsotropyInterpretation)
    (paperScope : context.framework.ScopedCosmologicalAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have expansion :=
    expansion_dynamics_route_is_semantically_realized context generalSetup
      expansionCalculation sourceInterpretation evolutionScope
  have comparison :=
    nonspinning_time_scale_route_is_semantically_realized context expansion
      comparisonRotation comparisonStates comparisonRatio comparisonNoZero
        comparisonIsotropic timeScaleCalculation maximalInterpretation
  have lambdaAssessment :=
    lambda_freedom_route_is_semantically_realized context expansion
      comparison lambdaIsotropicBound lambdaAdditionalParameters
        lambdaCalculation lambdaInterpretation
  have focusing :=
    zero_lambda_focusing_route_is_semantically_realized context expansion
      focusingSection focusingRepresentation focusingPositive
        focusingRotation zeroLambda density anisotropy contraction
          nonpositiveEvolution finitePastCollapse focusingInterpretation
            singularityInterpretation
  have staticAssessment :=
    static_assessment_route_is_semantically_realized context expansion
      staticRotation locallyStatic staticBalance staticClassification
  have spatialIsotropy :=
    local_spatial_isotropy_route_is_semantically_realized context expansion
      isotropyRotation isotropicExpansion spatialCalculation
        spatialInterpretation
  have scope := scope_route_is_semantically_realized context paperScope
  have complete :=
    complete_result_route_is_semantically_realized context expansion
      comparison lambdaAssessment focusing staticAssessment spatialIsotropy
        scope
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact expansion
  · exact comparison
  · exact lambdaAssessment
  · exact focusing
  · exact staticAssessment
  · exact spatialIsotropy
  · exact scope
  · exact complete

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (generalSetup : context.framework.GeneralCongruenceSetup)
    (expansionCalculation :
      context.framework.GeneralExpansionEquationCalculation)
    (sourceInterpretation : context.framework.SourceTermInterpretation)
    (evolutionScope : context.framework.GeneralEvolutionScope)
    (comparisonRotation :
      context.framework.rotationVanishingAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (comparisonStates :
      context.framework.statesShareAssignedDensityAndExpansionAt
        context.framework.assignedState context.framework.comparisonState
          context.framework.selectedMatter
            context.framework.matterCongruence
              context.framework.selectedRegime)
    (comparisonRatio :
      context.framework.assignedVolumeRatioBetweenAt
        context.framework.assignedState context.framework.comparisonState
          context.framework.localVolumeProfile
            context.framework.selectedRegime)
    (comparisonNoZero :
      context.framework.noIntermediateVolumeZeroAt
        context.framework.localVolumeProfile context.framework.assignedState
          context.framework.comparisonState
            context.framework.selectedRegime)
    (comparisonIsotropic :
      context.framework.profileIsLocallyIsotropicAt
        context.framework.isotropicComparisonProfile
          context.framework.matterCongruence
            context.framework.selectedRegime)
    (timeScaleCalculation : context.framework.TimeScaleComparisonCalculation)
    (maximalInterpretation : context.framework.MaximalTimeScaleInterpretation)
    (lambdaIsotropicBound :
      context.framework.isotropicSecondOrderDataBoundLambdaAt
        context.framework.einsteinEquations
          context.framework.cosmologicalDescription
            context.framework.selectedRegime)
    (lambdaAdditionalParameters :
      context.framework.anisotropicDescriptionIntroducesAdditionalParametersAt
        context.framework.cosmologicalDescription
          context.framework.selectedRegime)
    (lambdaCalculation : context.framework.LambdaFreedomCalculation)
    (lambdaInterpretation : context.framework.LambdaFreedomInterpretation)
    (focusingSection :
      context.framework.sectionOfCongruenceAt
        context.framework.localSpatialSection
          context.framework.matterCongruence
            context.framework.presentParameter
              context.framework.selectedRegime)
    (focusingRepresentation :
      context.framework.profileRepresentsLocalSpatialVolumeAt
        context.framework.localVolumeProfile
          context.framework.localSpatialSection
            context.framework.matterCongruence
              context.framework.presentParameter
                context.framework.selectedRegime)
    (focusingPositive :
      context.framework.profilePositiveAt
        context.framework.localVolumeProfile
          context.framework.presentParameter
            context.framework.selectedRegime)
    (focusingRotation :
      context.framework.rotationVanishingAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (zeroLambda :
      context.framework.cosmologicalConstantVanishingAt
        context.framework.einsteinEquations
          context.framework.selectedRegime)
    (density :
      context.framework.densityNonnegativeAt
        context.framework.selectedMatter context.framework.selectedSpacetime
          context.framework.selectedRegime)
    (anisotropy :
      context.framework.anisotropyNonnegativeAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (contraction :
      context.framework.initiallyContractingTowardAt
        context.framework.localVolumeProfile
          context.framework.matterCongruence
            context.framework.pastDirection
              context.framework.presentParameter
                context.framework.selectedRegime)
    (nonpositiveEvolution : context.framework.NonpositiveEvolutionCalculation)
    (finitePastCollapse :
      context.framework.FinitePastVolumeCollapseCalculation)
    (focusingInterpretation :
      context.framework.VolumeCollapseFocusingInterpretation)
    (singularityInterpretation :
      context.framework.InitialSingularityInterpretation)
    (staticRotation :
      context.framework.rotationVanishingAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (locallyStatic :
      context.framework.locallyStaticAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (staticBalance : context.framework.StaticBalanceCalculation)
    (staticClassification : context.framework.GlobalStaticClassification)
    (isotropyRotation :
      context.framework.rotationVanishingAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (isotropicExpansion :
      context.framework.locallyIsotropicExpansionAt
        context.framework.matterCongruence
          context.framework.selectedSpacetime
            context.framework.selectedRegime)
    (spatialCalculation : context.framework.SpatialCurvatureCalculation)
    (spatialInterpretation : context.framework.SpatialIsotropyInterpretation)
    (paperScope : context.framework.ScopedCosmologicalAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context generalSetup
      expansionCalculation sourceInterpretation evolutionScope
        comparisonRotation comparisonStates comparisonRatio comparisonNoZero
          comparisonIsotropic timeScaleCalculation maximalInterpretation
            lambdaIsotropicBound lambdaAdditionalParameters lambdaCalculation
              lambdaInterpretation focusingSection focusingRepresentation
                focusingPositive focusingRotation zeroLambda density
                  anisotropy contraction nonpositiveEvolution
                    finitePastCollapse focusingInterpretation
                      singularityInterpretation staticRotation locallyStatic
                        staticBalance staticClassification isotropyRotation
                          isotropicExpansion spatialCalculation
                            spatialInterpretation paperScope
  intro routeId
  cases routeId with
  | expansionDynamics =>
      exact routesCertified .expansionDynamics (by native_decide)
  | nonspinningTimeScale =>
      exact routesCertified .nonspinningTimeScale (by native_decide)
  | lambdaFreedomAssessment =>
      exact routesCertified .lambdaFreedomAssessment (by native_decide)
  | zeroLambdaFocusing =>
      exact routesCertified .zeroLambdaFocusing (by native_decide)
  | staticAssessment =>
      exact routesCertified .staticAssessment (by native_decide)
  | localSpatialIsotropy =>
      exact routesCertified .localSpatialIsotropy (by native_decide)
  | scope =>
      exact routesCertified .scope (by native_decide)
  | completeResult =>
      exact routesCertified .completeResult (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.Raychaudhuri1955
