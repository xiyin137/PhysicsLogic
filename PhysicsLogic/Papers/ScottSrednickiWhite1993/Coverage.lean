import PhysicsLogic.Papers.ScottSrednickiWhite1993
import PhysicsLogic.Papers.ScottSrednickiWhite1993.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Scott-Srednicki-White 1993

Every source-map atom is interpreted in paper-local CMB semantics. All six
routes are certified from explicit physical assumptions, calculations,
controlled approximations, and qualified interpretations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ScottSrednickiWhite1993

open PhysicsLogic.Framework
open PhysicsLogic.Logic

universe u

structure SemanticContext (T : CMBTypes) where
  framework : SampleVarianceFramework T

namespace SemanticContext

variable {T : CMBTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .singleRealizationSetup =>
      context.framework.SingleRealizationSetup
  | .ensembleRealizationDistinction =>
      context.framework.theoryPredictsDistributionFor
          context.framework.selectedModel context.framework.selectedExperiment
            (context.framework.ensemblePrediction
              context.framework.selectedModel context.framework.selectedPatch) ∧
        context.framework.theoryDoesNotPredictRealizedValueFor
          context.framework.selectedModel context.framework.selectedExperiment
            (context.framework.estimateOn
              context.framework.observedSky context.framework.selectedPatch)
  | .gaussianAssumption =>
      context.framework.gaussianPrimordialFluctuations
        context.framework.selectedModel
  | .gaussianMomentCalculation =>
      context.framework.GaussianMomentCalculation
  | .measurementPrecisionIndependence =>
      context.framework.sampleVarianceIndependentOfMeasurementPrecisionIn
        context.framework.selectedExperiment context.framework.selectedPatch
  | .sampleVarianceConclusion =>
      context.framework.SampleVarianceConclusion
  | .sharedSamplingVariance =>
      context.framework.toPowerSpectrumSamplingVarianceContext
        |>.EstablishedSamplingVarianceAt
          context.framework.samplingVarianceModel
  | .noExactEnsembleRecovery =>
      ¬(context.framework.samplingVarianceModel.toEnsembleSamplingContext
        |>.RecoversEnsembleTargetFromEveryRealization
          context.framework.selectedModel context.framework.selectedPatch)
  | .finiteAreaModelConditions =>
      context.framework.FiniteAreaModelConditions
  | .finiteAreaSetup =>
      context.framework.FiniteAreaScalingSetup
  | .finiteAreaCalculation =>
      context.framework.FiniteAreaScalingCalculation
  | .inverseAreaEnhancement =>
      context.framework.FiniteAreaScalingConclusion
  | .independentPatchSetup =>
      context.framework.IndependentPatchSetup
  | .independentPatchCalculation =>
      context.framework.IndependentPatchCalculation
  | .patchCoverageRequirement =>
      context.framework.patchCountScalingCalculatedIn
          context.framework.selectedExperiment
            context.framework.selectedMultipole ∧
        context.framework.coverageAtLeastMultipolePatchCountRequiredIn
          context.framework.selectedExperiment
            context.framework.selectedMultipole
  | .linearScanSetup =>
      context.framework.LinearScanSetup
  | .linearScanCalculation =>
      context.framework.LinearScanCalculation
  | .experimentUncertainty =>
      context.framework.ExperimentUncertaintyConclusion
  | .interpretationAssessment =>
      context.framework.InterpretationAssessment
  | .qualifiedPaperConclusion =>
      context.framework.QualifiedPaperConclusion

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

/--
The sample-variance source atom retains the author-TeX equations-(3)-(6)
formula package beside the generic unbiased/positive/skewed conclusion.
-/
theorem sample_variance_atom_retains_equations_three_through_six
    (context : SemanticContext T)
    (result : context.interpretAtom .sampleVarianceConclusion) :
    context.framework.EquationsThreeThroughSixGaussianMomentFormulaAt := by
  change context.framework.SampleVarianceConclusion at result
  exact
    context.framework
      |>.sample_variance_conclusion_retains_equations_three_through_six
        result

theorem finite_area_atom_retains_equations_seven_through_nine
    (context : SemanticContext T)
    (result : context.interpretAtom .inverseAreaEnhancement) :
    context.framework.SelectedCircularVarianceFormulaAt := by
  exact
    context.framework
      |>.finite_area_result_retains_printed_equations_seven_through_nine result

theorem experiment_uncertainty_atom_retains_equation_ten_and_inputs
    (context : SemanticContext T)
    (result : context.interpretAtom .experimentUncertainty) :
    context.framework.SelectedHistoricalScanExperimentValuesAt ∧
      context.framework.SelectedMAXLinearScanFormulaAt ∧
        context.framework.SelectedSP91LinearScanFormulaAt := by
  exact
    context.framework
      |>.experiment_uncertainty_retains_equation_ten_and_historical_inputs result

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
      argument.ClaimsHold context.interpretAtom premiseIds →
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
    (stepsSound :
      argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputsAvailable :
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
  · exact outputsAvailable

theorem ensemble_and_realization_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SingleRealizationSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ensembleAndRealization := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        ensembleAndRealizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRealizationSetup, .deriveEnsembleDistinction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateRealizationSetup
        .realizationSetup .singleRealizationSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseAwareStep context .deriveEnsembleDistinction
        [.realizationSetup] .ensembleDistinction
          .ensembleRealizationDistinction
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.single_realization_setup_distinguishes_ensemble_from_realized_value
                  (atomOfPremise context premises .realizationSetup
                    .singleRealizationSetup (by simp) (by rfl))
  exact
    certifyIndependentRoute context .ensembleAndRealization
      ensembleAndRealizationRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem gaussian_moments_route_is_semantically_realized
    (context : SemanticContext T)
    (ensembleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .ensembleAndRealization)
    (gaussian :
      context.framework.gaussianPrimordialFluctuations
        context.framework.selectedModel)
    (calculation : context.framework.GaussianMomentCalculation)
    (precisionIndependence :
      context.framework.sampleVarianceIndependentOfMeasurementPrecisionIn
        context.framework.selectedExperiment
          context.framework.selectedPatch) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gaussianMoments := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        gaussianMomentsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGaussianAssumption, .supplyGaussianMomentCalculation,
        .statePrecisionIndependence, .deriveSampleVariance,
        .realizeSharedSamplingVariance,
        .excludeExactRecovery]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateGaussianAssumption
        .gaussianInput .gaussianAssumption (by decide) (by rfl) gaussian
    · exact certifyPremiseFreeAtomStep context
        .supplyGaussianMomentCalculation .momentCalculation
          .gaussianMomentCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context .statePrecisionIndependence
        .precisionIndependence .measurementPrecisionIndependence
          (by decide) (by rfl) precisionIndependence
    · exact certifyPremiseAwareStep context .deriveSampleVariance
        [.realizationSetup, .gaussianInput, .momentCalculation,
          .precisionIndependence]
          .sampleVariance .sampleVarianceConclusion
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.gaussian_moment_calculation_establishes_sample_variance
                  (atomOfPremise context premises .realizationSetup
                    .singleRealizationSetup (by simp) (by rfl))
                  (atomOfPremise context premises .gaussianInput
                    .gaussianAssumption (by simp) (by rfl))
                  (atomOfPremise context premises .momentCalculation
                    .gaussianMomentCalculation (by simp) (by rfl))
                  (atomOfPremise context premises .precisionIndependence
                    .measurementPrecisionIndependence (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .realizeSharedSamplingVariance
        [.realizationSetup, .gaussianInput, .momentCalculation]
          .sharedVariance .sharedSamplingVariance
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.gaussian_moment_route_realizes_shared_sampling_variance
                  (atomOfPremise context premises .realizationSetup
                    .singleRealizationSetup (by simp) (by rfl))
                  (atomOfPremise context premises .gaussianInput
                    .gaussianAssumption (by simp) (by rfl))
                  (atomOfPremise context premises .momentCalculation
                    .gaussianMomentCalculation (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .excludeExactRecovery
        [.sharedVariance] .noExactRecovery .noExactEnsembleRecovery
          (by decide) (by rfl) fun premises =>
            context.framework.toPowerSpectrumSamplingVarianceContext
              |>.established_sampling_variance_excludes_exact_ensemble_recovery
                (atomOfPremise context premises .sharedVariance
                  .sharedSamplingVariance (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gaussianMomentsRoute) := by
    rw [show routedArgument.routeDependencyIds gaussianMomentsRoute =
      [.ensembleAndRealization] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact ensembleCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .gaussianMoments
        gaussianMomentsRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem finite_area_scaling_route_is_semantically_realized
    (context : SemanticContext T)
    (ensembleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .ensembleAndRealization)
    (gaussianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaussianMoments)
    (conditions : context.framework.FiniteAreaModelConditions)
    (calculation : context.framework.FiniteAreaScalingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteAreaScaling := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        finiteAreaScalingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFiniteAreaConditions, .deriveFiniteAreaSetup,
        .supplyFiniteAreaCalculation,
        .deriveInverseAreaEnhancement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateFiniteAreaConditions
        .areaConditions .finiteAreaModelConditions
          (by decide) (by rfl) conditions
    · exact certifyPremiseAwareStep context .deriveFiniteAreaSetup
        [.sampleVariance, .areaConditions] .areaSetup .finiteAreaSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.sample_variance_and_area_conditions_yield_finite_area_setup
                (atomOfPremise context premises .sampleVariance
                  .sampleVarianceConclusion (by simp) (by rfl))
                (atomOfPremise context premises .areaConditions
                  .finiteAreaModelConditions (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyFiniteAreaCalculation
        .areaCalculation .finiteAreaCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveInverseAreaEnhancement
        [.areaSetup, .areaCalculation] .areaScaling
          .inverseAreaEnhancement
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.finite_area_calculation_establishes_inverse_area_enhancement
                  (atomOfPremise context premises .areaSetup
                    .finiteAreaSetup (by simp) (by rfl))
                  (atomOfPremise context premises .areaCalculation
                    .finiteAreaCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteAreaScalingRoute) := by
    rw [show routedArgument.routeDependencyIds finiteAreaScalingRoute =
      [.gaussianMoments, .ensembleAndRealization] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact gaussianCertificate
    · exact ensembleCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .finiteAreaScaling
        finiteAreaScalingRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem independent_patches_route_is_semantically_realized
    (context : SemanticContext T)
    (ensembleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .ensembleAndRealization)
    (gaussianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaussianMoments)
    (setup : context.framework.IndependentPatchSetup)
    (calculation : context.framework.IndependentPatchCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .independentPatches := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        independentPatchesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateIndependentPatchSetup, .supplyIndependentPatchCalculation,
        .derivePatchCoverageRequirement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateIndependentPatchSetup
        .patchSetup .independentPatchSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyIndependentPatchCalculation .patchCalculation
          .independentPatchCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .derivePatchCoverageRequirement
        [.sampleVariance, .patchSetup, .patchCalculation]
          .patchRequirement .patchCoverageRequirement
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.independent_patch_calculation_yields_coverage_requirement
                  (atomOfPremise context premises .sampleVariance
                    .sampleVarianceConclusion (by simp) (by rfl))
                  (atomOfPremise context premises .patchSetup
                    .independentPatchSetup (by simp) (by rfl))
                  (atomOfPremise context premises .patchCalculation
                    .independentPatchCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds independentPatchesRoute) := by
    rw [show routedArgument.routeDependencyIds independentPatchesRoute =
      [.gaussianMoments, .ensembleAndRealization] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact gaussianCertificate
    · exact ensembleCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .independentPatches
        independentPatchesRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem linear_scans_route_is_semantically_realized
    (context : SemanticContext T)
    (ensembleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .ensembleAndRealization)
    (gaussianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaussianMoments)
    (areaCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteAreaScaling)
    (setup : context.framework.LinearScanSetup)
    (calculation : context.framework.LinearScanCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearScans := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        linearScansRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLinearScanSetup, .supplyLinearScanCalculation,
        .deriveExperimentUncertainty]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateLinearScanSetup
        .scanSetup .linearScanSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyLinearScanCalculation
        .scanCalculation .linearScanCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveExperimentUncertainty
        [.areaScaling, .scanSetup, .scanCalculation]
          .experimentErrors .experimentUncertainty
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.linear_scan_calculation_yields_experiment_uncertainties
                  (atomOfPremise context premises .areaScaling
                    .inverseAreaEnhancement (by simp) (by rfl))
                  (atomOfPremise context premises .scanSetup
                    .linearScanSetup (by simp) (by rfl))
                  (atomOfPremise context premises .scanCalculation
                    .linearScanCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds linearScansRoute) := by
    rw [show routedArgument.routeDependencyIds linearScansRoute =
      [.finiteAreaScaling, .gaussianMoments,
        .ensembleAndRealization] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact areaCertificate
    · exact gaussianCertificate
    · exact ensembleCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .linearScans
        linearScansRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem interpretation_and_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (ensembleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .ensembleAndRealization)
    (gaussianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaussianMoments)
    (areaCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteAreaScaling)
    (scanCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearScans)
    (assessment : context.framework.InterpretationAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interpretationAndScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        interpretationAndScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInterpretationAssessment, .deriveQualifiedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateInterpretationAssessment
        .assessment .interpretationAssessment
          (by decide) (by rfl) assessment
    · exact certifyPremiseAwareStep context .deriveQualifiedConclusion
        [.experimentErrors, .assessment] .finalConclusion
          .qualifiedPaperConclusion
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.paper_scope_retains_precision_independence_and_qualified_implications
                  (atomOfPremise context premises .experimentErrors
                    .experimentUncertainty (by simp) (by rfl))
                  (atomOfPremise context premises .assessment
                    .interpretationAssessment (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds interpretationAndScopeRoute) := by
    rw [show routedArgument.routeDependencyIds interpretationAndScopeRoute =
      [.linearScans, .finiteAreaScaling, .gaussianMoments,
        .ensembleAndRealization] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact scanCertificate
    · exact areaCertificate
    · exact gaussianCertificate
    · exact ensembleCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .interpretationAndScope
        interpretationAndScopeRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

/-- The listed certificates cover every paper route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (ensemble :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .ensembleAndRealization)
    (gaussian :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaussianMoments)
    (area :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteAreaScaling)
    (patches :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .independentPatches)
    (scans :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearScans)
    (scope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .interpretationAndScope) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.ScottSrednickiWhite1993
