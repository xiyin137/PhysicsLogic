import PhysicsLogic.Papers.PressSchechter1974
import PhysicsLogic.Papers.PressSchechter1974.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Press and Schechter 1974

Every source-map atom is interpreted by the paper-local semantics, and every
declared route has a checked realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PressSchechter1974

open PhysicsLogic.Logic

structure SemanticContext (T : PressSchechterTypes) where
  framework : PressSchechterFramework T

namespace SemanticContext

variable {T : PressSchechterTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .coldGasScope =>
      context.framework.ColdGasScope
  | .effectiveParticleIdentification =>
      context.framework.EffectiveParticleIdentification
  | .coldGasModel =>
      context.framework.EstablishedColdGasModel
  | .sphericalCollapseSetup =>
      context.framework.SphericalCollapseSetup
  | .sphericalCollapseCalculation =>
      context.framework.SphericalCollapseCalculation
  | .virializationBridge =>
      context.framework.VirializationBridge
  | .boundCondensation =>
      context.framework.EstablishedSphericalBoundCondensation
  | .sharedCollapseCriterion =>
      context.framework.toSharedCollapseContext
        |>.EstablishedCollapseCriterionAt
          context.framework.sharedCollapseModel
  | .maximumVarianceCountingSetup =>
      context.framework.MaximumVarianceCountingSetup
  | .gaussianTailCalculation =>
      context.framework.GaussianTailCalculation
  | .underdenseAccretionCorrection =>
      context.framework.UnderdenseAccretionCorrection
  | .analyticMassSpectrumCalculation =>
      context.framework.AnalyticMassSpectrumCalculation
  | .analyticMassSpectrum =>
      context.framework.EstablishedAnalyticMassSpectrum
  | .analyticMassSpectrumFormulaPackage =>
      context.framework.AnalyticMassSpectrumSourceFormulaPackageAt
  | .sharedThresholdedAbundance =>
      context.framework.toSharedThresholdedAbundanceContext
        |>.EstablishedThresholdedCollapseAbundanceAt
          context.framework.sharedThresholdedAbundanceModel
  | .momentReproductionCalculation =>
      context.framework.MomentReproductionCalculation
  | .selfSimilarityBridge =>
      context.framework.SelfSimilarityBridge
  | .scalingCalculation =>
      context.framework.ScalingCalculation
  | .selfSimilarSpectrum =>
      context.framework.EstablishedSelfSimilarSpectrum
  | .numericalExperimentSetup =>
      context.framework.NumericalExperimentSetup
  | .numericalExperimentCalculation =>
      context.framework.NumericalExperimentCalculation
  | .numericalScope =>
      context.framework.finderMissesAsphericalCondensations
          context.framework.maximumVarianceSimulation ∧
        context.framework.numericalSystematicsUnexcluded
            context.framework.orderedSimulation ∧
          context.framework.bootstrapRequiresFurtherInvestigation
            context.framework.orderedSimulation
  | .tentativeNumericalConclusion =>
      context.framework.TentativeNumericalConclusion
  | .noteAddedInProofCorrectionCalculation =>
      context.framework.NoteAddedInProofCorrectionCalculation
  | .noteAddedInProofCorrection =>
      context.framework.EstablishedNoteAddedInProofCorrection
  | .observationalComparisonSetup =>
      context.framework.ObservationalComparisonSetup
  | .observationalComparisonCalculation =>
      context.framework.ObservationalComparisonCalculation
  | .seedMassCalculation =>
      context.framework.SeedMassCalculation
  | .clusterOnlyAlternativeCalculation =>
      context.framework.ClusterOnlyAlternativeCalculation
  | .clusterSizeSpacingInput =>
      context.framework.clusterSizeSpacingCompared
        context.framework.selectedObservation
          context.framework.decelerationParameter
  | .decelerationEstimateCalculation =>
      context.framework.DecelerationEstimateCalculation
  | .observationalConclusion =>
      context.framework.QualifiedObservationalConclusion
  | .qualifiedScope =>
      context.framework.QualifiedScope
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

/-- The checked analytic-spectrum result retains the complete source formula
package before the source map projects it as a distinct route output. -/
theorem analytic_spectrum_atom_retains_source_formula_package
    (context : SemanticContext T)
    (analytic : context.interpretAtom .analyticMassSpectrum) :
    context.framework.AnalyticMassSpectrumSourceFormulaPackageAt := by
  change context.framework.EstablishedAnalyticMassSpectrum at analytic
  exact context.framework
    |>.established_analytic_spectrum_retains_source_formula_package analytic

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
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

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

theorem cold_gas_model_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.ColdGasScope)
    (identification :
      context.framework.EffectiveParticleIdentification) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coldGasModel := by
  have scopeClaim :=
    atomClaim context .gasScope .coldGasScope (by rfl) scope
  have identificationClaim :=
    atomClaim context .particleRule .effectiveParticleIdentification
      (by rfl) identification
  have stepsSound :
      argument.StepsSound context.interpretAtom coldGasRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGasScope, .supplyParticleIdentification, .deriveGasModel]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGasScope
        .gasScope (by decide) scopeClaim
    · exact certifyPremiseFreeStep context .supplyParticleIdentification
        .particleRule (by decide) identificationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveGasModel
          [.gasScope, .particleRule] .gasModel (by decide) (by decide)
      intro premises
      have selectedScope :=
        atomOfPremise context premises .gasScope .coldGasScope
          (by simp) (by rfl)
      have selectedIdentification :=
        atomOfPremise context premises .particleRule
          .effectiveParticleIdentification (by simp) (by rfl)
      exact atomClaim context .gasModel .coldGasModel (by rfl)
        (context.framework
          |>.cold_gas_scope_and_bound_aggregate_rule_establish_model
            selectedScope selectedIdentification)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds coldGasRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .coldGasModel coldGasRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem spherical_collapse_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds collapseRoute))
    (setup : context.framework.SphericalCollapseSetup)
    (calculation : context.framework.SphericalCollapseCalculation)
    (bridge :
      context.framework.VirializationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sphericalCollapse := by
  have setupClaim :=
    atomClaim context .collapseSetup .sphericalCollapseSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .collapseCalculation
      .sphericalCollapseCalculation (by rfl) calculation
  have bridgeClaim :=
    atomClaim context .virializationBridge .virializationBridge
      (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom collapseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCollapseSetup, .supplyCollapseCalculation,
        .supplyVirializationBridge, .deriveBoundObject,
        .realizeSharedCriterion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCollapseSetup
        .collapseSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyCollapseCalculation
        .collapseCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyVirializationBridge
        .virializationBridge (by decide) bridgeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveBoundObject
          [.collapseSetup, .collapseCalculation, .particleRule,
            .virializationBridge]
          .boundObject (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .collapseSetup
          .sphericalCollapseSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .collapseCalculation
          .sphericalCollapseCalculation (by simp) (by rfl)
      have selectedIdentification :=
        atomOfPremise context premises .particleRule
          .effectiveParticleIdentification (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context premises .virializationBridge
          .virializationBridge (by simp) (by rfl)
      exact atomClaim context .boundObject .boundCondensation (by rfl)
        (context.framework
          |>.positive_spherical_overdensity_yields_bound_effective_particle
            selectedSetup selectedCalculation selectedIdentification
              selectedBridge)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .realizeSharedCriterion
          [.collapseSetup, .collapseCalculation]
          .sharedCriterion (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .collapseSetup
          .sphericalCollapseSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .collapseCalculation
          .sphericalCollapseCalculation (by simp) (by rfl)
      exact atomClaim context .sharedCriterion .sharedCollapseCriterion
        (by rfl)
          (context.framework.toSharedCollapseContext
            |>.applicable_route_establishes_exact_collapse_criterion
              (context.framework
                |>.press_schechter_source_inputs_make_shared_collapse_route_applicable
                  selectedSetup selectedCalculation))
  exact
    certifyRoute context .sphericalCollapse collapseRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem analytic_mass_spectrum_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MaximumVarianceCountingSetup)
    (tail : context.framework.GaussianTailCalculation)
    (correction : context.framework.UnderdenseAccretionCorrection)
    (calculation :
      context.framework.AnalyticMassSpectrumCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .analyticMassSpectrum := by
  have setupClaim :=
    atomClaim context .countingSetup .maximumVarianceCountingSetup
      (by rfl) setup
  have tailClaim :=
    atomClaim context .gaussianCalculation .gaussianTailCalculation
      (by rfl) tail
  have correctionClaim :=
    atomClaim context .accretionCorrection
      .underdenseAccretionCorrection (by rfl) correction
  have calculationClaim :=
    atomClaim context .spectrumCalculation
      .analyticMassSpectrumCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom analyticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCountingSetup, .supplyGaussianCalculation,
        .supplyAccretionCorrection, .supplySpectrumCalculation,
        .deriveAnalyticSpectrum, .retainAnalyticSpectrumFormulaPackage,
        .realizeSharedAbundance]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCountingSetup
        .countingSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyGaussianCalculation
        .gaussianCalculation (by decide) tailClaim
    · exact certifyPremiseFreeStep context .supplyAccretionCorrection
        .accretionCorrection (by decide) correctionClaim
    · exact certifyPremiseFreeStep context .supplySpectrumCalculation
        .spectrumCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveAnalyticSpectrum
          [.countingSetup, .gaussianCalculation, .accretionCorrection,
            .spectrumCalculation]
          .analyticSpectrum (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .countingSetup
          .maximumVarianceCountingSetup (by simp) (by rfl)
      have selectedTail :=
        atomOfPremise context premises .gaussianCalculation
          .gaussianTailCalculation (by simp) (by rfl)
      have selectedCorrection :=
        atomOfPremise context premises .accretionCorrection
          .underdenseAccretionCorrection (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .spectrumCalculation
          .analyticMassSpectrumCalculation (by simp) (by rfl)
      exact atomClaim context .analyticSpectrum .analyticMassSpectrum
        (by rfl)
          (context.framework
            |>.gaussian_tail_and_accretion_correction_yield_mass_spectrum
              selectedSetup selectedTail selectedCorrection
                selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .retainAnalyticSpectrumFormulaPackage [.analyticSpectrum]
          .analyticFormula (by decide) (by decide)
      intro premises
      have analytic :=
        atomOfPremise context premises .analyticSpectrum
          .analyticMassSpectrum (by simp) (by rfl)
      exact atomClaim context .analyticFormula
        .analyticMassSpectrumFormulaPackage (by rfl)
          (analytic_spectrum_atom_retains_source_formula_package
            context analytic)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .realizeSharedAbundance
          [.countingSetup, .gaussianCalculation, .accretionCorrection,
            .spectrumCalculation]
          .sharedAbundance (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .countingSetup
          .maximumVarianceCountingSetup (by simp) (by rfl)
      have selectedTail :=
        atomOfPremise context premises .gaussianCalculation
          .gaussianTailCalculation (by simp) (by rfl)
      have selectedCorrection :=
        atomOfPremise context premises .accretionCorrection
          .underdenseAccretionCorrection (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .spectrumCalculation
          .analyticMassSpectrumCalculation (by simp) (by rfl)
      exact atomClaim context .sharedAbundance .sharedThresholdedAbundance
        (by rfl)
          (context.framework.toSharedThresholdedAbundanceContext
            |>.applicable_route_establishes_thresholded_collapse_abundance
              (context.framework
                |>.press_schechter_source_inputs_make_shared_abundance_route_applicable
                  selectedSetup selectedTail selectedCorrection
                    selectedCalculation))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds analyticRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .analyticMassSpectrum analyticRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem self_similar_scaling_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds selfSimilarityRoute))
    (moments : context.framework.MomentReproductionCalculation)
    (bridge : context.framework.SelfSimilarityBridge)
    (scaling : context.framework.ScalingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .selfSimilarScaling := by
  have momentsClaim :=
    atomClaim context .momentCalculation .momentReproductionCalculation
      (by rfl) moments
  have bridgeClaim :=
    atomClaim context .similarityBridge .selfSimilarityBridge
      (by rfl) bridge
  have scalingClaim :=
    atomClaim context .scaling .scalingCalculation
      (by rfl) scaling
  have stepsSound :
      argument.StepsSound context.interpretAtom
        selfSimilarityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyMomentCalculation, .supplySimilarityBridge,
        .supplyScaling, .deriveSelfSimilarity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyMomentCalculation
        .momentCalculation (by decide) momentsClaim
    · exact certifyPremiseFreeStep context .supplySimilarityBridge
        .similarityBridge (by decide) bridgeClaim
    · exact certifyPremiseFreeStep context .supplyScaling
        .scaling (by decide) scalingClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSelfSimilarity
          [.analyticSpectrum, .momentCalculation,
            .similarityBridge, .scaling]
          .selfSimilar (by decide) (by decide)
      intro premises
      have analytic :=
        atomOfPremise context premises .analyticSpectrum
          .analyticMassSpectrum (by simp) (by rfl)
      have selectedMoments :=
        atomOfPremise context premises .momentCalculation
          .momentReproductionCalculation (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context premises .similarityBridge
          .selfSimilarityBridge (by simp) (by rfl)
      have selectedScaling :=
        atomOfPremise context premises .scaling .scalingCalculation
          (by simp) (by rfl)
      exact atomClaim context .selfSimilar .selfSimilarSpectrum (by rfl)
        (context.framework
          |>.moment_reproduction_and_scaling_establish_self_similarity
            analytic selectedMoments selectedBridge selectedScaling)
  exact
    certifyRoute context .selfSimilarScaling
      selfSimilarityRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem numerical_experiments_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.NumericalExperimentSetup)
    (calculation : context.framework.NumericalExperimentCalculation)
    (finder :
      context.framework.finderMissesAsphericalCondensations
        context.framework.maximumVarianceSimulation)
    (systematics :
      context.framework.numericalSystematicsUnexcluded
        context.framework.orderedSimulation)
    (further :
      context.framework.bootstrapRequiresFurtherInvestigation
        context.framework.orderedSimulation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .numericalExperiments := by
  have setupClaim :=
    atomClaim context .simulationSetup .numericalExperimentSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .simulationCalculation
      .numericalExperimentCalculation (by rfl) calculation
  have scopeClaim :=
    atomClaim context .simulationScope .numericalScope
      (by rfl) ⟨finder, systematics, further⟩
  have stepsSound :
      argument.StepsSound context.interpretAtom numericalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSimulationSetup, .supplySimulationCalculation,
        .stateSimulationScope, .deriveNumericalConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSimulationSetup
        .simulationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySimulationCalculation
        .simulationCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateSimulationScope
        .simulationScope (by decide) scopeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveNumericalConclusion
          [.simulationSetup, .simulationCalculation, .simulationScope]
          .numericalConclusion (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .simulationSetup
          .numericalExperimentSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .simulationCalculation
          .numericalExperimentCalculation (by simp) (by rfl)
      have selectedScope :=
        atomOfPremise context premises .simulationScope
          .numericalScope (by simp) (by rfl)
      exact atomClaim context .numericalConclusion
        .tentativeNumericalConclusion (by rfl)
          (context.framework
            |>.two_nbody_experiments_support_tentative_bootstrap_conclusion
              selectedSetup selectedCalculation selectedScope.1
                selectedScope.2.1 selectedScope.2.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds numericalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .numericalExperiments numericalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem note_added_in_proof_correction_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds proofCorrectionRoute))
    (calculation :
      context.framework.NoteAddedInProofCorrectionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .noteAddedInProofCorrection := by
  have calculationClaim :=
    atomClaim context .proofCorrectionCalculation
      .noteAddedInProofCorrectionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        proofCorrectionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyProofCorrection, .deriveProofCorrection]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyProofCorrection
        .proofCorrectionCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveProofCorrection
          [.selfSimilar, .numericalConclusion,
            .proofCorrectionCalculation]
          .proofCorrection (by decide) (by decide)
      intro premises
      have selfSimilar :=
        atomOfPremise context premises .selfSimilar .selfSimilarSpectrum
          (by simp) (by rfl)
      have numerical :=
        atomOfPremise context premises .numericalConclusion
          .tentativeNumericalConclusion (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .proofCorrectionCalculation
          .noteAddedInProofCorrectionCalculation (by simp) (by rfl)
      exact atomClaim context .proofCorrection .noteAddedInProofCorrection
        (by rfl)
          (context.framework
            |>.note_added_in_proof_retracts_ordered_case_scaling
              selfSimilar numerical selectedCalculation)
  exact
    certifyRoute context .noteAddedInProofCorrection
      proofCorrectionRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem observational_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds observationalRoute))
    (setup : context.framework.ObservationalComparisonSetup)
    (observationCalculation :
      context.framework.ObservationalComparisonCalculation)
    (seedCalculation : context.framework.SeedMassCalculation)
    (alternative :
      context.framework.ClusterOnlyAlternativeCalculation)
    (clusterComparison :
      context.framework.clusterSizeSpacingCompared
        context.framework.selectedObservation
          context.framework.decelerationParameter)
    (deceleration :
      context.framework.DecelerationEstimateCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observationalAssessment := by
  have setupClaim :=
    atomClaim context .observationSetup .observationalComparisonSetup
      (by rfl) setup
  have observationClaim :=
    atomClaim context .observationCalculation
      .observationalComparisonCalculation
        (by rfl) observationCalculation
  have seedClaim :=
    atomClaim context .seedCalculation .seedMassCalculation
      (by rfl) seedCalculation
  have alternativeClaim :=
    atomClaim context .clusterAlternative
      .clusterOnlyAlternativeCalculation (by rfl) alternative
  have comparisonClaim :=
    atomClaim context .clusterComparison .clusterSizeSpacingInput
      (by rfl) clusterComparison
  have decelerationClaim :=
    atomClaim context .decelerationCalculation
      .decelerationEstimateCalculation (by rfl) deceleration
  have stepsSound :
      argument.StepsSound context.interpretAtom
        observationalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateObservationSetup, .supplyObservationCalculation,
        .supplySeedCalculation, .supplyClusterAlternative,
        .stateClusterComparison, .supplyDecelerationCalculation,
        .deriveObservationConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateObservationSetup
        .observationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyObservationCalculation
        .observationCalculation (by decide) observationClaim
    · exact certifyPremiseFreeStep context .supplySeedCalculation
        .seedCalculation (by decide) seedClaim
    · exact certifyPremiseFreeStep context .supplyClusterAlternative
        .clusterAlternative (by decide) alternativeClaim
    · exact certifyPremiseFreeStep context .stateClusterComparison
        .clusterComparison (by decide) comparisonClaim
    · exact certifyPremiseFreeStep context .supplyDecelerationCalculation
        .decelerationCalculation (by decide) decelerationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveObservationConclusion
          [.proofCorrection, .selfSimilar, .observationSetup,
            .observationCalculation, .seedCalculation,
            .clusterAlternative, .clusterComparison,
            .decelerationCalculation]
          .observationConclusion (by decide) (by decide)
      intro premises
      have correction :=
        atomOfPremise context premises .proofCorrection
          .noteAddedInProofCorrection (by simp) (by rfl)
      have selfSimilar :=
        atomOfPremise context premises .selfSimilar .selfSimilarSpectrum
          (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context premises .observationSetup
          .observationalComparisonSetup (by simp) (by rfl)
      have selectedObservationCalculation :=
        atomOfPremise context premises .observationCalculation
          .observationalComparisonCalculation (by simp) (by rfl)
      have selectedSeedCalculation :=
        atomOfPremise context premises .seedCalculation
          .seedMassCalculation (by simp) (by rfl)
      have selectedAlternative :=
        atomOfPremise context premises .clusterAlternative
          .clusterOnlyAlternativeCalculation (by simp) (by rfl)
      have selectedComparison :=
        atomOfPremise context premises .clusterComparison
          .clusterSizeSpacingInput (by simp) (by rfl)
      have selectedDeceleration :=
        atomOfPremise context premises .decelerationCalculation
          .decelerationEstimateCalculation (by simp) (by rfl)
      exact atomClaim context .observationConclusion .observationalConclusion
        (by rfl)
          (context.framework
            |>.observations_seeds_and_cluster_alternative_yield_qualified_assessment
              selfSimilar correction selectedSetup
                selectedObservationCalculation selectedSeedCalculation
                  selectedAlternative selectedComparison selectedDeceleration)
  exact
    certifyRoute context .observationalAssessment
      observationalRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem qualified_conclusion_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds conclusionRoute))
    (scope : context.framework.QualifiedScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedConclusion := by
  have scopeClaim :=
    atomClaim context .scope .qualifiedScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom conclusionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScope, .assembleFinalConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateScope
        .scope (by decide) scopeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .assembleFinalConclusion
          [.gasModel, .boundObject, .analyticSpectrum,
            .selfSimilar, .numericalConclusion, .proofCorrection,
            .observationConclusion, .scope]
          .finalConclusion (by decide) (by decide)
      intro premises
      have coldGas :=
        atomOfPremise context premises .gasModel .coldGasModel
          (by simp) (by rfl)
      have collapse :=
        atomOfPremise context premises .boundObject .boundCondensation
          (by simp) (by rfl)
      have analytic :=
        atomOfPremise context premises .analyticSpectrum
          .analyticMassSpectrum (by simp) (by rfl)
      have selfSimilar :=
        atomOfPremise context premises .selfSimilar .selfSimilarSpectrum
          (by simp) (by rfl)
      have numerical :=
        atomOfPremise context premises .numericalConclusion
          .tentativeNumericalConclusion (by simp) (by rfl)
      have correction :=
        atomOfPremise context premises .proofCorrection
          .noteAddedInProofCorrection (by simp) (by rfl)
      have observational :=
        atomOfPremise context premises .observationConclusion
          .observationalConclusion (by simp) (by rfl)
      have selectedScope :=
        atomOfPremise context premises .scope .qualifiedScope
          (by simp) (by rfl)
      exact atomClaim context .finalConclusion .qualifiedPaperConclusion
        (by rfl)
          (context.framework
            |>.complete_press_schechter_argument_retains_all_qualifications
              coldGas collapse analytic selfSimilar numerical correction
                observational selectedScope)
  exact
    certifyRoute context .qualifiedConclusion conclusionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (gasScope : context.framework.ColdGasScope)
    (particleIdentification :
      context.framework.EffectiveParticleIdentification)
    (collapseSetup : context.framework.SphericalCollapseSetup)
    (collapseCalculation : context.framework.SphericalCollapseCalculation)
    (virializationBridge : context.framework.VirializationBridge)
    (countingSetup : context.framework.MaximumVarianceCountingSetup)
    (gaussianTail : context.framework.GaussianTailCalculation)
    (accretionCorrection : context.framework.UnderdenseAccretionCorrection)
    (spectrumCalculation : context.framework.AnalyticMassSpectrumCalculation)
    (momentCalculation : context.framework.MomentReproductionCalculation)
    (similarityBridge : context.framework.SelfSimilarityBridge)
    (scalingCalculation : context.framework.ScalingCalculation)
    (numericalSetup : context.framework.NumericalExperimentSetup)
    (numericalCalculation : context.framework.NumericalExperimentCalculation)
    (finderScope :
      context.framework.finderMissesAsphericalCondensations
        context.framework.maximumVarianceSimulation)
    (numericalSystematics :
      context.framework.numericalSystematicsUnexcluded
        context.framework.orderedSimulation)
    (furtherInvestigation :
      context.framework.bootstrapRequiresFurtherInvestigation
        context.framework.orderedSimulation)
    (proofCorrectionCalculation :
      context.framework.NoteAddedInProofCorrectionCalculation)
    (observationSetup : context.framework.ObservationalComparisonSetup)
    (observationCalculation :
      context.framework.ObservationalComparisonCalculation)
    (seedCalculation : context.framework.SeedMassCalculation)
    (clusterAlternative : context.framework.ClusterOnlyAlternativeCalculation)
    (clusterComparison :
      context.framework.clusterSizeSpacingCompared
        context.framework.selectedObservation
          context.framework.decelerationParameter)
    (decelerationCalculation :
      context.framework.DecelerationEstimateCalculation)
    (scope : context.framework.QualifiedScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have coldGas := context.cold_gas_model_route_is_semantically_realized
    gasScope particleIdentification
  have collapseDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds collapseRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.coldGasModel]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact coldGas
  have collapse := context.spherical_collapse_route_is_semantically_realized
    collapseDependencies collapseSetup collapseCalculation virializationBridge
  have analytic := context.analytic_mass_spectrum_route_is_semantically_realized
    countingSetup gaussianTail accretionCorrection spectrumCalculation
  have selfSimilarDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds selfSimilarityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.analyticMassSpectrum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact analytic
  have selfSimilar := context.self_similar_scaling_route_is_semantically_realized
    selfSimilarDependencies momentCalculation similarityBridge
      scalingCalculation
  have numerical := context.numerical_experiments_route_is_semantically_realized
    numericalSetup numericalCalculation finderScope numericalSystematics
      furtherInvestigation
  have correctionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds proofCorrectionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.selfSimilarScaling, .numericalExperiments,
        .analyticMassSpectrum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact selfSimilar
    · exact numerical
    · exact analytic
  have correction :=
    context.note_added_in_proof_correction_route_is_semantically_realized
      correctionDependencies proofCorrectionCalculation
  have observationalDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds observationalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.noteAddedInProofCorrection, .selfSimilarScaling,
        .numericalExperiments, .analyticMassSpectrum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact correction
    · exact selfSimilar
    · exact numerical
    · exact analytic
  have observational :=
    context.observational_assessment_route_is_semantically_realized
      observationalDependencies observationSetup observationCalculation
        seedCalculation clusterAlternative clusterComparison
          decelerationCalculation
  have conclusionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds conclusionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.coldGasModel, .sphericalCollapse, .analyticMassSpectrum,
        .selfSimilarScaling, .numericalExperiments,
        .noteAddedInProofCorrection, .observationalAssessment]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact coldGas
    · exact collapse
    · exact analytic
    · exact selfSimilar
    · exact numerical
    · exact correction
    · exact observational
  have conclusion := context.qualified_conclusion_route_is_semantically_realized
    conclusionDependencies scope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.coldGasModel, .sphericalCollapse, .analyticMassSpectrum,
      .selfSimilarScaling, .numericalExperiments,
      .noteAddedInProofCorrection, .observationalAssessment,
      .qualifiedConclusion]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact coldGas
  · exact collapse
  · exact analytic
  · exact selfSimilar
  · exact numerical
  · exact correction
  · exact observational
  · exact conclusion

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.PressSchechter1974
