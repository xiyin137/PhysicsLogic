import PhysicsLogic.Papers.MacKinnonKramer1981
import PhysicsLogic.Papers.MacKinnonKramer1981.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for MacKinnon-Kramer 1981

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every named route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.MacKinnonKramer1981

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : NumericalScalingTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : NumericalScalingTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .finiteBarSetup => context.framework.FiniteBarSetup
  | .recursiveLocalizationCalculation =>
      context.framework.RecursiveLocalizationCalculation
  | .resolventDecayInterpretation =>
      context.framework.ResolventDecayInterpretationAt
  | .establishedControlledFiniteBarLocalizationLength =>
      context.framework.EstablishedControlledFiniteBarLocalizationLength
  | .literalResolventRateExcluded =>
      ¬context.framework.localizationScalingFormulaReadout.EquationOneResolventLocalizationLengthAt
  | .sampledRangeLocalData =>
      context.framework.SampledRangeLocalData
  | .sampledDataSetup => context.framework.SampledDataSetup
  | .finiteSizeScalingCalculation =>
      context.framework.FiniteSizeScalingCalculation
  | .establishedOneParameterFiniteSizeCollapse =>
      context.framework.EstablishedOneParameterFiniteSizeCollapse
  | .twoDimensionalBranchCalculation =>
      context.framework.TwoDimensionalBranchCalculation
  | .establishedSampledTwoDimensionalLocalization =>
      context.framework.EstablishedSampledTwoDimensionalLocalization
  | .threeDimensionalBranchCalculation =>
      context.framework.ThreeDimensionalBranchCalculation
  | .establishedThreeDimensionalAndersonTransition =>
      context.framework.EstablishedThreeDimensionalAndersonTransition
  | .conductanceReconstructionLocalData =>
      context.framework.ConductanceReconstructionLocalData
  | .conductanceReconstructionSetup =>
      context.framework.ConductanceReconstructionSetup
  | .conductanceFlowCalculation =>
      context.framework.ConductanceFlowCalculation
  | .establishedReconstructedConductanceFlow =>
      context.framework.EstablishedReconstructedConductanceFlow
  | .numericalSupportCalculation =>
      context.framework.NumericalSupportCalculation
  | .establishedNumericalScalingSupport =>
      context.framework.EstablishedNumericalScalingSupport
  | .scopeAssessment => context.framework.ScopeAssessment
  | .establishedQualifiedScope =>
      context.framework.EstablishedQualifiedScope
  | .distinctDimensionalSectors =>
      context.framework.DistinctDimensionalSectors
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

theorem finite_bar_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.FiniteBarSetup)
    (calculation : context.framework.RecursiveLocalizationCalculation)
    (normalization : context.framework.ResolventDecayInterpretationAt) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .controlledFiniteBarLocalizationLength := by
  apply certifyIndependentRoute context
    .controlledFiniteBarLocalizationLength finiteBarRoute
      (by rfl) (by rfl)
  · change argument.StepsSound context.interpretAtom
      [.selectFiniteAndersonBar, .calculateRecursiveLocalizationLength,
        .interpretResolventDecayNormalization, .deriveControlledFiniteBarResult,
        .auditLiteralResolventRate]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .selectFiniteAndersonBar
        .finiteBarSetup .finiteBarSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .calculateRecursiveLocalizationLength .recursionCalculation
          .recursiveLocalizationCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context
        .interpretResolventDecayNormalization .decayInterpretation
          .resolventDecayInterpretation (by decide) (by rfl) normalization
    · exact certifyPremiseAwareStep context
        .deriveControlledFiniteBarResult
        [.finiteBarSetup, .recursionCalculation, .decayInterpretation] .finiteBarResult
          .establishedControlledFiniteBarLocalizationLength
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.exact_recursion_and_error_control_establish_finite_bar_data
                  (atomOfPremise context premises .finiteBarSetup
                    .finiteBarSetup (by simp) (by rfl))
                  (atomOfPremise context premises .recursionCalculation
                    .recursiveLocalizationCalculation (by simp) (by rfl))
                  (atomOfPremise context premises .decayInterpretation
                    .resolventDecayInterpretation (by simp) (by rfl))
    · exact certifyPremiseAwareStep context
        .auditLiteralResolventRate [.finiteBarResult] .literalRateAudit
          .literalResolventRateExcluded (by decide) (by rfl) fun premises =>
            context.framework.the_physical_finite_bar_result_rejects_the_literal_positive_rate
              (atomOfPremise context premises .finiteBarResult
                .establishedControlledFiniteBarLocalizationLength (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem collapse_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteBarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .controlledFiniteBarLocalizationLength)
    (ranges : context.framework.SampledRangeLocalData)
    (calculation : context.framework.FiniteSizeScalingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneParameterFiniteSizeCollapse := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds collapseRoute) := by
    rw [show routedArgument.routeDependencyIds collapseRoute =
      [.controlledFiniteBarLocalizationLength] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact finiteBarCertificate
  apply certifyRoute context .oneParameterFiniteSizeCollapse
    collapseRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.selectSampledDataRanges, .deriveSampledDataSetup,
        .calculateFiniteSizeCollapse, .deriveFiniteSizeCollapse]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .selectSampledDataRanges
        .sampledRangeData .sampledRangeLocalData
          (by decide) (by rfl) ranges
    · exact certifyPremiseAwareStep context .deriveSampledDataSetup
        [.finiteBarResult, .sampledRangeData] .sampledDataSetup
          .sampledDataSetup (by decide) (by rfl) fun premises =>
            context.framework
              |>.finite_bar_result_and_sampled_ranges_yield_sampled_data_setup
                (atomOfPremise context premises .finiteBarResult
                  .establishedControlledFiniteBarLocalizationLength
                    (by simp) (by rfl))
                (atomOfPremise context premises .sampledRangeData
                  .sampledRangeLocalData (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .calculateFiniteSizeCollapse
        .collapseCalculation .finiteSizeScalingCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveFiniteSizeCollapse
        [.sampledDataSetup, .collapseCalculation] .collapseResult
          .establishedOneParameterFiniteSizeCollapse
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.raw_finite_size_data_establish_scaling_collapse
                  (atomOfPremise context premises .sampledDataSetup
                    .sampledDataSetup (by simp) (by rfl))
                  (atomOfPremise context premises .collapseCalculation
                    .finiteSizeScalingCalculation (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem two_dimensional_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteBarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .controlledFiniteBarLocalizationLength)
    (collapseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneParameterFiniteSizeCollapse)
    (calculation : context.framework.TwoDimensionalBranchCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sampledTwoDimensionalLocalization := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds twoDimensionalRoute) := by
    rw [show routedArgument.routeDependencyIds twoDimensionalRoute =
      [.oneParameterFiniteSizeCollapse,
        .controlledFiniteBarLocalizationLength] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact collapseCertificate
    · exact finiteBarCertificate
  apply certifyRoute context .sampledTwoDimensionalLocalization
    twoDimensionalRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.calculateTwoDimensionalBranch,
        .deriveSampledTwoDimensionalLocalization]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .calculateTwoDimensionalBranch
        .twoDimensionalCalculation .twoDimensionalBranchCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context
        .deriveSampledTwoDimensionalLocalization
        [.collapseResult, .twoDimensionalCalculation]
          .twoDimensionalResult .establishedSampledTwoDimensionalLocalization
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.lower_branch_establishes_localization_only_in_sampled_two_dimensional_range
                  (atomOfPremise context premises .collapseResult
                    .establishedOneParameterFiniteSizeCollapse
                      (by simp) (by rfl))
                  (atomOfPremise context premises .twoDimensionalCalculation
                    .twoDimensionalBranchCalculation (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem three_dimensional_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteBarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .controlledFiniteBarLocalizationLength)
    (collapseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneParameterFiniteSizeCollapse)
    (calculation : context.framework.ThreeDimensionalBranchCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .threeDimensionalAndersonTransition := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds threeDimensionalRoute) := by
    rw [show routedArgument.routeDependencyIds threeDimensionalRoute =
      [.oneParameterFiniteSizeCollapse,
        .controlledFiniteBarLocalizationLength] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact collapseCertificate
    · exact finiteBarCertificate
  apply certifyRoute context .threeDimensionalAndersonTransition
    threeDimensionalRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.calculateThreeDimensionalBranches,
        .deriveThreeDimensionalTransition]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .calculateThreeDimensionalBranches .threeDimensionalCalculation
          .threeDimensionalBranchCalculation
            (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveThreeDimensionalTransition
        [.collapseResult, .threeDimensionalCalculation]
          .threeDimensionalResult
            .establishedThreeDimensionalAndersonTransition
              (by decide) (by rfl) fun premises =>
                context.framework
                  |>.two_branches_and_fits_establish_three_dimensional_transition
                    (atomOfPremise context premises .collapseResult
                      .establishedOneParameterFiniteSizeCollapse
                        (by simp) (by rfl))
                    (atomOfPremise context premises
                      .threeDimensionalCalculation
                        .threeDimensionalBranchCalculation
                          (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem conductance_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteBarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .controlledFiniteBarLocalizationLength)
    (collapseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneParameterFiniteSizeCollapse)
    (localData : context.framework.ConductanceReconstructionLocalData)
    (calculation : context.framework.ConductanceFlowCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reconstructedConductanceFlow := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds conductanceRoute) := by
    rw [show routedArgument.routeDependencyIds conductanceRoute =
      [.oneParameterFiniteSizeCollapse,
        .controlledFiniteBarLocalizationLength] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact collapseCertificate
    · exact finiteBarCertificate
  apply certifyRoute context .reconstructedConductanceFlow
    conductanceRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.selectConductanceReconstructionAssumptions,
        .deriveConductanceReconstructionSetup,
        .calculateConductanceFlow, .deriveConductanceFlow]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .selectConductanceReconstructionAssumptions
          .conductanceData .conductanceReconstructionLocalData
            (by decide) (by rfl) localData
    · exact certifyPremiseAwareStep context
        .deriveConductanceReconstructionSetup
          [.collapseResult, .conductanceData] .conductanceSetup
            .conductanceReconstructionSetup
              (by decide) (by rfl) fun premises =>
                context.framework
                  |>.scaling_collapse_and_conductance_data_yield_reconstruction_setup
                    (atomOfPremise context premises .collapseResult
                      .establishedOneParameterFiniteSizeCollapse
                        (by simp) (by rfl))
                    (atomOfPremise context premises .conductanceData
                      .conductanceReconstructionLocalData
                        (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .calculateConductanceFlow
        .conductanceCalculation .conductanceFlowCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveConductanceFlow
        [.conductanceSetup, .conductanceCalculation] .conductanceResult
          .establishedReconstructedConductanceFlow
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.transmission_and_scaling_collapse_establish_conductance_flow
                  (atomOfPremise context premises .conductanceSetup
                    .conductanceReconstructionSetup (by simp) (by rfl))
                  (atomOfPremise context premises .conductanceCalculation
                    .conductanceFlowCalculation (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem support_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteBarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .controlledFiniteBarLocalizationLength)
    (collapseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneParameterFiniteSizeCollapse)
    (conductanceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .reconstructedConductanceFlow)
    (calculation : context.framework.NumericalSupportCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .numericalScalingSupport := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds supportRoute) := by
    rw [show routedArgument.routeDependencyIds supportRoute =
      [.reconstructedConductanceFlow, .oneParameterFiniteSizeCollapse,
        .controlledFiniteBarLocalizationLength] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact conductanceCertificate
    · exact collapseCertificate
    · exact finiteBarCertificate
  apply certifyRoute context .numericalScalingSupport
    supportRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.calculateNumericalScalingSupport,
        .deriveNumericalScalingSupport]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .calculateNumericalScalingSupport .supportCalculation
          .numericalSupportCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveNumericalScalingSupport
        [.conductanceResult, .supportCalculation] .supportResult
          .establishedNumericalScalingSupport
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.numerical_beta_supports_but_does_not_prove_scaling_assumptions
                  (atomOfPremise context premises .conductanceResult
                    .establishedReconstructedConductanceFlow
                      (by simp) (by rfl))
                  (atomOfPremise context premises .supportCalculation
                    .numericalSupportCalculation (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteBarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .controlledFiniteBarLocalizationLength)
    (collapseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneParameterFiniteSizeCollapse)
    (twoDimensionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sampledTwoDimensionalLocalization)
    (threeDimensionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .threeDimensionalAndersonTransition)
    (conductanceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .reconstructedConductanceFlow)
    (supportCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .numericalScalingSupport)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    rw [show routedArgument.routeDependencyIds scopeRoute =
      [.controlledFiniteBarLocalizationLength,
        .oneParameterFiniteSizeCollapse,
        .sampledTwoDimensionalLocalization,
        .threeDimensionalAndersonTransition,
        .numericalScalingSupport,
        .reconstructedConductanceFlow] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact finiteBarCertificate
    · exact collapseCertificate
    · exact twoDimensionalCertificate
    · exact threeDimensionalCertificate
    · exact supportCertificate
    · exact conductanceCertificate
  apply certifyRoute context .qualifiedScope
    scopeRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.assessFiniteRangeAndNumericalScope, .deriveQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .assessFiniteRangeAndNumericalScope .scopeCalculation
          .scopeAssessment (by decide) (by rfl) assessment
    · exact certifyPremiseAwareStep context .deriveQualifiedScope
        [.finiteBarResult, .collapseResult, .twoDimensionalResult,
          .threeDimensionalResult, .supportResult, .scopeCalculation]
            .scopeResult .establishedQualifiedScope
              (by decide) (by rfl) fun premises =>
                let setup : context.framework.ScopeAssessmentSetup :=
                  ⟨atomOfPremise context premises .finiteBarResult
                      .establishedControlledFiniteBarLocalizationLength
                        (by simp) (by rfl),
                    atomOfPremise context premises .collapseResult
                      .establishedOneParameterFiniteSizeCollapse
                        (by simp) (by rfl),
                    atomOfPremise context premises .twoDimensionalResult
                      .establishedSampledTwoDimensionalLocalization
                        (by simp) (by rfl),
                    atomOfPremise context premises .threeDimensionalResult
                      .establishedThreeDimensionalAndersonTransition
                        (by simp) (by rfl),
                    atomOfPremise context premises .supportResult
                      .establishedNumericalScalingSupport
                        (by simp) (by rfl)⟩
                context.framework
                  |>.finite_ranges_and_numerical_status_limit_the_conclusions
                    setup
                      (atomOfPremise context premises .scopeCalculation
                        .scopeAssessment (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem complete_route_is_semantically_realized
    (context : SemanticContext T)
    (distinct : context.framework.DistinctDimensionalSectors)
    (finiteBarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .controlledFiniteBarLocalizationLength)
    (collapseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneParameterFiniteSizeCollapse)
    (twoDimensionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sampledTwoDimensionalLocalization)
    (threeDimensionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .threeDimensionalAndersonTransition)
    (conductanceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .reconstructedConductanceFlow)
    (supportCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .numericalScalingSupport)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    rw [show routedArgument.routeDependencyIds completeRoute =
      [.controlledFiniteBarLocalizationLength,
        .oneParameterFiniteSizeCollapse,
        .sampledTwoDimensionalLocalization,
        .threeDimensionalAndersonTransition,
        .reconstructedConductanceFlow, .numericalScalingSupport,
        .qualifiedScope] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact finiteBarCertificate
    · exact collapseCertificate
    · exact twoDimensionalCertificate
    · exact threeDimensionalCertificate
    · exact conductanceCertificate
    · exact supportCertificate
    · exact scopeCertificate
  apply certifyRoute context .completeScopedResult
    completeRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.selectDistinctDimensionalSectors, .assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .selectDistinctDimensionalSectors .distinctSectors
          .distinctDimensionalSectors (by decide) (by rfl) distinct
    · exact certifyPremiseAwareStep context .assembleCompleteResult
        [.finiteBarResult, .collapseResult, .twoDimensionalResult,
          .threeDimensionalResult, .conductanceResult, .supportResult,
          .scopeResult, .distinctSectors] .completeResult
            .completeScopedResult (by decide) (by rfl) fun premises =>
              context.framework
                |>.all_routes_establish_complete_scoped_result
                  (atomOfPremise context premises .finiteBarResult
                    .establishedControlledFiniteBarLocalizationLength
                      (by simp) (by rfl))
                  (atomOfPremise context premises .collapseResult
                    .establishedOneParameterFiniteSizeCollapse
                      (by simp) (by rfl))
                  (atomOfPremise context premises .twoDimensionalResult
                    .establishedSampledTwoDimensionalLocalization
                      (by simp) (by rfl))
                  (atomOfPremise context premises .threeDimensionalResult
                    .establishedThreeDimensionalAndersonTransition
                      (by simp) (by rfl))
                  (atomOfPremise context premises .conductanceResult
                    .establishedReconstructedConductanceFlow
                      (by simp) (by rfl))
                  (atomOfPremise context premises .supportResult
                    .establishedNumericalScalingSupport
                      (by simp) (by rfl))
                  (atomOfPremise context premises .scopeResult
                    .establishedQualifiedScope (by simp) (by rfl))
                  (atomOfPremise context premises .distinctSectors
                    .distinctDimensionalSectors (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (finiteBarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .controlledFiniteBarLocalizationLength)
    (collapseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneParameterFiniteSizeCollapse)
    (twoDimensionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sampledTwoDimensionalLocalization)
    (threeDimensionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .threeDimensionalAndersonTransition)
    (conductanceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .reconstructedConductanceFlow)
    (supportCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .numericalScalingSupport)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedScope)
    (completeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completeScopedResult) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | controlledFiniteBarLocalizationLength => exact finiteBarCertificate
  | oneParameterFiniteSizeCollapse => exact collapseCertificate
  | sampledTwoDimensionalLocalization => exact twoDimensionalCertificate
  | threeDimensionalAndersonTransition =>
      exact threeDimensionalCertificate
  | reconstructedConductanceFlow => exact conductanceCertificate
  | numericalScalingSupport => exact supportCertificate
  | qualifiedScope => exact scopeCertificate
  | completeScopedResult => exact completeCertificate

end SemanticContext

end PhysicsLogic.Papers.MacKinnonKramer1981
