import PhysicsLogic.Papers.Wetterich1993
import PhysicsLogic.Papers.Wetterich1993.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Wetterich 1993

Every source-map atom is interpreted by the paper-local effective-action-flow
semantics.  The five route certificates preserve the separation between exact
functional derivation, endpoint interpretation, exact potential projection,
qualified truncation, and the final grounded scoped conclusion.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Wetterich1993

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : WetterichTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : WetterichTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .regulatedQuadraticTerm =>
      context.framework.regulatedQuadraticTermAdded
        context.framework.classicalAction
  | .generatingFunctional =>
      context.framework.scaleDependentGeneratingFunctionalDefined
        context.framework.classicalAction
  | .averageFieldDefinition =>
      context.framework.averageFieldIsSourceDerivative
        context.framework.classicalAction
  | .connectedTwoPointFunction =>
      context.framework.connectedTwoPointFunctionDefined
        context.framework.classicalAction
  | .modifiedLegendreTransform =>
      context.framework.modifiedLegendreTransformDefined
          context.framework.classicalAction ∧
        context.framework.cutoffTermSubtractedFromLegendreTransform
          context.framework.classicalAction
  | .inverseHessianIdentity =>
      context.framework.RegulatedHessianInverseIdentityAt
  | .fixedFieldScaleDerivative =>
      context.framework.fixedAverageFieldScaleDerivativeCalculated
        context.framework.classicalAction
  | .exactFlowCalculation =>
      context.framework.ExactFlowCalculation
  | .exactFlowFormula =>
      context.framework.ExactFlowEquationFormulaAt
  | .exactEffectiveActionFlow =>
      context.framework.EstablishedExactFlow

  | .positiveRegulator =>
      context.framework.regulatorPositive
        (context.framework.regulatorAt context.framework.ultravioletScale)
  | .infraredRegulatorLimit =>
      context.framework.infraredRegulatorVanishes
        context.framework.regulatorAt
  | .infraredEffectiveActionLimit =>
      context.framework.convergesToAtInfrared
        context.framework.averageActionAt context.framework.fullEffectiveAction
  | .ultravioletRegulatorLimit =>
      context.framework.ultravioletRegulatorDiverges
        context.framework.regulatorAt
  | .ultravioletClassicalActionLimit =>
      context.framework.convergesToAtUltraviolet
        context.framework.averageActionAt context.framework.classicalAction
  | .ultravioletInitialValueAdequacy =>
      context.framework.ultravioletInitialValueAdequate
        context.framework.classicalAction context.framework.ultravioletScale
        (context.framework.averageActionAt context.framework.ultravioletScale)
  | .shellLocalization =>
      context.framework.momentumIntegralUltravioletFinite
          context.framework.exactFlowEquation ∧
        context.framework.momentumIntegralInfraredFinite
            context.framework.exactFlowEquation ∧
          context.framework.flowLocalizedNearScale
            context.framework.exactFlowEquation
  | .infraredEndpointCalculation =>
      context.framework.InfraredEndpointCalculation
  | .ultravioletEndpointCalculation =>
      context.framework.UltravioletEndpointCalculation
  | .interpolationBridge =>
      context.framework.InterpolationBridge
  | .completeSolutionBridge =>
      context.framework.CompleteSolutionBridge
  | .endpointResult =>
      context.framework.EstablishedEndpointInterpolation
  | .endpointInterpolation =>
      context.framework.interpolatesBetween context.framework.averageActionAt
        context.framework.classicalAction
        context.framework.fullEffectiveAction
  | .completeFlowSolution =>
      context.framework.flowSolutionDetermines
        context.framework.exactFlowEquation
        (context.framework.averageActionAt context.framework.ultravioletScale)
        context.framework.fullEffectiveAction

  | .derivativeExpansionAnsatz =>
      context.framework.derivativeExpansionSelected
          context.framework.derivativeExpansion ∧
        context.framework.containsGeneralQuadraticFluctuationTerms
          context.framework.derivativeExpansion
  | .constantFieldExpansion =>
      context.framework.constantFieldExpansionAvailable
        context.framework.derivativeExpansion
  | .potentialHessian =>
      context.framework.potentialHessianCalculated
        context.framework.derivativeExpansion
  | .potentialProjectionCalculation =>
      context.framework.ExactPotentialProjectionCalculation
  | .exactPotentialFlow =>
      context.framework.EstablishedExactPotentialFlow

  | .usefulTruncationSetup =>
      context.framework.TruncationSetup
  | .approximateReductionCalculation =>
      context.framework.ApproximatePotentialReductionCalculation
  | .approximatePotentialFlow =>
      context.framework.potentialEquationHolds
        context.framework.approximatePotentialEquation
  | .zeroAnomalousDimensionExpectation =>
      context.framework.neglectedTermsExpectedToVanishAtZeroAnomalousDimension
        context.framework.localPotentialTruncation
  | .priorApplicationEvidence =>
      context.framework.priorApplicationsSupportUsefulness
        context.framework.localPotentialTruncation
  | .systematicCorrectionBridge =>
      context.framework.SystematicCorrectionBridge
  | .systematicCorrections =>
      context.framework.systematicCorrectionsAvailable
        context.framework.exactPotentialEquation
        context.framework.approximatePotentialEquation
  | .quantitativeControlOpen =>
      context.framework.quantitativeErrorControlLeftOpen
        context.framework.localPotentialTruncation
  | .qualifiedUsefulTruncation =>
      context.framework.EstablishedQualifiedTruncation

  | .sharperRegulatorZeroModeProblem =>
      context.framework.SharperRegulatorZeroModeQualificationAt
  | .softerRegulatorZeroModeProblem =>
      context.framework.SofterRegulatorZeroModeQualificationAt
  | .naturalRegulatorChoice =>
      context.framework.NaturalMasslikeRegulatorQualificationAt
  | .constrainedActionCorrespondenceOpen =>
      context.framework.exactConstrainedAverageActionCorrespondenceLeftOpen
        context.framework.classicalAction context.framework.averageActionAt
  | .modelRealizationBridge =>
      context.framework.ModelRealizationBridge
  | .theoryModelGrounding =>
      context.framework.TheoryModelGrounding
  | .groundedScopedConclusion =>
      context.framework.GroundedScopedConclusion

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

theorem zero_mode_atoms_retain_general_parameters_and_wavefunction_conditions
    (context : SemanticContext T)
    (sharper : context.interpretAtom .sharperRegulatorZeroModeProblem)
    (softer : context.interpretAtom .softerRegulatorZeroModeProblem) :
    context.framework.regulatorShapeFormulaReadout.GeneralSharperProfileQualificationAt ∧
      context.framework.regulatorShapeFormulaReadout.GeneralSofterProfileQualificationAt :=
  ⟨sharper.2.2.2.2.2, softer.2.2.2.2.2.2.2⟩

theorem natural_regulator_atom_retains_the_actual_asymptotic_remainder
    (context : SemanticContext T)
    (natural : context.interpretAtom .naturalRegulatorChoice) :
    ∀ scale, 0 < scale ->
      Filter.Tendsto (fun momentumSquared =>
        (context.framework.regulatorShapeFormulaReadout.inverseAveragePropagatorValueAt
          (context.framework.regulatorShapeFormulaReadout.shapeBetaValueAt .preferred)
          context.framework.regulatorShapeFormulaReadout.shapeAValue scale momentumSquared -
            context.framework.regulatorShapeFormulaReadout.preferredLeadingInverseAt scale momentumSquared) / momentumSquared)
        ActualRegulatorLimits.positiveZero (nhds 0) :=
  natural.2.2.2.1.2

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

private theorem certifyDependentRoute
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

theorem exact_flow_route_is_semantically_realized
    (context : SemanticContext T)
    (route : context.framework.ExactFlowRouteApplicable) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactFlow := by
  rcases route with ⟨setup, calculation⟩
  rcases setup with
    ⟨cutoff, generating, average, connected, legendre, inverse,
      subtraction, derivative⟩
  apply certifyIndependentRoute context .exactFlow
    exactFlowRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [exactFlowRoute] at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .addCutoffTerm
        .cutoffTerm .regulatedQuadraticTerm (by decide) (by rfl) cutoff
    · exact certifyPremiseFreeAtomStep context .defineGeneratingFunctional
        .generatingFunctional .generatingFunctional
          (by decide) (by rfl) generating
    · exact certifyPremiseFreeAtomStep context .defineAverageField
        .averageField .averageFieldDefinition (by decide) (by rfl) average
    · exact certifyPremiseFreeAtomStep context .defineConnectedPropagator
        .connectedPropagator .connectedTwoPointFunction
          (by decide) (by rfl) connected
    · exact certifyPremiseFreeAtomStep context
        .defineModifiedLegendreTransform .legendreTransform
        .modifiedLegendreTransform (by decide) (by rfl)
          ⟨legendre, subtraction⟩
    · exact certifyPremiseFreeAtomStep context .deriveInverseIdentity
        .inverseIdentity .inverseHessianIdentity
          (by decide) (by rfl) inverse
    · exact certifyPremiseFreeAtomStep context .calculateScaleDerivative
        .scaleDerivative .fixedFieldScaleDerivative
          (by decide) (by rfl) derivative
    · exact certifyPremiseFreeAtomStep context .supplyExactFlowCalculation
        .exactFlowCalculation .exactFlowCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .retainExactFlowFormula
        [.cutoffTerm, .generatingFunctional, .averageField,
          .connectedPropagator, .legendreTransform, .inverseIdentity,
          .scaleDerivative, .exactFlowCalculation]
        .exactFlowFormula .exactFlowFormula (by decide) (by rfl)
      intro premises
      have selectedCutoff :=
        atomOfPremise context premises .cutoffTerm .regulatedQuadraticTerm
          (by simp) (by rfl)
      have selectedGenerating :=
        atomOfPremise context premises .generatingFunctional
          .generatingFunctional (by simp) (by rfl)
      have selectedAverage :=
        atomOfPremise context premises .averageField .averageFieldDefinition
          (by simp) (by rfl)
      have selectedConnected :=
        atomOfPremise context premises .connectedPropagator
          .connectedTwoPointFunction (by simp) (by rfl)
      have selectedLegendre :=
        atomOfPremise context premises .legendreTransform
          .modifiedLegendreTransform (by simp) (by rfl)
      have selectedInverse :=
        atomOfPremise context premises .inverseIdentity
          .inverseHessianIdentity (by simp) (by rfl)
      have selectedDerivative :=
        atomOfPremise context premises .scaleDerivative
          .fixedFieldScaleDerivative (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .exactFlowCalculation
          .exactFlowCalculation (by simp) (by rfl)
      rcases selectedLegendre with
        ⟨selectedLegendreTransform, selectedSubtraction⟩
      exact atomClaim context .exactFlowFormula .exactFlowFormula (by rfl)
        (context.framework
          |>.exact_flow_calculation_retains_equation_two_formula
            ⟨selectedCutoff, selectedGenerating, selectedAverage,
              selectedConnected, selectedLegendreTransform, selectedInverse,
              selectedSubtraction, selectedDerivative⟩
            selectedCalculation)
    · apply certifyPremiseAwareStep context .deriveExactFlow
        [.cutoffTerm, .generatingFunctional, .averageField,
          .connectedPropagator, .legendreTransform, .inverseIdentity,
          .scaleDerivative, .exactFlowCalculation]
        .exactFlow .exactEffectiveActionFlow (by decide) (by rfl)
      intro premises
      have selectedCutoff :=
        atomOfPremise context premises .cutoffTerm .regulatedQuadraticTerm
          (by simp) (by rfl)
      have selectedGenerating :=
        atomOfPremise context premises .generatingFunctional
          .generatingFunctional (by simp) (by rfl)
      have selectedAverage :=
        atomOfPremise context premises .averageField .averageFieldDefinition
          (by simp) (by rfl)
      have selectedConnected :=
        atomOfPremise context premises .connectedPropagator
          .connectedTwoPointFunction (by simp) (by rfl)
      have selectedLegendre :=
        atomOfPremise context premises .legendreTransform
          .modifiedLegendreTransform (by simp) (by rfl)
      have selectedInverse :=
        atomOfPremise context premises .inverseIdentity
          .inverseHessianIdentity (by simp) (by rfl)
      have selectedDerivative :=
        atomOfPremise context premises .scaleDerivative
          .fixedFieldScaleDerivative (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .exactFlowCalculation
          .exactFlowCalculation (by simp) (by rfl)
      rcases selectedLegendre with
        ⟨selectedLegendreTransform, selectedSubtraction⟩
      exact
        context.framework.regulated_legendre_calculation_establishes_exact_flow
          ⟨⟨selectedCutoff, selectedGenerating, selectedAverage,
              selectedConnected, selectedLegendreTransform, selectedInverse,
              selectedSubtraction, selectedDerivative⟩,
            selectedCalculation⟩
  · rfl
  · rfl
  · rfl

theorem endpoint_interpolation_route_is_semantically_realized
    (context : SemanticContext T)
    (route : context.framework.EndpointRouteApplicable) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .endpointInterpolation := by
  rcases route with
    ⟨exactFlow, positive, infraredCondition, ultravioletCondition,
      ultravioletFinite, infraredFinite, localized, ultravioletInitial,
      infraredCalculation, ultravioletCalculation, interpolationBridge,
      completeSolutionBridge⟩
  have exactCertificate :=
    exact_flow_route_is_semantically_realized context exactFlow.1
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds endpointInterpolationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.exactFlow]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact exactCertificate
  apply certifyDependentRoute context .endpointInterpolation
    endpointInterpolationRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [endpointInterpolationRoute] at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateRegulatorPositivity
        .regulatorPositivity .positiveRegulator (by decide) (by rfl) positive
    · exact certifyPremiseFreeAtomStep context .imposeInfraredCondition
        .infraredCondition .infraredRegulatorLimit
          (by decide) (by rfl) infraredCondition
    · exact certifyPremiseFreeAtomStep context .imposeUltravioletCondition
        .ultravioletCondition .ultravioletRegulatorLimit
          (by decide) (by rfl) ultravioletCondition
    · exact certifyPremiseFreeAtomStep context .retainUltravioletInitialValue
        .ultravioletInitial .ultravioletInitialValueAdequacy
          (by decide) (by rfl) ultravioletInitial
    · exact certifyPremiseFreeAtomStep context .establishShellLocalization
        .shellSupport .shellLocalization (by decide) (by rfl)
          ⟨ultravioletFinite, infraredFinite, localized⟩
    · exact certifyPremiseFreeAtomStep context
        .supplyInfraredEndpointCalculation .infraredEndpointCalculation
        .infraredEndpointCalculation (by decide) (by rfl)
          infraredCalculation
    · exact certifyPremiseFreeAtomStep context
        .supplyUltravioletEndpointCalculation .ultravioletEndpointCalculation
        .ultravioletEndpointCalculation (by decide) (by rfl)
          ultravioletCalculation
    · exact certifyPremiseFreeAtomStep context .supplyInterpolationBridge
        .interpolationBridge .interpolationBridge
          (by decide) (by rfl) interpolationBridge
    · exact certifyPremiseFreeAtomStep context .supplyCompleteSolutionBridge
        .completeSolutionBridge .completeSolutionBridge
          (by decide) (by rfl) completeSolutionBridge
    · apply certifyPremiseAwareStep context .deriveEndpointResult
        [.exactFlow, .regulatorPositivity, .infraredCondition,
          .ultravioletCondition, .ultravioletInitial, .shellSupport,
          .infraredEndpointCalculation, .ultravioletEndpointCalculation,
          .interpolationBridge, .completeSolutionBridge]
        .endpointResult .endpointResult (by decide) (by rfl)
      intro premises
      have selectedExactFlow :=
        atomOfPremise context premises .exactFlow .exactEffectiveActionFlow
          (by simp) (by rfl)
      have selectedPositive :=
        atomOfPremise context premises .regulatorPositivity
          .positiveRegulator (by simp) (by rfl)
      have selectedInfraredCondition :=
        atomOfPremise context premises .infraredCondition
          .infraredRegulatorLimit (by simp) (by rfl)
      have selectedUltravioletCondition :=
        atomOfPremise context premises .ultravioletCondition
          .ultravioletRegulatorLimit (by simp) (by rfl)
      have selectedUltravioletInitial :=
        atomOfPremise context premises .ultravioletInitial
          .ultravioletInitialValueAdequacy (by simp) (by rfl)
      have selectedShell :=
        atomOfPremise context premises .shellSupport .shellLocalization
          (by simp) (by rfl)
      have selectedInfraredCalculation :=
        atomOfPremise context premises .infraredEndpointCalculation
          .infraredEndpointCalculation (by simp) (by rfl)
      have selectedUltravioletCalculation :=
        atomOfPremise context premises .ultravioletEndpointCalculation
          .ultravioletEndpointCalculation (by simp) (by rfl)
      have selectedInterpolationBridge :=
        atomOfPremise context premises .interpolationBridge
          .interpolationBridge (by simp) (by rfl)
      have selectedCompleteBridge :=
        atomOfPremise context premises .completeSolutionBridge
          .completeSolutionBridge (by simp) (by rfl)
      rcases selectedShell with
        ⟨selectedUltravioletFinite, selectedInfraredFinite,
          selectedLocalized⟩
      exact
        context.framework.regulator_endpoints_establish_interpolation
          ⟨selectedExactFlow, selectedPositive, selectedInfraredCondition,
            selectedUltravioletCondition, selectedUltravioletFinite,
            selectedInfraredFinite, selectedLocalized,
            selectedUltravioletInitial, selectedInfraredCalculation,
            selectedUltravioletCalculation, selectedInterpolationBridge,
            selectedCompleteBridge⟩
    · apply certifyPremiseAwareStep context .deriveInfraredLimit
        [.endpointResult] .infraredLimit .infraredEffectiveActionLimit
          (by decide) (by rfl)
      intro premises
      exact
        (atomOfPremise context premises .endpointResult .endpointResult
          (by simp) (by rfl)).2.1
    · apply certifyPremiseAwareStep context .deriveUltravioletLimit
        [.endpointResult] .ultravioletLimit .ultravioletClassicalActionLimit
          (by decide) (by rfl)
      intro premises
      exact
        (atomOfPremise context premises .endpointResult .endpointResult
          (by simp) (by rfl)).2.2.1
    · apply certifyPremiseAwareStep context .establishInterpolation
        [.endpointResult] .interpolation .endpointInterpolation
          (by decide) (by rfl)
      intro premises
      exact
        (atomOfPremise context premises .endpointResult .endpointResult
          (by simp) (by rfl)).2.2.2.1
    · apply certifyPremiseAwareStep context .interpretCompleteSolution
        [.endpointResult] .completeSolution .completeFlowSolution
          (by decide) (by rfl)
      intro premises
      exact
        (atomOfPremise context premises .endpointResult .endpointResult
          (by simp) (by rfl)).2.2.2.2
  · rfl
  · rfl
  · rfl

theorem exact_potential_flow_route_is_semantically_realized
    (context : SemanticContext T)
    (route : context.framework.PotentialRouteApplicable) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactPotentialFlow := by
  rcases route with ⟨exactFlow, setup, calculation⟩
  rcases setup with ⟨selected, constant, generalQuadratic, hessian⟩
  have exactCertificate :=
    exact_flow_route_is_semantically_realized context exactFlow.1
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds exactPotentialFlowRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.exactFlow]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact exactCertificate
  apply certifyDependentRoute context .exactPotentialFlow
    exactPotentialFlowRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [exactPotentialFlowRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .selectDerivativeAnsatz
        .derivativeAnsatz .derivativeExpansionAnsatz
          (by decide) (by rfl) ⟨selected, generalQuadratic⟩
    · exact certifyPremiseFreeAtomStep context .expandAroundConstantField
        .constantExpansion .constantFieldExpansion
          (by decide) (by rfl) constant
    · exact certifyPremiseFreeAtomStep context .calculatePotentialHessian
        .hessian .potentialHessian (by decide) (by rfl) hessian
    · exact certifyPremiseFreeAtomStep context
        .supplyPotentialProjectionCalculation .potentialProjectionCalculation
        .potentialProjectionCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveExactPotentialFlow
        [.exactFlow, .derivativeAnsatz, .constantExpansion,
          .hessian, .potentialProjectionCalculation]
        .potentialFlow .exactPotentialFlow (by decide) (by rfl)
      intro premises
      have selectedExactFlow :=
        atomOfPremise context premises .exactFlow .exactEffectiveActionFlow
          (by simp) (by rfl)
      have selectedAnsatz :=
        atomOfPremise context premises .derivativeAnsatz
          .derivativeExpansionAnsatz (by simp) (by rfl)
      have selectedConstant :=
        atomOfPremise context premises .constantExpansion
          .constantFieldExpansion (by simp) (by rfl)
      have selectedHessian :=
        atomOfPremise context premises .hessian .potentialHessian
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .potentialProjectionCalculation
          .potentialProjectionCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.constant_field_projection_establishes_exact_potential_flow
            ⟨selectedExactFlow,
              ⟨selectedAnsatz.1, selectedConstant, selectedAnsatz.2,
                selectedHessian⟩,
              selectedCalculation⟩
  · rfl
  · rfl
  · rfl

theorem qualified_truncation_route_is_semantically_realized
    (context : SemanticContext T)
    (route : context.framework.TruncationRouteApplicable) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedTruncation := by
  rcases route with
    ⟨potential, setup, reduction, expectation, evidence,
      correctionBridge, errorOpen⟩
  have potentialCertificate :=
    exact_potential_flow_route_is_semantically_realized context potential.1
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds qualifiedTruncationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.exactPotentialFlow, .exactFlow]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact potentialCertificate
    · exact exact_flow_route_is_semantically_realized
        context potential.1.1.1
  apply certifyDependentRoute context .qualifiedTruncation
    qualifiedTruncationRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [qualifiedTruncationRoute] at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .selectUsefulTruncation
        .truncationSetup .usefulTruncationSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyApproximateReductionCalculation
        .approximateReductionCalculation .approximateReductionCalculation
          (by decide) (by rfl) reduction
    · apply certifyPremiseAwareStep context .reduceToApproximateFlow
        [.potentialFlow, .truncationSetup,
          .approximateReductionCalculation]
        .approximateFlow .approximatePotentialFlow (by decide) (by rfl)
      intro premises
      have selectedPotential :=
        atomOfPremise context premises .potentialFlow .exactPotentialFlow
          (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context premises .truncationSetup
          .usefulTruncationSetup (by simp) (by rfl)
      have selectedReduction :=
        atomOfPremise context premises .approximateReductionCalculation
          .approximateReductionCalculation (by simp) (by rfl)
      exact selectedReduction selectedPotential selectedSetup
    · exact certifyPremiseFreeAtomStep context
        .stateZeroAnomalousExpectation .anomalousExpectation
        .zeroAnomalousDimensionExpectation (by decide) (by rfl) expectation
    · exact certifyPremiseFreeAtomStep context .retainPriorEvidence
        .priorEvidence .priorApplicationEvidence (by decide) (by rfl) evidence
    · exact certifyPremiseFreeAtomStep context
        .supplySystematicCorrectionBridge .systematicCorrectionBridge
        .systematicCorrectionBridge (by decide) (by rfl) correctionBridge
    · apply certifyPremiseAwareStep context .retainSystematicCorrections
        [.potentialFlow, .approximateFlow,
          .systematicCorrectionBridge]
        .corrections .systematicCorrections (by decide) (by rfl)
      intro premises
      have selectedPotential :=
        atomOfPremise context premises .potentialFlow .exactPotentialFlow
          (by simp) (by rfl)
      have selectedApproximate :=
        atomOfPremise context premises .approximateFlow
          .approximatePotentialFlow (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context premises .systematicCorrectionBridge
          .systematicCorrectionBridge (by simp) (by rfl)
      exact selectedBridge selectedPotential selectedApproximate
    · exact certifyPremiseFreeAtomStep context .retainOpenErrorControl
        .errorControlScope .quantitativeControlOpen
          (by decide) (by rfl) errorOpen
    · apply certifyPremiseAwareStep context .deriveQualifiedTruncation
        [.potentialFlow, .truncationSetup,
          .approximateReductionCalculation, .approximateFlow,
          .anomalousExpectation, .priorEvidence,
          .systematicCorrectionBridge, .corrections,
          .errorControlScope]
        .truncationAssessment .qualifiedUsefulTruncation
          (by decide) (by rfl)
      intro premises
      have selectedPotential :=
        atomOfPremise context premises .potentialFlow .exactPotentialFlow
          (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context premises .truncationSetup
          .usefulTruncationSetup (by simp) (by rfl)
      have selectedReduction :=
        atomOfPremise context premises .approximateReductionCalculation
          .approximateReductionCalculation (by simp) (by rfl)
      have selectedApproximate :=
        atomOfPremise context premises .approximateFlow
          .approximatePotentialFlow (by simp) (by rfl)
      have selectedExpectation :=
        atomOfPremise context premises .anomalousExpectation
          .zeroAnomalousDimensionExpectation (by simp) (by rfl)
      have selectedEvidence :=
        atomOfPremise context premises .priorEvidence .priorApplicationEvidence
          (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context premises .systematicCorrectionBridge
          .systematicCorrectionBridge (by simp) (by rfl)
      have selectedCorrections :=
        atomOfPremise context premises .corrections .systematicCorrections
          (by simp) (by rfl)
      have selectedError :=
        atomOfPremise context premises .errorControlScope
          .quantitativeControlOpen (by simp) (by rfl)
      exact
        ⟨⟨selectedPotential, selectedSetup, selectedReduction,
            selectedExpectation, selectedEvidence, selectedBridge,
            selectedError⟩,
          selectedApproximate, selectedExpectation, selectedEvidence,
          selectedCorrections, selectedError⟩
  · rfl
  · rfl
  · rfl

theorem grounded_scoped_conclusion_route_is_semantically_realized
    (context : SemanticContext T)
    (technical : context.framework.CompleteTechnicalResult)
    (realization : context.framework.ModelRealizationBridge)
    (grounding : context.framework.TheoryModelGrounding) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .groundedScopedConclusion := by
  have exactCertificate :=
    exact_flow_route_is_semantically_realized context technical.1.1
  have endpointCertificate :=
    endpoint_interpolation_route_is_semantically_realized
      context technical.2.1.1
  have potentialCertificate :=
    exact_potential_flow_route_is_semantically_realized
      context technical.2.2.1.1
  have truncationCertificate :=
    qualified_truncation_route_is_semantically_realized
      context technical.2.2.2.1.1
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds groundedScopedConclusionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.exactFlow, .endpointInterpolation, .exactPotentialFlow,
          .qualifiedTruncation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact exactCertificate
    · exact endpointCertificate
    · exact potentialCertificate
    · exact truncationCertificate
  apply certifyDependentRoute context .groundedScopedConclusion
    groundedScopedConclusionRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [groundedScopedConclusionRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .retainSharperZeroModeScope
        .sharperScope .sharperRegulatorZeroModeProblem
          (by decide) (by rfl) technical.2.2.2.2.1
    · exact certifyPremiseFreeAtomStep context .retainSofterZeroModeScope
        .softerScope .softerRegulatorZeroModeProblem
          (by decide) (by rfl) technical.2.2.2.2.2.1
    · exact certifyPremiseFreeAtomStep context .selectNaturalRegulator
        .naturalChoice .naturalRegulatorChoice
          (by decide) (by rfl) technical.2.2.2.2.2.2.1
    · exact certifyPremiseFreeAtomStep context .retainCorrespondenceScope
        .correspondenceScope .constrainedActionCorrespondenceOpen
          (by decide) (by rfl) technical.2.2.2.2.2.2.2
    · exact certifyPremiseFreeAtomStep context .stateModelRealizationBridge
        .realization .modelRealizationBridge (by decide) (by rfl) realization
    · exact certifyPremiseFreeAtomStep context .stateGrounding
        .grounding .theoryModelGrounding (by decide) (by rfl) grounding
    · apply certifyPremiseAwareStep context .deriveGroundedScopedConclusion
        [.exactFlow, .endpointResult, .potentialFlow,
          .truncationAssessment, .sharperScope, .softerScope,
          .naturalChoice, .correspondenceScope, .realization,
          .grounding]
        .scopedConclusion .groundedScopedConclusion (by decide) (by rfl)
      intro premises
      have selectedExactFlow :=
        atomOfPremise context premises .exactFlow .exactEffectiveActionFlow
          (by simp) (by rfl)
      have selectedEndpoint :=
        atomOfPremise context premises .endpointResult .endpointResult
          (by simp) (by rfl)
      have selectedPotential :=
        atomOfPremise context premises .potentialFlow .exactPotentialFlow
          (by simp) (by rfl)
      have selectedTruncation :=
        atomOfPremise context premises .truncationAssessment
          .qualifiedUsefulTruncation (by simp) (by rfl)
      have selectedSharper :=
        atomOfPremise context premises .sharperScope
          .sharperRegulatorZeroModeProblem (by simp) (by rfl)
      have selectedSofter :=
        atomOfPremise context premises .softerScope
          .softerRegulatorZeroModeProblem (by simp) (by rfl)
      have selectedNatural :=
        atomOfPremise context premises .naturalChoice .naturalRegulatorChoice
          (by simp) (by rfl)
      have selectedCorrespondence :=
        atomOfPremise context premises .correspondenceScope
          .constrainedActionCorrespondenceOpen (by simp) (by rfl)
      have selectedRealization :=
        atomOfPremise context premises .realization .modelRealizationBridge
          (by simp) (by rfl)
      have selectedGrounding :=
        atomOfPremise context premises .grounding .theoryModelGrounding
          (by simp) (by rfl)
      exact
        context.framework.complete_routes_establish_grounded_scoped_conclusion
          ⟨selectedExactFlow, selectedEndpoint, selectedPotential,
            selectedTruncation,
            ⟨selectedSharper, selectedSofter, selectedNatural,
              selectedCorrespondence⟩⟩
          selectedRealization selectedGrounding
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (technical : context.framework.CompleteTechnicalResult)
    (realization : context.framework.ModelRealizationBridge)
    (grounding : context.framework.TheoryModelGrounding) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | exactFlow =>
      exact exact_flow_route_is_semantically_realized
        context technical.1.1
  | endpointInterpolation =>
      exact endpoint_interpolation_route_is_semantically_realized
        context technical.2.1.1
  | exactPotentialFlow =>
      exact exact_potential_flow_route_is_semantically_realized
        context technical.2.2.1.1
  | qualifiedTruncation =>
      exact qualified_truncation_route_is_semantically_realized
        context technical.2.2.2.1.1
  | groundedScopedConclusion =>
      exact grounded_scoped_conclusion_route_is_semantically_realized
        context technical realization grounding

theorem inverse_source_atom_retains_actual_kernel_identities
    (context : SemanticContext T)
    (source : context.interpretAtom .inverseHessianIdentity)
    (time : Real) (configuration : T.FormulaConfiguration) :
    context.framework.exactFlowFormulaReadout.ConnectedInverseIdentityAt time configuration :=
  source.2 time configuration

theorem exact_flow_formula_atom_retains_actual_kernel_inverse
    (context : SemanticContext T)
    (formula : context.interpretAtom .exactFlowFormula)
    (time : Real) (configuration : T.FormulaConfiguration) :
    context.framework.exactFlowFormulaReadout.ConnectedInverseIdentityAt time configuration :=
  context.framework.exactFlowFormulaReadout.exact_flow_retains_the_connected_inverse_identity
    formula.2 time configuration

theorem exact_flow_result_atom_retains_actual_kernel_inverse
    (context : SemanticContext T)
    (flow : context.interpretAtom .exactEffectiveActionFlow)
    (time : Real) (configuration : T.FormulaConfiguration) :
    context.framework.exactFlowFormulaReadout.propagatorKernelAt time configuration *
        context.framework.exactFlowFormulaReadout.regulatedHessianKernelAt time configuration = 1 /\
      context.framework.exactFlowFormulaReadout.regulatedHessianKernelAt time configuration *
        context.framework.exactFlowFormulaReadout.propagatorKernelAt time configuration = 1 :=
  context.framework.established_exact_flow_retains_the_actual_inverse flow time configuration

end SemanticContext

end PhysicsLogic.Papers.Wetterich1993
