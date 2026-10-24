import PhysicsLogic.Papers.Noether1918
import PhysicsLogic.Papers.Noether1918.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Noether 1918

Every source-map atom is interpreted in the paper-local variational semantics.
Each named route has a checked semantic realization theorem under explicit
calculation and reconstruction hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Noether1918

open PhysicsLogic.Logic

universe uProblem uGroup uHistory

structure SemanticContext
    (Problem : Type uProblem) (Group : Type uGroup)
    (History : Type uHistory) where
  framework : VariationalFramework Problem Group History
  problem : Problem
  finiteGroup : Group
  infiniteParameterGroup : Group
  infiniteGroup : Group
  mixedGroup : Group
  translationGroup : Group
  selectedHistory : History
  parameterCount : Nat
  functionCount : Nat
  derivativeOrder : Nat

namespace SemanticContext

variable
  {Problem : Type uProblem} {Group : Type uGroup}
  {History : Type uHistory}

def interpretAtom
    (context : SemanticContext Problem Group History) :
    Atom → Prop
  | .finiteForwardConditions =>
      context.framework.FiniteForwardConditions
        context.problem context.finiteGroup context.parameterCount
  | .invarianceVariationCalculation =>
      context.framework.InvarianceVariationCalculation
        context.problem context.finiteGroup
  | .finiteCoefficientCalculation =>
      context.framework.FiniteCoefficientCalculation
        context.problem context.finiteGroup context.parameterCount
  | .finiteDivergenceRelations =>
      context.framework.hasIndependentDivergenceRelations
          context.problem context.finiteGroup context.parameterCount ∧
        context.framework.EquationThirteenFiniteDivergenceFormulaAt
          context.problem context.finiteGroup context.parameterCount

  | .infiniteParameterForwardConditions =>
      context.framework.InfiniteParameterForwardConditions
        context.problem context.infiniteParameterGroup
  | .infiniteParameterVariationCalculation =>
      context.framework.InvarianceVariationCalculation
        context.problem context.infiniteParameterGroup
  | .infiniteParameterCoefficientCalculation =>
      context.framework.InfiniteParameterCoefficientCalculation
        context.problem context.infiniteParameterGroup
  | .infiniteParameterDivergenceRelationFamily =>
      context.framework.hasInfiniteIndependentDivergenceRelationFamily
        context.problem context.infiniteParameterGroup

  | .infiniteParameterConverseRelations =>
      context.framework.hasInfiniteIndependentDivergenceRelationFamily
        context.problem context.infiniteParameterGroup
  | .infiniteParameterRelationsIntegrate =>
      context.framework.infiniteParameterRelationsIntegrateToGroup
        context.problem context.infiniteParameterGroup
  | .infiniteParameterReconstructionAdmissible =>
      context.framework.infiniteParameterReconstructionAdmissible
        context.problem context.infiniteParameterGroup
  | .infiniteParameterConverseCalculation =>
      context.framework.InfiniteParameterConverseCalculation
        context.problem context.infiniteParameterGroup
  | .infiniteParameterInvariantGroupReconstructed =>
      context.framework.infiniteParameterContinuousGroup
          context.infiniteParameterGroup ∧
        context.framework.excludesArbitraryFunctionDependence
            context.infiniteParameterGroup ∧
          context.framework.invariantIntegralUnder
            context.problem context.infiniteParameterGroup

  | .finiteConverseRelations =>
      context.framework.hasIndependentDivergenceRelations
        context.problem context.finiteGroup context.parameterCount
  | .finiteRelationsIntegrate =>
      context.framework.finiteRelationsIntegrateToGroup
        context.problem context.finiteGroup context.parameterCount
  | .finiteReconstructionAdmissible =>
      context.framework.finiteReconstructionAdmissible
        context.problem context.finiteGroup
  | .finiteConverseCalculation =>
      context.framework.FiniteConverseCalculation
        context.problem context.finiteGroup context.parameterCount
  | .finiteInvariantGroupReconstructed =>
      context.framework.finiteContinuousGroup
          context.finiteGroup context.parameterCount ∧
        context.framework.essentialFiniteGenerators
          context.finiteGroup context.parameterCount ∧
        context.framework.invariantIntegralUnder
          context.problem context.finiteGroup

  | .infiniteForwardConditions =>
      context.framework.InfiniteForwardConditions
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder
  | .infiniteVariationCalculation =>
      context.framework.InvarianceVariationCalculation
        context.problem context.infiniteGroup
  | .arbitraryFunctionCalculation =>
      context.framework.InfiniteArbitraryFunctionCalculation
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder
  | .eulerLagrangeIdentities =>
      context.framework.hasEulerLagrangeIdentities
          context.problem context.infiniteGroup
            context.functionCount context.derivativeOrder ∧
        context.framework.EquationSixteenEulerIdentityFormulaAt
          context.problem context.infiniteGroup
            context.functionCount context.derivativeOrder

  | .converseEulerLagrangeIdentities =>
      context.framework.hasEulerLagrangeIdentities
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder
  | .infiniteIdentitiesIntegrate =>
      context.framework.infiniteIdentitiesIntegrateToGroup
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder
  | .infiniteReconstructionAdmissible =>
      context.framework.infiniteReconstructionAdmissible
        context.problem context.infiniteGroup
  | .infiniteConverseCalculation =>
      context.framework.InfiniteConverseCalculation
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder
  | .infiniteInvariantGroupReconstructed =>
      context.framework.infiniteContinuousGroup
          context.infiniteGroup context.functionCount
            context.derivativeOrder ∧
        context.framework.arbitraryFunctionGeneratorsUpTo
          context.infiniteGroup context.functionCount
            context.derivativeOrder ∧
        context.framework.invariantIntegralUnder
          context.problem context.infiniteGroup

  | .finiteOnShellReduction =>
      context.framework.FiniteOnShellReduction
        context.problem context.finiteGroup context.parameterCount
  | .selectedHistoryOnShell =>
      context.framework.onShell context.problem context.selectedHistory
  | .onShellDivergenceEquations =>
      context.framework.divergenceEquationsHold
        context.problem context.finiteGroup context.selectedHistory
          context.parameterCount
  | .fieldEquationIdentification =>
      context.framework.eulerExpressionsIdentifiedWithFieldEquations
        context.problem context.selectedHistory
  | .finiteFieldEquationBalanceReduction =>
      context.framework.FiniteFieldEquationBalanceReduction
        context.problem context.finiteGroup context.parameterCount
  | .fieldEquationCurrentBalance =>
      context.framework.fieldEquationCurrentBalanceHolds
        context.problem context.finiteGroup context.selectedHistory
          context.parameterCount
  | .multidimensionalProblem =>
      context.framework.multidimensional context.problem
  | .multidimensionalConservationInterpretation =>
      context.framework.MultidimensionalConservationInterpretation
        context.problem context.finiteGroup context.parameterCount
  | .finiteConservationLaws =>
      context.framework.conservationLawsHold
        context.problem context.finiteGroup context.selectedHistory
          context.parameterCount
  | .oneDimensionalProblem =>
      context.framework.oneDimensional context.problem
  | .oneDimensionalReduction =>
      context.framework.OneDimensionalReduction
        context.problem context.finiteGroup context.parameterCount
  | .firstIntegrals =>
      context.framework.OneDimensionalFirstIntegralResult
        context.problem context.finiteGroup context.selectedHistory
          context.parameterCount
  | .remainingEulerLagrangeEquationsForInfinite =>
      context.framework.remainingEulerLagrangeEquationsHold
        context.problem context.infiniteGroup context.selectedHistory
          context.functionCount
  | .infiniteDependentEquationReduction =>
      context.framework.InfiniteDependentEquationReduction
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder
  | .dependentEulerLagrangeEquations =>
      context.framework.dependentEulerLagrangeEquationsHold
        context.problem context.infiniteGroup context.selectedHistory
          context.functionCount

  | .mixedGroupSetup =>
      context.framework.mixedContinuousGroup
          context.mixedGroup context.parameterCount
            context.functionCount context.derivativeOrder ∧
        context.framework.invariantIntegralUnder
          context.problem context.mixedGroup
  | .mixedSeparationCalculation =>
      context.framework.MixedGroupSeparationCalculation
        context.problem context.mixedGroup context.parameterCount
          context.functionCount context.derivativeOrder
  | .mixedRelationsIdentitiesAndIndependence =>
      context.framework.hasIndependentDivergenceRelations
          context.problem context.mixedGroup context.parameterCount ∧
        context.framework.hasEulerLagrangeIdentities
            context.problem context.mixedGroup context.functionCount
              context.derivativeOrder ∧
          context.framework.mixedDivergenceRelationsIndependentOfIdentities
            context.problem context.mixedGroup context.parameterCount
              context.functionCount context.derivativeOrder

  | .finiteImproperCriterionSetup =>
      context.framework.finiteContinuousGroup
          context.translationGroup context.parameterCount ∧
        context.framework.invariantIntegralUnder
          context.problem context.translationGroup
  | .infiniteExtensionImproperCalculation =>
      context.framework.InfiniteExtensionMakesRelationsImproper
        context.problem context.translationGroup context.parameterCount
  | .improperReconstructionCalculation =>
      context.framework.ImproperRelationsReconstructInfiniteExtension
        context.problem context.translationGroup context.parameterCount
  | .improperIffInfiniteExtension =>
      context.framework.ImproperDivergenceRelations
          context.problem context.translationGroup context.parameterCount ↔
        context.framework.HasInfiniteInvariantExtension
          context.problem context.translationGroup
  | .translationSetup =>
      context.framework.translationGroup context.translationGroup ∧
        context.framework.finiteContinuousGroup
            context.translationGroup context.parameterCount ∧
          context.framework.invariantIntegralUnder
            context.problem context.translationGroup
  | .translationEnergyIdentification =>
      context.framework.TranslationEnergyIdentification
        context.problem context.translationGroup context.parameterCount
  | .energyImproperIffInfiniteExtension =>
      context.framework.energyRelations
          context.problem context.translationGroup context.parameterCount ∧
        (context.framework.ImproperEnergyRelations
            context.problem context.translationGroup context.parameterCount ↔
          context.framework.HasInfiniteInvariantExtension
            context.problem context.translationGroup)
  | .noInfiniteExtension =>
      ¬context.framework.HasInfiniteInvariantExtension
        context.problem context.translationGroup
  | .properEnergyRelations =>
      context.framework.ProperEnergyRelations
        context.problem context.translationGroup context.parameterCount

  | .philosophyMultidimensionalScope =>
      context.framework.multidimensional context.problem
  | .philosophyOnShellReduction =>
      context.framework.FiniteOnShellReduction
        context.problem context.finiteGroup context.parameterCount
  | .philosophyConservationInterpretation =>
      context.framework.MultidimensionalConservationInterpretation
        context.problem context.finiteGroup context.parameterCount
  | .selectedPhilosophyNoetherBridge =>
      (context.framework.selectedPhilosophyContext
        context.problem context.finiteGroup
          context.parameterCount).NoetherBridge

def interpretFormula
    (context : SemanticContext Problem Group History)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext Problem Group History) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext Problem Group History) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext Problem Group History)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem atomOfPremise
    (context : SemanticContext Problem Group History)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext Problem Group History)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyRoute
    (context : SemanticContext Problem Group History)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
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
      context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputsAvailable

private theorem emptyDependencies
    (context : SemanticContext Problem Group History)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (empty : routedArgument.routeDependencyIds route = []) :
    routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds route) := by
  rw [empty]
  intro routeId routeMem
  simp at routeMem

theorem finite_forward_route_is_semantically_realized
    (context : SemanticContext Problem Group History)
    (conditions :
      context.framework.FiniteForwardConditions
        context.problem context.finiteGroup context.parameterCount)
    (variation :
      context.framework.InvarianceVariationCalculation
        context.problem context.finiteGroup)
    (coefficient :
      context.framework.FiniteCoefficientCalculation
        context.problem context.finiteGroup context.parameterCount) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteForward := by
  have conditionsClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .finiteConditions
        (.atom .finiteForwardConditions) (by rfl) conditions
  have variationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .finiteVariation
        (.atom .invarianceVariationCalculation) (by rfl) variation
  have coefficientClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .finiteCoefficient
        (.atom .finiteCoefficientCalculation) (by rfl) coefficient
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        finiteForwardRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFiniteConditions, .stateFiniteVariationCalculation,
        .stateFiniteCoefficientCalculation, .deriveFiniteRelations]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateFiniteConditions
          .finiteConditions stepIdsNodup (by decide) conditionsClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateFiniteVariationCalculation
          .finiteVariation stepIdsNodup (by decide) variationClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateFiniteCoefficientCalculation
          .finiteCoefficient stepIdsNodup (by decide) coefficientClaim
    · apply certifyPremiseAwareStep context .deriveFiniteRelations
        [.finiteConditions, .finiteVariation, .finiteCoefficient]
          .finiteRelations (by decide)
      intro premises
      have conditionsFromPremises := atomOfPremise context
        [.finiteConditions, .finiteVariation, .finiteCoefficient]
          premises .finiteConditions .finiteForwardConditions
            (by simp) (by rfl)
      have variationFromPremises := atomOfPremise context
        [.finiteConditions, .finiteVariation, .finiteCoefficient]
          premises .finiteVariation .invarianceVariationCalculation
            (by simp) (by rfl)
      have coefficientFromPremises := atomOfPremise context
        [.finiteConditions, .finiteVariation, .finiteCoefficient]
          premises .finiteCoefficient .finiteCoefficientCalculation
            (by simp) (by rfl)
      exact atomClaim context .finiteRelations .finiteDivergenceRelations
        (by rfl)
        (context.framework
          |>.finite_symmetry_yields_independent_divergence_relations
            context.problem context.finiteGroup context.parameterCount
              conditionsFromPremises variationFromPremises
                coefficientFromPremises)
  exact
    certifyRoute context .finiteForward finiteForwardRoute
      (by rfl) (emptyDependencies context finiteForwardRoute (by rfl))
        stepsSound (by rfl) (by rfl) (by rfl)

theorem infinite_parameter_forward_route_is_semantically_realized
    (context : SemanticContext Problem Group History)
    (conditions :
      context.framework.InfiniteParameterForwardConditions
        context.problem context.infiniteParameterGroup)
    (variation :
      context.framework.InvarianceVariationCalculation
        context.problem context.infiniteParameterGroup)
    (coefficient :
      context.framework.InfiniteParameterCoefficientCalculation
        context.problem context.infiniteParameterGroup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteParameterForward := by
  have conditionsClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .infiniteParameterConditions
        (.atom .infiniteParameterForwardConditions)
        (by rfl) conditions
  have variationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .infiniteParameterVariation
        (.atom .infiniteParameterVariationCalculation)
        (by rfl) variation
  have coefficientClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .infiniteParameterCoefficient
        (.atom .infiniteParameterCoefficientCalculation)
        (by rfl) coefficient
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        infiniteParameterForwardRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInfiniteParameterConditions,
        .stateInfiniteParameterVariationCalculation,
        .stateInfiniteParameterCoefficientCalculation,
        .deriveInfiniteParameterRelations]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateInfiniteParameterConditions
          .infiniteParameterConditions stepIdsNodup
            (by decide) conditionsClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .stateInfiniteParameterVariationCalculation
          .infiniteParameterVariation stepIdsNodup
            (by decide) variationClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .stateInfiniteParameterCoefficientCalculation
          .infiniteParameterCoefficient stepIdsNodup
            (by decide) coefficientClaim
    · apply certifyPremiseAwareStep context
        .deriveInfiniteParameterRelations
        [.infiniteParameterConditions, .infiniteParameterVariation,
          .infiniteParameterCoefficient]
          .infiniteParameterRelations (by decide)
      intro premises
      have conditionsFromPremises := atomOfPremise context
        [.infiniteParameterConditions, .infiniteParameterVariation,
          .infiniteParameterCoefficient] premises
          .infiniteParameterConditions .infiniteParameterForwardConditions
            (by simp) (by rfl)
      have variationFromPremises := atomOfPremise context
        [.infiniteParameterConditions, .infiniteParameterVariation,
          .infiniteParameterCoefficient] premises
          .infiniteParameterVariation
            .infiniteParameterVariationCalculation (by simp) (by rfl)
      have coefficientFromPremises := atomOfPremise context
        [.infiniteParameterConditions, .infiniteParameterVariation,
          .infiniteParameterCoefficient] premises
          .infiniteParameterCoefficient
            .infiniteParameterCoefficientCalculation (by simp) (by rfl)
      exact atomClaim context .infiniteParameterRelations
        .infiniteParameterDivergenceRelationFamily (by rfl)
        (context.framework
          |>.infinite_parameter_symmetry_yields_independent_divergence_relations
            context.problem context.infiniteParameterGroup
              conditionsFromPremises variationFromPremises
                coefficientFromPremises)
  exact
    certifyRoute
      context .infiniteParameterForward infiniteParameterForwardRoute
        (by rfl)
          (emptyDependencies context infiniteParameterForwardRoute (by rfl))
            stepsSound (by rfl) (by rfl) (by rfl)

theorem infinite_parameter_converse_route_is_semantically_realized
    (context : SemanticContext Problem Group History)
    (relations :
      context.framework.hasInfiniteIndependentDivergenceRelationFamily
        context.problem context.infiniteParameterGroup)
    (integrate :
      context.framework.infiniteParameterRelationsIntegrateToGroup
        context.problem context.infiniteParameterGroup)
    (admissible :
      context.framework.infiniteParameterReconstructionAdmissible
        context.problem context.infiniteParameterGroup)
    (calculation :
      context.framework.InfiniteParameterConverseCalculation
        context.problem context.infiniteParameterGroup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteParameterConverse := by
  have relationsClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .converseInfiniteParameterRelations
        (.atom .infiniteParameterConverseRelations)
        (by rfl) relations
  have integrateClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .infiniteParameterIntegration
        (.atom .infiniteParameterRelationsIntegrate)
        (by rfl) integrate
  have admissibleClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .infiniteParameterAdmissibility
        (.atom .infiniteParameterReconstructionAdmissible)
        (by rfl) admissible
  have calculationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .infiniteParameterConverse
        (.atom .infiniteParameterConverseCalculation)
        (by rfl) calculation
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        infiniteParameterConverseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assumeInfiniteParameterRelationsForConverse,
        .stateInfiniteParameterIntegration,
        .stateInfiniteParameterAdmissibility,
        .stateInfiniteParameterConverseCalculation,
        .reconstructInfiniteParameterGroup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .assumeInfiniteParameterRelationsForConverse
          .converseInfiniteParameterRelations stepIdsNodup
            (by decide) relationsClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateInfiniteParameterIntegration
          .infiniteParameterIntegration stepIdsNodup
            (by decide) integrateClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateInfiniteParameterAdmissibility
          .infiniteParameterAdmissibility stepIdsNodup
            (by decide) admissibleClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .stateInfiniteParameterConverseCalculation
          .infiniteParameterConverse stepIdsNodup
            (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .reconstructInfiniteParameterGroup
        [.converseInfiniteParameterRelations,
          .infiniteParameterIntegration,
          .infiniteParameterAdmissibility,
          .infiniteParameterConverse]
          .reconstructedInfiniteParameterGroup (by decide)
      intro premises
      have relationsFromPremises := atomOfPremise context
        [.converseInfiniteParameterRelations,
          .infiniteParameterIntegration,
          .infiniteParameterAdmissibility,
          .infiniteParameterConverse] premises
          .converseInfiniteParameterRelations
            .infiniteParameterConverseRelations (by simp) (by rfl)
      have integrateFromPremises := atomOfPremise context
        [.converseInfiniteParameterRelations,
          .infiniteParameterIntegration,
          .infiniteParameterAdmissibility,
          .infiniteParameterConverse] premises
          .infiniteParameterIntegration
            .infiniteParameterRelationsIntegrate (by simp) (by rfl)
      have admissibleFromPremises := atomOfPremise context
        [.converseInfiniteParameterRelations,
          .infiniteParameterIntegration,
          .infiniteParameterAdmissibility,
          .infiniteParameterConverse] premises
          .infiniteParameterAdmissibility
            .infiniteParameterReconstructionAdmissible (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.converseInfiniteParameterRelations,
          .infiniteParameterIntegration,
          .infiniteParameterAdmissibility,
          .infiniteParameterConverse] premises
          .infiniteParameterConverse
            .infiniteParameterConverseCalculation (by simp) (by rfl)
      exact atomClaim context .reconstructedInfiniteParameterGroup
        .infiniteParameterInvariantGroupReconstructed (by rfl)
        (context.framework
          |>.infinite_parameter_relations_reconstruct_invariant_group
            context.problem context.infiniteParameterGroup
              relationsFromPremises integrateFromPremises
                admissibleFromPremises calculationFromPremises)
  exact
    certifyRoute
      context .infiniteParameterConverse infiniteParameterConverseRoute
        (by rfl)
          (emptyDependencies context infiniteParameterConverseRoute (by rfl))
            stepsSound (by rfl) (by rfl) (by rfl)

theorem finite_converse_route_is_semantically_realized
    (context : SemanticContext Problem Group History)
    (relations :
      context.framework.hasIndependentDivergenceRelations
        context.problem context.finiteGroup context.parameterCount)
    (integrate :
      context.framework.finiteRelationsIntegrateToGroup
        context.problem context.finiteGroup context.parameterCount)
    (admissible :
      context.framework.finiteReconstructionAdmissible
        context.problem context.finiteGroup)
    (calculation :
      context.framework.FiniteConverseCalculation
        context.problem context.finiteGroup context.parameterCount) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteConverse := by
  have relationsClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .converseFiniteRelations
        (.atom .finiteConverseRelations) (by rfl) relations
  have integrateClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .finiteIntegration
        (.atom .finiteRelationsIntegrate) (by rfl) integrate
  have admissibleClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .finiteAdmissibility
        (.atom .finiteReconstructionAdmissible) (by rfl) admissible
  have calculationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .finiteConverse
        (.atom .finiteConverseCalculation) (by rfl) calculation
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        finiteConverseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assumeFiniteRelationsForConverse, .stateFiniteIntegration,
        .stateFiniteAdmissibility, .stateFiniteConverseCalculation,
        .reconstructFiniteGroup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .assumeFiniteRelationsForConverse
          .converseFiniteRelations stepIdsNodup (by decide) relationsClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateFiniteIntegration
          .finiteIntegration stepIdsNodup (by decide) integrateClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateFiniteAdmissibility
          .finiteAdmissibility stepIdsNodup (by decide) admissibleClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateFiniteConverseCalculation
          .finiteConverse stepIdsNodup (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .reconstructFiniteGroup
        [.converseFiniteRelations, .finiteIntegration,
          .finiteAdmissibility, .finiteConverse]
          .reconstructedFiniteGroup (by decide)
      intro premises
      have relationsFromPremises := atomOfPremise context
        [.converseFiniteRelations, .finiteIntegration,
          .finiteAdmissibility, .finiteConverse] premises
          .converseFiniteRelations .finiteConverseRelations
            (by simp) (by rfl)
      have integrateFromPremises := atomOfPremise context
        [.converseFiniteRelations, .finiteIntegration,
          .finiteAdmissibility, .finiteConverse] premises
          .finiteIntegration .finiteRelationsIntegrate
            (by simp) (by rfl)
      have admissibleFromPremises := atomOfPremise context
        [.converseFiniteRelations, .finiteIntegration,
          .finiteAdmissibility, .finiteConverse] premises
          .finiteAdmissibility .finiteReconstructionAdmissible
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.converseFiniteRelations, .finiteIntegration,
          .finiteAdmissibility, .finiteConverse] premises
          .finiteConverse .finiteConverseCalculation
            (by simp) (by rfl)
      exact atomClaim context .reconstructedFiniteGroup
        .finiteInvariantGroupReconstructed (by rfl)
        (context.framework
          |>.finite_divergence_relations_reconstruct_invariant_group
            context.problem context.finiteGroup context.parameterCount
              relationsFromPremises integrateFromPremises
                admissibleFromPremises calculationFromPremises)
  exact
    certifyRoute context .finiteConverse finiteConverseRoute
      (by rfl) (emptyDependencies context finiteConverseRoute (by rfl))
        stepsSound (by rfl) (by rfl) (by rfl)

theorem infinite_forward_route_is_semantically_realized
    (context : SemanticContext Problem Group History)
    (conditions :
      context.framework.InfiniteForwardConditions
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder)
    (variation :
      context.framework.InvarianceVariationCalculation
        context.problem context.infiniteGroup)
    (calculation :
      context.framework.InfiniteArbitraryFunctionCalculation
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteForward := by
  have conditionsClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .infiniteConditions
        (.atom .infiniteForwardConditions) (by rfl) conditions
  have variationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .infiniteVariation
        (.atom .infiniteVariationCalculation) (by rfl) variation
  have calculationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .arbitraryFunctionCalculation
        (.atom .arbitraryFunctionCalculation) (by rfl) calculation
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        infiniteForwardRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInfiniteConditions, .stateInfiniteVariationCalculation,
        .stateArbitraryFunctionCalculation, .deriveDifferentialIdentities]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateInfiniteConditions
          .infiniteConditions stepIdsNodup (by decide) conditionsClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateInfiniteVariationCalculation
          .infiniteVariation stepIdsNodup (by decide) variationClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateArbitraryFunctionCalculation
          .arbitraryFunctionCalculation stepIdsNodup
            (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveDifferentialIdentities
        [.infiniteConditions, .infiniteVariation,
          .arbitraryFunctionCalculation]
          .differentialIdentities (by decide)
      intro premises
      have conditionsFromPremises := atomOfPremise context
        [.infiniteConditions, .infiniteVariation,
          .arbitraryFunctionCalculation] premises
          .infiniteConditions .infiniteForwardConditions
            (by simp) (by rfl)
      have variationFromPremises := atomOfPremise context
        [.infiniteConditions, .infiniteVariation,
          .arbitraryFunctionCalculation] premises
          .infiniteVariation .infiniteVariationCalculation
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.infiniteConditions, .infiniteVariation,
          .arbitraryFunctionCalculation] premises
          .arbitraryFunctionCalculation .arbitraryFunctionCalculation
            (by simp) (by rfl)
      exact atomClaim context .differentialIdentities
        .eulerLagrangeIdentities (by rfl)
        (context.framework
          |>.infinite_symmetry_yields_euler_lagrange_identities
            context.problem context.infiniteGroup context.functionCount
              context.derivativeOrder conditionsFromPremises
                variationFromPremises calculationFromPremises)
  exact
    certifyRoute context .infiniteForward infiniteForwardRoute
      (by rfl) (emptyDependencies context infiniteForwardRoute (by rfl))
        stepsSound (by rfl) (by rfl) (by rfl)

theorem infinite_converse_route_is_semantically_realized
    (context : SemanticContext Problem Group History)
    (identities :
      context.framework.hasEulerLagrangeIdentities
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder)
    (integrate :
      context.framework.infiniteIdentitiesIntegrateToGroup
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder)
    (admissible :
      context.framework.infiniteReconstructionAdmissible
        context.problem context.infiniteGroup)
    (calculation :
      context.framework.InfiniteConverseCalculation
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteConverse := by
  have identitiesClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .converseDifferentialIdentities
        (.atom .converseEulerLagrangeIdentities) (by rfl) identities
  have integrateClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .infiniteIntegration
        (.atom .infiniteIdentitiesIntegrate) (by rfl) integrate
  have admissibleClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .infiniteAdmissibility
        (.atom .infiniteReconstructionAdmissible) (by rfl) admissible
  have calculationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .infiniteConverse
        (.atom .infiniteConverseCalculation) (by rfl) calculation
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        infiniteConverseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assumeIdentitiesForConverse, .stateInfiniteIntegration,
        .stateInfiniteAdmissibility, .stateInfiniteConverseCalculation,
        .reconstructInfiniteGroup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .assumeIdentitiesForConverse
          .converseDifferentialIdentities stepIdsNodup
            (by decide) identitiesClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateInfiniteIntegration
          .infiniteIntegration stepIdsNodup (by decide) integrateClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateInfiniteAdmissibility
          .infiniteAdmissibility stepIdsNodup (by decide) admissibleClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateInfiniteConverseCalculation
          .infiniteConverse stepIdsNodup (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .reconstructInfiniteGroup
        [.converseDifferentialIdentities, .infiniteIntegration,
          .infiniteAdmissibility, .infiniteConverse]
          .reconstructedInfiniteGroup (by decide)
      intro premises
      have identitiesFromPremises := atomOfPremise context
        [.converseDifferentialIdentities, .infiniteIntegration,
          .infiniteAdmissibility, .infiniteConverse] premises
          .converseDifferentialIdentities .converseEulerLagrangeIdentities
            (by simp) (by rfl)
      have integrateFromPremises := atomOfPremise context
        [.converseDifferentialIdentities, .infiniteIntegration,
          .infiniteAdmissibility, .infiniteConverse] premises
          .infiniteIntegration .infiniteIdentitiesIntegrate
            (by simp) (by rfl)
      have admissibleFromPremises := atomOfPremise context
        [.converseDifferentialIdentities, .infiniteIntegration,
          .infiniteAdmissibility, .infiniteConverse] premises
          .infiniteAdmissibility .infiniteReconstructionAdmissible
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.converseDifferentialIdentities, .infiniteIntegration,
          .infiniteAdmissibility, .infiniteConverse] premises
          .infiniteConverse .infiniteConverseCalculation
            (by simp) (by rfl)
      exact atomClaim context .reconstructedInfiniteGroup
        .infiniteInvariantGroupReconstructed (by rfl)
        (context.framework
          |>.infinite_identities_reconstruct_invariant_group
            context.problem context.infiniteGroup context.functionCount
              context.derivativeOrder identitiesFromPremises
                integrateFromPremises admissibleFromPremises
                  calculationFromPremises)
  exact
    certifyRoute context .infiniteConverse infiniteConverseRoute
      (by rfl) (emptyDependencies context infiniteConverseRoute (by rfl))
        stepsSound (by rfl) (by rfl) (by rfl)

theorem finite_on_shell_divergence_route_is_semantically_realized
    (context : SemanticContext Problem Group History)
    (finiteForwardCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteForward)
    (finiteReduction :
      context.framework.FiniteOnShellReduction
        context.problem context.finiteGroup context.parameterCount)
    (onShell :
      context.framework.onShell context.problem context.selectedHistory) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteOnShellDivergence := by
  have finiteReductionClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .finiteOnShellBridge
        (.atom .finiteOnShellReduction) (by rfl) finiteReduction
  have onShellClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .selectedOnShellHistory
        (.atom .selectedHistoryOnShell) (by rfl) onShell
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        finiteOnShellDivergenceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFiniteOnShellReduction, .putHistoryOnShell,
        .deriveDivergenceEquations]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateFiniteOnShellReduction
          .finiteOnShellBridge stepIdsNodup
            (by decide) finiteReductionClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .putHistoryOnShell
          .selectedOnShellHistory stepIdsNodup (by decide) onShellClaim
    · apply certifyPremiseAwareStep context .deriveDivergenceEquations
        [.finiteRelations, .finiteOnShellBridge,
          .selectedOnShellHistory]
          .divergenceEquations (by decide)
      intro premises
      have relationsFromPremises := atomOfPremise context
        [.finiteRelations, .finiteOnShellBridge,
          .selectedOnShellHistory] premises
          .finiteRelations .finiteDivergenceRelations (by simp) (by rfl)
      have reductionFromPremises := atomOfPremise context
        [.finiteRelations, .finiteOnShellBridge,
          .selectedOnShellHistory] premises
          .finiteOnShellBridge .finiteOnShellReduction (by simp) (by rfl)
      have onShellFromPremises := atomOfPremise context
        [.finiteRelations, .finiteOnShellBridge,
          .selectedOnShellHistory] premises
          .selectedOnShellHistory .selectedHistoryOnShell
            (by simp) (by rfl)
      exact atomClaim context .divergenceEquations
        .onShellDivergenceEquations (by rfl)
        (context.framework
          |>.finite_relations_yield_on_shell_divergence_equations
            context.problem context.finiteGroup context.parameterCount
              relationsFromPremises reductionFromPremises
                context.selectedHistory onShellFromPremises)
  have dependenciesCertified :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          finiteOnShellDivergenceRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.finiteForward]
    intro routeId routeMem
    simp at routeMem
    simpa [routeMem] using finiteForwardCertificate
  exact
    certifyRoute context .finiteOnShellDivergence
      finiteOnShellDivergenceRoute (by rfl) dependenciesCertified stepsSound
        (by rfl) (by rfl) (by rfl)

theorem finite_field_equation_balance_route_is_semantically_realized
    (context : SemanticContext Problem Group History)
    (finiteForwardCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteForward)
    (balanceReduction :
      context.framework.FiniteFieldEquationBalanceReduction
        context.problem context.finiteGroup context.parameterCount)
    (fieldEquations :
      context.framework.eulerExpressionsIdentifiedWithFieldEquations
        context.problem context.selectedHistory) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteFieldEquationBalance := by
  have fieldEquationsClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .selectedFieldEquationIdentification
        (.atom .fieldEquationIdentification) (by rfl) fieldEquations
  have reductionClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .finiteFieldEquationBalanceBridge
        (.atom .finiteFieldEquationBalanceReduction)
        (by rfl) balanceReduction
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        finiteFieldEquationBalanceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.identifyEulerExpressionsWithFieldEquations,
        .stateFiniteFieldEquationBalanceReduction,
        .deriveFieldEquationBalance]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .identifyEulerExpressionsWithFieldEquations
          .selectedFieldEquationIdentification stepIdsNodup
            (by decide) fieldEquationsClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .stateFiniteFieldEquationBalanceReduction
          .finiteFieldEquationBalanceBridge stepIdsNodup
            (by decide) reductionClaim
    · apply certifyPremiseAwareStep context .deriveFieldEquationBalance
        [.finiteRelations, .finiteFieldEquationBalanceBridge,
          .selectedFieldEquationIdentification]
          .fieldEquationBalance (by decide)
      intro premises
      have relationsFromPremises := atomOfPremise context
        [.finiteRelations, .finiteFieldEquationBalanceBridge,
          .selectedFieldEquationIdentification] premises
          .finiteRelations .finiteDivergenceRelations (by simp) (by rfl)
      have reductionFromPremises := atomOfPremise context
        [.finiteRelations, .finiteFieldEquationBalanceBridge,
          .selectedFieldEquationIdentification] premises
          .finiteFieldEquationBalanceBridge
            .finiteFieldEquationBalanceReduction (by simp) (by rfl)
      have fieldEquationsFromPremises := atomOfPremise context
        [.finiteRelations, .finiteFieldEquationBalanceBridge,
          .selectedFieldEquationIdentification] premises
          .selectedFieldEquationIdentification .fieldEquationIdentification
            (by simp) (by rfl)
      exact atomClaim context .fieldEquationBalance
        .fieldEquationCurrentBalance (by rfl)
        (context.framework
          |>.finite_relations_yield_field_equation_current_balance
            context.problem context.finiteGroup context.parameterCount
              relationsFromPremises reductionFromPremises
                context.selectedHistory fieldEquationsFromPremises)
  have dependenciesCertified :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          finiteFieldEquationBalanceRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.finiteForward]
    intro routeId routeMem
    simp at routeMem
    simpa [routeMem] using finiteForwardCertificate
  exact
    certifyRoute context .finiteFieldEquationBalance
      finiteFieldEquationBalanceRoute (by rfl) dependenciesCertified stepsSound
        (by rfl) (by rfl) (by rfl)

theorem multidimensional_conservation_route_is_semantically_realized
    (context : SemanticContext Problem Group History)
    (finiteForwardCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteForward)
    (divergenceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteOnShellDivergence)
    (multidimensional :
      context.framework.multidimensional context.problem)
    (interpretation :
      context.framework.MultidimensionalConservationInterpretation
        context.problem context.finiteGroup context.parameterCount) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .multidimensionalConservation := by
  have multidimensionalClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .multidimensional
        (.atom .multidimensionalProblem) (by rfl) multidimensional
  have interpretationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .multidimensionalInterpretation
        (.atom .multidimensionalConservationInterpretation)
        (by rfl) interpretation
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        multidimensionalConservationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.specializeMultipleDimensions,
        .stateMultidimensionalInterpretation, .deriveConservationLaws]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .specializeMultipleDimensions
          .multidimensional stepIdsNodup (by decide) multidimensionalClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateMultidimensionalInterpretation
          .multidimensionalInterpretation stepIdsNodup
            (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context .deriveConservationLaws
        [.divergenceEquations, .multidimensional,
          .multidimensionalInterpretation]
          .conservationLaws (by decide)
      intro premises
      have divergenceFromPremises := atomOfPremise context
        [.divergenceEquations, .multidimensional,
          .multidimensionalInterpretation] premises
          .divergenceEquations .onShellDivergenceEquations
            (by simp) (by rfl)
      have multidimensionalFromPremises := atomOfPremise context
        [.divergenceEquations, .multidimensional,
          .multidimensionalInterpretation] premises
          .multidimensional .multidimensionalProblem (by simp) (by rfl)
      have interpretationFromPremises := atomOfPremise context
        [.divergenceEquations, .multidimensional,
          .multidimensionalInterpretation] premises
          .multidimensionalInterpretation
            .multidimensionalConservationInterpretation (by simp) (by rfl)
      exact atomClaim context .conservationLaws .finiteConservationLaws
        (by rfl)
        (context.framework
          |>.multidimensional_divergence_equations_are_conservation_laws
            context.problem context.finiteGroup context.parameterCount
              multidimensionalFromPremises context.selectedHistory
                divergenceFromPremises interpretationFromPremises)
  have dependenciesCertified :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          multidimensionalConservationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.finiteOnShellDivergence, .finiteForward]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact divergenceCertificate
    · exact finiteForwardCertificate
  exact
    certifyRoute context .multidimensionalConservation
      multidimensionalConservationRoute (by rfl) dependenciesCertified
        stepsSound (by rfl) (by rfl) (by rfl)

theorem one_dimensional_first_integrals_route_is_semantically_realized
    (context : SemanticContext Problem Group History)
    (finiteForwardCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteForward)
    (divergenceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteOnShellDivergence)
    (oneDimensional :
      context.framework.oneDimensional context.problem)
    (firstIntegralReduction :
      context.framework.OneDimensionalReduction
        context.problem context.finiteGroup context.parameterCount) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneDimensionalFirstIntegrals := by
  have oneDimensionalClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .oneDimensional
        (.atom .oneDimensionalProblem) (by rfl) oneDimensional
  have firstIntegralReductionClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .firstIntegralBridge
        (.atom .oneDimensionalReduction)
        (by rfl) firstIntegralReduction
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        oneDimensionalFirstIntegralsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.specializeOneDimension, .stateFirstIntegralReduction,
        .deriveFirstIntegrals]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .specializeOneDimension
          .oneDimensional stepIdsNodup (by decide) oneDimensionalClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateFirstIntegralReduction
          .firstIntegralBridge stepIdsNodup
            (by decide) firstIntegralReductionClaim
    · apply certifyPremiseAwareStep context .deriveFirstIntegrals
        [.divergenceEquations, .oneDimensional, .firstIntegralBridge]
          .firstIntegrals (by decide)
      intro premises
      have divergenceFromPremises := atomOfPremise context
        [.divergenceEquations, .oneDimensional, .firstIntegralBridge]
          premises .divergenceEquations .onShellDivergenceEquations
            (by simp) (by rfl)
      have oneDimensionalFromPremises := atomOfPremise context
        [.divergenceEquations, .oneDimensional, .firstIntegralBridge]
          premises .oneDimensional .oneDimensionalProblem
            (by simp) (by rfl)
      have reductionFromPremises := atomOfPremise context
        [.divergenceEquations, .oneDimensional, .firstIntegralBridge]
          premises .firstIntegralBridge .oneDimensionalReduction
            (by simp) (by rfl)
      exact atomClaim context .firstIntegrals .firstIntegrals
        (by rfl)
        (context.framework
          |>.one_dimensional_divergence_equations_yield_first_integrals
            context.problem context.finiteGroup context.parameterCount
              oneDimensionalFromPremises context.selectedHistory
                divergenceFromPremises reductionFromPremises)
  have dependenciesCertified :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          oneDimensionalFirstIntegralsRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.finiteOnShellDivergence, .finiteForward]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact divergenceCertificate
    · exact finiteForwardCertificate
  exact
    certifyRoute context .oneDimensionalFirstIntegrals
      oneDimensionalFirstIntegralsRoute (by rfl) dependenciesCertified
        stepsSound (by rfl) (by rfl) (by rfl)

theorem infinite_equation_dependence_route_is_semantically_realized
    (context : SemanticContext Problem Group History)
    (infiniteForwardCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .infiniteForward)
    (remaining :
      context.framework.remainingEulerLagrangeEquationsHold
        context.problem context.infiniteGroup context.selectedHistory
          context.functionCount)
    (infiniteReduction :
      context.framework.InfiniteDependentEquationReduction
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteEquationDependence := by
  have remainingClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .selectedRemainingEquationsForInfinite
        (.atom .remainingEulerLagrangeEquationsForInfinite)
        (by rfl) remaining
  have infiniteReductionClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .infiniteDependentEquationBridge
        (.atom .infiniteDependentEquationReduction)
        (by rfl) infiniteReduction
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        infiniteEquationDependenceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRemainingEquationsForInfinite,
        .stateInfiniteDependentEquationReduction, .deriveDependentEquations]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateRemainingEquationsForInfinite
          .selectedRemainingEquationsForInfinite stepIdsNodup
            (by decide) remainingClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateInfiniteDependentEquationReduction
          .infiniteDependentEquationBridge stepIdsNodup
            (by decide) infiniteReductionClaim
    · apply certifyPremiseAwareStep context .deriveDependentEquations
        [.differentialIdentities, .selectedRemainingEquationsForInfinite,
          .infiniteDependentEquationBridge]
          .dependentEquations (by decide)
      intro premises
      have identitiesFromPremises := atomOfPremise context
        [.differentialIdentities, .selectedRemainingEquationsForInfinite,
          .infiniteDependentEquationBridge] premises
          .differentialIdentities .eulerLagrangeIdentities
            (by simp) (by rfl)
      have remainingFromPremises := atomOfPremise context
        [.differentialIdentities, .selectedRemainingEquationsForInfinite,
          .infiniteDependentEquationBridge] premises
          .selectedRemainingEquationsForInfinite
            .remainingEulerLagrangeEquationsForInfinite (by simp) (by rfl)
      have reductionFromPremises := atomOfPremise context
        [.differentialIdentities, .selectedRemainingEquationsForInfinite,
          .infiniteDependentEquationBridge] premises
          .infiniteDependentEquationBridge
            .infiniteDependentEquationReduction (by simp) (by rfl)
      exact atomClaim context .dependentEquations
        .dependentEulerLagrangeEquations (by rfl)
        (VariationalFramework.infinite_identities_make_euler_lagrange_equations_dependent
            context.framework context.problem context.infiniteGroup
              context.functionCount context.derivativeOrder
                identitiesFromPremises.1 reductionFromPremises
                  context.selectedHistory remainingFromPremises)
  have dependenciesCertified :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          infiniteEquationDependenceRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.infiniteForward]
    intro routeId routeMem
    simp at routeMem
    simpa [routeMem] using infiniteForwardCertificate
  exact
    certifyRoute context .infiniteEquationDependence
      infiniteEquationDependenceRoute (by rfl) dependenciesCertified stepsSound
        (by rfl) (by rfl) (by rfl)

theorem mixed_group_route_is_semantically_realized
    (context : SemanticContext Problem Group History)
    (mixed :
      context.framework.mixedContinuousGroup
        context.mixedGroup context.parameterCount
          context.functionCount context.derivativeOrder)
    (invariant :
      context.framework.invariantIntegralUnder
        context.problem context.mixedGroup)
    (calculation :
      context.framework.MixedGroupSeparationCalculation
        context.problem context.mixedGroup context.parameterCount
          context.functionCount context.derivativeOrder) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .mixedGroup := by
  have setupClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .mixedSetup
        (.atom .mixedGroupSetup) (by rfl) ⟨mixed, invariant⟩
  have calculationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .mixedCalculation
        (.atom .mixedSeparationCalculation) (by rfl) calculation
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom mixedGroupRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMixedSetup, .stateMixedCalculation,
        .separateMixedIndependentConsequences]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateMixedSetup
          .mixedSetup stepIdsNodup (by decide) setupClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateMixedCalculation
          .mixedCalculation stepIdsNodup (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .separateMixedIndependentConsequences
        [.mixedSetup, .mixedCalculation]
          .mixedIndependentConsequences (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.mixedSetup, .mixedCalculation] premises
          .mixedSetup .mixedGroupSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.mixedSetup, .mixedCalculation] premises
          .mixedCalculation .mixedSeparationCalculation
            (by simp) (by rfl)
      exact atomClaim context .mixedIndependentConsequences
        .mixedRelationsIdentitiesAndIndependence (by rfl)
        (context.framework
          |>.mixed_group_yields_relations_and_identities
            context.problem context.mixedGroup context.parameterCount
              context.functionCount context.derivativeOrder
                setupFromPremises.1 setupFromPremises.2
                  calculationFromPremises)
  exact
    certifyRoute context .mixedGroup mixedGroupRoute
      (by rfl) (emptyDependencies context mixedGroupRoute (by rfl))
        stepsSound (by rfl) (by rfl) (by rfl)

theorem hilbert_energy_route_is_semantically_realized
    (context : SemanticContext Problem Group History)
    (finite :
      context.framework.finiteContinuousGroup
        context.translationGroup context.parameterCount)
    (forward :
      context.framework.InfiniteExtensionMakesRelationsImproper
        context.problem context.translationGroup context.parameterCount)
    (converse :
      context.framework.ImproperRelationsReconstructInfiniteExtension
        context.problem context.translationGroup context.parameterCount)
    (translation :
      context.framework.translationGroup context.translationGroup)
    (invariant :
      context.framework.invariantIntegralUnder
        context.problem context.translationGroup)
    (identification :
      context.framework.TranslationEnergyIdentification
        context.problem context.translationGroup context.parameterCount)
    (noExtension :
      ¬context.framework.HasInfiniteInvariantExtension
        context.problem context.translationGroup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hilbertEnergy := by
  have setupClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .improperCriterionSetup
        (.atom .finiteImproperCriterionSetup)
        (by rfl) ⟨finite, invariant⟩
  have forwardClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .extensionToImproper
        (.atom .infiniteExtensionImproperCalculation) (by rfl) forward
  have converseClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .improperToExtension
        (.atom .improperReconstructionCalculation) (by rfl) converse
  have translationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .translationPremises
        (.atom .translationSetup)
        (by rfl) ⟨translation, finite, invariant⟩
  have identificationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .energyIdentification
        (.atom .translationEnergyIdentification) (by rfl) identification
  have noExtensionClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .absenceOfExtension
        (.atom .noInfiniteExtension) (by rfl) noExtension
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom hilbertEnergyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateImproperCriterionSetup,
        .stateExtensionImproperCalculation,
        .stateImproperReconstructionCalculation,
        .deriveImproperCriterion, .stateTranslationPremises,
        .identifyEnergyRelations, .deriveEnergyCriterion,
        .excludeInfiniteExtension, .deriveProperEnergyRelations]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateImproperCriterionSetup
          .improperCriterionSetup stepIdsNodup (by decide) setupClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateExtensionImproperCalculation
          .extensionToImproper stepIdsNodup (by decide) forwardClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .stateImproperReconstructionCalculation
          .improperToExtension stepIdsNodup (by decide) converseClaim
    · apply certifyPremiseAwareStep context .deriveImproperCriterion
        [.improperCriterionSetup, .extensionToImproper,
          .improperToExtension]
          .improperCriterion (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.improperCriterionSetup, .extensionToImproper,
          .improperToExtension] premises
          .improperCriterionSetup .finiteImproperCriterionSetup
            (by simp) (by rfl)
      have forwardFromPremises := atomOfPremise context
        [.improperCriterionSetup, .extensionToImproper,
          .improperToExtension] premises
          .extensionToImproper .infiniteExtensionImproperCalculation
            (by simp) (by rfl)
      have converseFromPremises := atomOfPremise context
        [.improperCriterionSetup, .extensionToImproper,
          .improperToExtension] premises
          .improperToExtension .improperReconstructionCalculation
            (by simp) (by rfl)
      exact atomClaim context .improperCriterion
        .improperIffInfiniteExtension (by rfl)
        (VariationalFramework.divergence_relations_are_improper_iff_infinite_extension_exists
            context.framework context.problem context.translationGroup
              context.parameterCount setupFromPremises.1
                setupFromPremises.2 forwardFromPremises
                  converseFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateTranslationPremises
          .translationPremises stepIdsNodup (by decide) translationClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .identifyEnergyRelations
          .energyIdentification stepIdsNodup
            (by decide) identificationClaim
    · apply certifyPremiseAwareStep context .deriveEnergyCriterion
        [.translationPremises, .energyIdentification,
          .extensionToImproper, .improperToExtension]
          .energyCriterion (by decide)
      intro premises
      have translationFromPremises := atomOfPremise context
        [.translationPremises, .energyIdentification,
          .extensionToImproper, .improperToExtension] premises
          .translationPremises .translationSetup (by simp) (by rfl)
      have identificationFromPremises := atomOfPremise context
        [.translationPremises, .energyIdentification,
          .extensionToImproper, .improperToExtension] premises
          .energyIdentification .translationEnergyIdentification
            (by simp) (by rfl)
      have forwardFromPremises := atomOfPremise context
        [.translationPremises, .energyIdentification,
          .extensionToImproper, .improperToExtension] premises
          .extensionToImproper .infiniteExtensionImproperCalculation
            (by simp) (by rfl)
      have converseFromPremises := atomOfPremise context
        [.translationPremises, .energyIdentification,
          .extensionToImproper, .improperToExtension] premises
          .improperToExtension .improperReconstructionCalculation
            (by simp) (by rfl)
      exact atomClaim context .energyCriterion
        .energyImproperIffInfiniteExtension (by rfl)
        (VariationalFramework.translation_energy_relations_are_improper_iff_infinite_extension_exists
            context.framework context.problem context.translationGroup
              context.parameterCount translationFromPremises.1
                translationFromPremises.2.1
                  translationFromPremises.2.2
                    identificationFromPremises forwardFromPremises
                      converseFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .excludeInfiniteExtension
          .absenceOfExtension stepIdsNodup (by decide) noExtensionClaim
    · apply certifyPremiseAwareStep context .deriveProperEnergyRelations
        [.energyCriterion, .absenceOfExtension]
          .properEnergy (by decide)
      intro premises
      have criterionFromPremises := atomOfPremise context
        [.energyCriterion, .absenceOfExtension] premises
          .energyCriterion .energyImproperIffInfiniteExtension
            (by simp) (by rfl)
      have absenceFromPremises := atomOfPremise context
        [.energyCriterion, .absenceOfExtension] premises
          .absenceOfExtension .noInfiniteExtension (by simp) (by rfl)
      exact atomClaim context .properEnergy .properEnergyRelations
        (by rfl)
        (VariationalFramework.no_infinite_extension_makes_translation_energy_relations_proper
            context.framework context.problem context.translationGroup
              context.parameterCount criterionFromPremises.1
                criterionFromPremises.2 absenceFromPremises)
  exact
    certifyRoute context .hilbertEnergy hilbertEnergyRoute
      (by rfl) (emptyDependencies context hilbertEnergyRoute (by rfl))
        stepsSound (by rfl) (by rfl) (by rfl)

theorem philosophy_bridge_route_is_semantically_realized
    (context : SemanticContext Problem Group History)
    (finiteForwardCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteForward)
    (multidimensional :
      context.framework.multidimensional context.problem)
    (onShellReduction :
      context.framework.FiniteOnShellReduction
        context.problem context.finiteGroup context.parameterCount)
    (conservationInterpretation :
      context.framework.MultidimensionalConservationInterpretation
        context.problem context.finiteGroup context.parameterCount) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .philosophyBridge := by
  have multidimensionalClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .bridgeMultidimensional
        (.atom .philosophyMultidimensionalScope)
        (by rfl) multidimensional
  have onShellClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .bridgeOnShell
        (.atom .philosophyOnShellReduction) (by rfl) onShellReduction
  have conservationInterpretationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .bridgeConservationInterpretation
        (.atom .philosophyConservationInterpretation)
        (by rfl) conservationInterpretation
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        philosophyBridgeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBridgeMultidimensionalScope, .stateBridgeOnShellReduction,
        .stateBridgeConservationInterpretation,
        .realizePhilosophyBridge]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateBridgeMultidimensionalScope
          .bridgeMultidimensional stepIdsNodup
            (by decide) multidimensionalClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateBridgeOnShellReduction
          .bridgeOnShell stepIdsNodup (by decide) onShellClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .stateBridgeConservationInterpretation
          .bridgeConservationInterpretation stepIdsNodup
            (by decide) conservationInterpretationClaim
    · apply certifyPremiseAwareStep context .realizePhilosophyBridge
        [.finiteRelations, .bridgeMultidimensional, .bridgeOnShell,
          .bridgeConservationInterpretation]
          .philosophyBridge (by decide)
      intro premises
      have relationsFromPremises := atomOfPremise context
        [.finiteRelations, .bridgeMultidimensional, .bridgeOnShell,
          .bridgeConservationInterpretation] premises
          .finiteRelations .finiteDivergenceRelations (by simp) (by rfl)
      have multidimensionalFromPremises := atomOfPremise context
        [.finiteRelations, .bridgeMultidimensional, .bridgeOnShell,
          .bridgeConservationInterpretation] premises
          .bridgeMultidimensional .philosophyMultidimensionalScope
            (by simp) (by rfl)
      have onShellFromPremises := atomOfPremise context
        [.finiteRelations, .bridgeMultidimensional, .bridgeOnShell,
          .bridgeConservationInterpretation] premises
          .bridgeOnShell .philosophyOnShellReduction (by simp) (by rfl)
      have interpretationFromPremises := atomOfPremise context
        [.finiteRelations, .bridgeMultidimensional, .bridgeOnShell,
          .bridgeConservationInterpretation] premises
          .bridgeConservationInterpretation
            .philosophyConservationInterpretation (by simp) (by rfl)
      exact atomClaim context .philosophyBridge
        .selectedPhilosophyNoetherBridge (by rfl)
        (context.framework
          |>.selected_finite_noether_route_realizes_philosophy_bridge
            context.problem context.finiteGroup context.parameterCount
              relationsFromPremises multidimensionalFromPremises
                onShellFromPremises interpretationFromPremises)
  have dependenciesCertified :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds philosophyBridgeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.finiteForward]
    intro routeId routeMem
    simp at routeMem
    simpa [routeMem] using finiteForwardCertificate
  exact
    certifyRoute context .philosophyBridge philosophyBridgeRoute
      (by rfl) dependenciesCertified stepsSound
        (by rfl) (by rfl) (by rfl)

/-- Raw paper-local inputs construct every Noether 1918 route in order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext Problem Group History)
    (finiteConditions :
      context.framework.FiniteForwardConditions
        context.problem context.finiteGroup context.parameterCount)
    (finiteVariation :
      context.framework.InvarianceVariationCalculation
        context.problem context.finiteGroup)
    (finiteCoefficient :
      context.framework.FiniteCoefficientCalculation
        context.problem context.finiteGroup context.parameterCount)
    (infiniteParameterConditions :
      context.framework.InfiniteParameterForwardConditions
        context.problem context.infiniteParameterGroup)
    (infiniteParameterVariation :
      context.framework.InvarianceVariationCalculation
        context.problem context.infiniteParameterGroup)
    (infiniteParameterCoefficient :
      context.framework.InfiniteParameterCoefficientCalculation
        context.problem context.infiniteParameterGroup)
    (infiniteParameterRelations :
      context.framework.hasInfiniteIndependentDivergenceRelationFamily
        context.problem context.infiniteParameterGroup)
    (infiniteParameterIntegrate :
      context.framework.infiniteParameterRelationsIntegrateToGroup
        context.problem context.infiniteParameterGroup)
    (infiniteParameterAdmissible :
      context.framework.infiniteParameterReconstructionAdmissible
        context.problem context.infiniteParameterGroup)
    (infiniteParameterConverseCalculation :
      context.framework.InfiniteParameterConverseCalculation
        context.problem context.infiniteParameterGroup)
    (finiteConverseRelations :
      context.framework.hasIndependentDivergenceRelations
        context.problem context.finiteGroup context.parameterCount)
    (finiteIntegrate :
      context.framework.finiteRelationsIntegrateToGroup
        context.problem context.finiteGroup context.parameterCount)
    (finiteAdmissible :
      context.framework.finiteReconstructionAdmissible
        context.problem context.finiteGroup)
    (finiteConverseCalculation :
      context.framework.FiniteConverseCalculation
        context.problem context.finiteGroup context.parameterCount)
    (infiniteConditions :
      context.framework.InfiniteForwardConditions
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder)
    (infiniteVariation :
      context.framework.InvarianceVariationCalculation
        context.problem context.infiniteGroup)
    (arbitraryFunctionCalculation :
      context.framework.InfiniteArbitraryFunctionCalculation
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder)
    (converseIdentities :
      context.framework.hasEulerLagrangeIdentities
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder)
    (infiniteIntegrate :
      context.framework.infiniteIdentitiesIntegrateToGroup
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder)
    (infiniteAdmissible :
      context.framework.infiniteReconstructionAdmissible
        context.problem context.infiniteGroup)
    (infiniteConverseCalculation :
      context.framework.InfiniteConverseCalculation
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder)
    (finiteOnShellReduction :
      context.framework.FiniteOnShellReduction
        context.problem context.finiteGroup context.parameterCount)
    (selectedOnShell :
      context.framework.onShell context.problem context.selectedHistory)
    (fieldBalanceReduction :
      context.framework.FiniteFieldEquationBalanceReduction
        context.problem context.finiteGroup context.parameterCount)
    (fieldEquations :
      context.framework.eulerExpressionsIdentifiedWithFieldEquations
        context.problem context.selectedHistory)
    (multidimensional :
      context.framework.multidimensional context.problem)
    (multidimensionalInterpretation :
      context.framework.MultidimensionalConservationInterpretation
        context.problem context.finiteGroup context.parameterCount)
    (oneDimensional :
      context.framework.oneDimensional context.problem)
    (firstIntegralReduction :
      context.framework.OneDimensionalReduction
        context.problem context.finiteGroup context.parameterCount)
    (remainingEquations :
      context.framework.remainingEulerLagrangeEquationsHold
        context.problem context.infiniteGroup context.selectedHistory
          context.functionCount)
    (infiniteDependentReduction :
      context.framework.InfiniteDependentEquationReduction
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder)
    (mixed :
      context.framework.mixedContinuousGroup
        context.mixedGroup context.parameterCount
          context.functionCount context.derivativeOrder)
    (mixedInvariant :
      context.framework.invariantIntegralUnder
        context.problem context.mixedGroup)
    (mixedCalculation :
      context.framework.MixedGroupSeparationCalculation
        context.problem context.mixedGroup context.parameterCount
          context.functionCount context.derivativeOrder)
    (translationFinite :
      context.framework.finiteContinuousGroup
        context.translationGroup context.parameterCount)
    (extensionImproperCalculation :
      context.framework.InfiniteExtensionMakesRelationsImproper
        context.problem context.translationGroup context.parameterCount)
    (improperReconstructionCalculation :
      context.framework.ImproperRelationsReconstructInfiniteExtension
        context.problem context.translationGroup context.parameterCount)
    (translation :
      context.framework.translationGroup context.translationGroup)
    (translationInvariant :
      context.framework.invariantIntegralUnder
        context.problem context.translationGroup)
    (energyIdentification :
      context.framework.TranslationEnergyIdentification
        context.problem context.translationGroup context.parameterCount)
    (noInfiniteExtension :
      ¬context.framework.HasInfiniteInvariantExtension
        context.problem context.translationGroup)
    (bridgeMultidimensional :
      context.framework.multidimensional context.problem)
    (bridgeOnShellReduction :
      context.framework.FiniteOnShellReduction
        context.problem context.finiteGroup context.parameterCount)
    (bridgeConservationInterpretation :
      context.framework.MultidimensionalConservationInterpretation
        context.problem context.finiteGroup context.parameterCount) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have finiteForwardCertificate :=
    finite_forward_route_is_semantically_realized context
      finiteConditions finiteVariation finiteCoefficient
  have infiniteParameterForwardCertificate :=
    infinite_parameter_forward_route_is_semantically_realized context
      infiniteParameterConditions infiniteParameterVariation
        infiniteParameterCoefficient
  have infiniteParameterConverseCertificate :=
    infinite_parameter_converse_route_is_semantically_realized context
      infiniteParameterRelations infiniteParameterIntegrate
        infiniteParameterAdmissible infiniteParameterConverseCalculation
  have finiteConverseCertificate :=
    finite_converse_route_is_semantically_realized context
      finiteConverseRelations finiteIntegrate finiteAdmissible
        finiteConverseCalculation
  have infiniteForwardCertificate :=
    infinite_forward_route_is_semantically_realized context
      infiniteConditions infiniteVariation arbitraryFunctionCalculation
  have infiniteConverseCertificate :=
    infinite_converse_route_is_semantically_realized context
      converseIdentities infiniteIntegrate infiniteAdmissible
        infiniteConverseCalculation
  have finiteOnShellCertificate :=
    finite_on_shell_divergence_route_is_semantically_realized context
      finiteForwardCertificate finiteOnShellReduction selectedOnShell
  have fieldEquationBalanceCertificate :=
    finite_field_equation_balance_route_is_semantically_realized context
      finiteForwardCertificate fieldBalanceReduction fieldEquations
  have multidimensionalCertificate :=
    multidimensional_conservation_route_is_semantically_realized context
      finiteForwardCertificate finiteOnShellCertificate multidimensional
        multidimensionalInterpretation
  have oneDimensionalCertificate :=
    one_dimensional_first_integrals_route_is_semantically_realized context
      finiteForwardCertificate finiteOnShellCertificate oneDimensional
        firstIntegralReduction
  have infiniteDependenceCertificate :=
    infinite_equation_dependence_route_is_semantically_realized context
      infiniteForwardCertificate remainingEquations infiniteDependentReduction
  have mixedCertificate :=
    mixed_group_route_is_semantically_realized context
      mixed mixedInvariant mixedCalculation
  have hilbertCertificate :=
    hilbert_energy_route_is_semantically_realized context translationFinite
      extensionImproperCalculation improperReconstructionCalculation
        translation translationInvariant energyIdentification
          noInfiniteExtension
  have bridgeCertificate :=
    philosophy_bridge_route_is_semantically_realized context
      finiteForwardCertificate bridgeMultidimensional bridgeOnShellReduction
        bridgeConservationInterpretation
  intro routeId _
  cases routeId with
  | finiteForward => exact finiteForwardCertificate
  | infiniteParameterForward => exact infiniteParameterForwardCertificate
  | infiniteParameterConverse => exact infiniteParameterConverseCertificate
  | finiteConverse => exact finiteConverseCertificate
  | infiniteForward => exact infiniteForwardCertificate
  | infiniteConverse => exact infiniteConverseCertificate
  | finiteOnShellDivergence => exact finiteOnShellCertificate
  | finiteFieldEquationBalance => exact fieldEquationBalanceCertificate
  | multidimensionalConservation => exact multidimensionalCertificate
  | oneDimensionalFirstIntegrals => exact oneDimensionalCertificate
  | infiniteEquationDependence => exact infiniteDependenceCertificate
  | mixedGroup => exact mixedCertificate
  | hilbertEnergy => exact hilbertCertificate
  | philosophyBridge => exact bridgeCertificate

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext Problem Group History)
    (finiteConditions :
      context.framework.FiniteForwardConditions
        context.problem context.finiteGroup context.parameterCount)
    (finiteVariation :
      context.framework.InvarianceVariationCalculation
        context.problem context.finiteGroup)
    (finiteCoefficient :
      context.framework.FiniteCoefficientCalculation
        context.problem context.finiteGroup context.parameterCount)
    (infiniteParameterConditions :
      context.framework.InfiniteParameterForwardConditions
        context.problem context.infiniteParameterGroup)
    (infiniteParameterVariation :
      context.framework.InvarianceVariationCalculation
        context.problem context.infiniteParameterGroup)
    (infiniteParameterCoefficient :
      context.framework.InfiniteParameterCoefficientCalculation
        context.problem context.infiniteParameterGroup)
    (infiniteParameterRelations :
      context.framework.hasInfiniteIndependentDivergenceRelationFamily
        context.problem context.infiniteParameterGroup)
    (infiniteParameterIntegrate :
      context.framework.infiniteParameterRelationsIntegrateToGroup
        context.problem context.infiniteParameterGroup)
    (infiniteParameterAdmissible :
      context.framework.infiniteParameterReconstructionAdmissible
        context.problem context.infiniteParameterGroup)
    (infiniteParameterConverseCalculation :
      context.framework.InfiniteParameterConverseCalculation
        context.problem context.infiniteParameterGroup)
    (finiteConverseRelations :
      context.framework.hasIndependentDivergenceRelations
        context.problem context.finiteGroup context.parameterCount)
    (finiteIntegrate :
      context.framework.finiteRelationsIntegrateToGroup
        context.problem context.finiteGroup context.parameterCount)
    (finiteAdmissible :
      context.framework.finiteReconstructionAdmissible
        context.problem context.finiteGroup)
    (finiteConverseCalculation :
      context.framework.FiniteConverseCalculation
        context.problem context.finiteGroup context.parameterCount)
    (infiniteConditions :
      context.framework.InfiniteForwardConditions
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder)
    (infiniteVariation :
      context.framework.InvarianceVariationCalculation
        context.problem context.infiniteGroup)
    (arbitraryFunctionCalculation :
      context.framework.InfiniteArbitraryFunctionCalculation
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder)
    (converseIdentities :
      context.framework.hasEulerLagrangeIdentities
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder)
    (infiniteIntegrate :
      context.framework.infiniteIdentitiesIntegrateToGroup
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder)
    (infiniteAdmissible :
      context.framework.infiniteReconstructionAdmissible
        context.problem context.infiniteGroup)
    (infiniteConverseCalculation :
      context.framework.InfiniteConverseCalculation
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder)
    (finiteOnShellReduction :
      context.framework.FiniteOnShellReduction
        context.problem context.finiteGroup context.parameterCount)
    (selectedOnShell :
      context.framework.onShell context.problem context.selectedHistory)
    (fieldBalanceReduction :
      context.framework.FiniteFieldEquationBalanceReduction
        context.problem context.finiteGroup context.parameterCount)
    (fieldEquations :
      context.framework.eulerExpressionsIdentifiedWithFieldEquations
        context.problem context.selectedHistory)
    (multidimensional :
      context.framework.multidimensional context.problem)
    (multidimensionalInterpretation :
      context.framework.MultidimensionalConservationInterpretation
        context.problem context.finiteGroup context.parameterCount)
    (oneDimensional :
      context.framework.oneDimensional context.problem)
    (firstIntegralReduction :
      context.framework.OneDimensionalReduction
        context.problem context.finiteGroup context.parameterCount)
    (remainingEquations :
      context.framework.remainingEulerLagrangeEquationsHold
        context.problem context.infiniteGroup context.selectedHistory
          context.functionCount)
    (infiniteDependentReduction :
      context.framework.InfiniteDependentEquationReduction
        context.problem context.infiniteGroup
          context.functionCount context.derivativeOrder)
    (mixed :
      context.framework.mixedContinuousGroup
        context.mixedGroup context.parameterCount
          context.functionCount context.derivativeOrder)
    (mixedInvariant :
      context.framework.invariantIntegralUnder
        context.problem context.mixedGroup)
    (mixedCalculation :
      context.framework.MixedGroupSeparationCalculation
        context.problem context.mixedGroup context.parameterCount
          context.functionCount context.derivativeOrder)
    (translationFinite :
      context.framework.finiteContinuousGroup
        context.translationGroup context.parameterCount)
    (extensionImproperCalculation :
      context.framework.InfiniteExtensionMakesRelationsImproper
        context.problem context.translationGroup context.parameterCount)
    (improperReconstructionCalculation :
      context.framework.ImproperRelationsReconstructInfiniteExtension
        context.problem context.translationGroup context.parameterCount)
    (translation :
      context.framework.translationGroup context.translationGroup)
    (translationInvariant :
      context.framework.invariantIntegralUnder
        context.problem context.translationGroup)
    (energyIdentification :
      context.framework.TranslationEnergyIdentification
        context.problem context.translationGroup context.parameterCount)
    (noInfiniteExtension :
      ¬context.framework.HasInfiniteInvariantExtension
        context.problem context.translationGroup)
    (bridgeMultidimensional :
      context.framework.multidimensional context.problem)
    (bridgeOnShellReduction :
      context.framework.FiniteOnShellReduction
        context.problem context.finiteGroup context.parameterCount)
    (bridgeConservationInterpretation :
      context.framework.MultidimensionalConservationInterpretation
        context.problem context.finiteGroup context.parameterCount) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context finiteConditions
      finiteVariation finiteCoefficient infiniteParameterConditions
        infiniteParameterVariation infiniteParameterCoefficient
          infiniteParameterRelations infiniteParameterIntegrate
            infiniteParameterAdmissible infiniteParameterConverseCalculation
              finiteConverseRelations finiteIntegrate finiteAdmissible
                finiteConverseCalculation infiniteConditions infiniteVariation
                  arbitraryFunctionCalculation converseIdentities
                    infiniteIntegrate infiniteAdmissible
                      infiniteConverseCalculation finiteOnShellReduction
                        selectedOnShell fieldBalanceReduction fieldEquations
                          multidimensional multidimensionalInterpretation
                            oneDimensional firstIntegralReduction
                              remainingEquations infiniteDependentReduction
                                mixed mixedInvariant mixedCalculation
                                  translationFinite extensionImproperCalculation
                                    improperReconstructionCalculation translation
                                      translationInvariant energyIdentification
                                        noInfiniteExtension
                                          bridgeMultidimensional
                                            bridgeOnShellReduction
                                              bridgeConservationInterpretation
  intro routeId
  exact routesCertified routeId (by cases routeId <;> native_decide)

end SemanticContext

end PhysicsLogic.Papers.Noether1918
