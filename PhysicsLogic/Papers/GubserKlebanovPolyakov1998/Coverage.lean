import PhysicsLogic.Papers.GubserKlebanovPolyakov1998
import PhysicsLogic.Papers.GubserKlebanovPolyakov1998.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Gubser-Klebanov-Polyakov 1998

Every source-map atom is interpreted in the paper-local correlator semantics.
Each named route is certified from explicit proposal, calculation,
approximation, evidence, expectation, and open-obligation hypotheses. A
premise-bearing source-map step can only use the checked ClaimsHold bundle
declared for that step.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.GubserKlebanovPolyakov1998

open PhysicsLogic.Logic

universe
  uSource uOperator uBulkField uBulkSolution uVariation
  uBoundaryPoint uAsymptoticVector

structure SemanticContext
    (Source : Type uSource)
    (Operator : Type uOperator)
    (BulkField : Type uBulkField)
    (BulkSolution : Type uBulkSolution)
    (Variation : Type uVariation)
    (BoundaryPoint : Type uBoundaryPoint)
    (AsymptoticVector : Type uAsymptoticVector) where
  framework :
    CorrelatorFramework
      Source Operator BulkField BulkSolution Variation
        BoundaryPoint AsymptoticVector
  selectedVector : AsymptoticVector
  selectedLevel : Nat
  selectedVariation : Variation

namespace SemanticContext

variable
  {Source : Type uSource}
  {Operator : Type uOperator}
  {BulkField : Type uBulkField}
  {BulkSolution : Type uBulkSolution}
  {Variation : Type uVariation}
  {BoundaryPoint : Type uBoundaryPoint}
  {AsymptoticVector : Type uAsymptoticVector}

/--
The source-map route follows the paper's selected massless scalar source and
its regular bulk extension. Keeping that pair fixed prevents a certificate
for an unrelated source from being reused in the scalar and massive routes.
-/
def SelectedBoundaryDictionary
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector) : Prop :=
  context.framework.D3NearHorizonSetup ∧
    (context.framework.toBoundaryGeneratingFunctionalContext
          context.framework.masslessScalarSource
            context.framework.masslessScalarSolution).FullBoundaryDictionaryAt
        (context.framework.boundaryGeneratingFunctionalModel
          context.framework.masslessScalarSource
            context.framework.masslessScalarSolution)

def SelectedBoundaryConformalSymmetry
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector) : Prop :=
  context.framework.preservesAsymptoticBoundaryConditions
      context.selectedVector →
    context.framework.boundaryPartSolvesConformalKillingEquation
        context.selectedVector ∧
      context.framework.inducesBoundaryConformalTransformation
        context.selectedVector

def SelectedMasslessTwoPointResult
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector) : Prop :=
  context.SelectedBoundaryDictionary ∧
    context.framework.fieldCouplesToOperator
        context.framework.masslessScalarField
        context.framework.masslessScalarOperator ∧
      context.framework.momentumNonanalyticPower
          context.framework.masslessScalarOperator = 4 ∧
        context.framework.operatorDimension
            context.framework.masslessScalarOperator = 4 ∧
          context.framework.positionSpaceDecayPower
              context.framework.masslessScalarOperator = 8 ∧
            context.framework.operatorProtectedAtStrongCoupling
              context.framework.masslessScalarOperator ∧
              context.framework.actionSupportsCorrelatorOrder
                context.framework.masslessScalarSource 2 ∧
                ¬context.framework.actionSupportsCorrelatorOrder
                  context.framework.masslessScalarSource 3 ∧
                  context.framework.EquationTwentyMasslessTwoPointNonanalyticValueAt ∧
                    context.framework.EquationTwentyTwoPositionSpaceTwoPointScalingValueAt

def SelectedStressTensorResult
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector) : Prop :=
  context.SelectedBoundaryConformalSymmetry ∧
    context.framework.StressTensorCentralChargeResult

def SelectedPartialWaveResult
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector) : Prop :=
  context.SelectedBoundaryDictionary ∧
    ∀ angularMomentum,
      context.framework.operatorDimension
          (context.framework.partialWaveOperator angularMomentum) =
        context.framework.operatorBareDimension
          (context.framework.partialWaveOperator angularMomentum) ∧
      context.framework.operatorDimension
          (context.framework.partialWaveOperator angularMomentum) =
        4 + angularMomentum ∧
      context.framework.operatorProtectedAtStrongCoupling
        (context.framework.partialWaveOperator angularMomentum)

def SelectedMassiveStringPrediction
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector) : Prop :=
  context.SelectedBoundaryDictionary ∧
    context.framework.operatorDimension
        (context.framework.massiveStringOperator context.selectedLevel) =
      2 + context.framework.MassiveRadialIndex context.selectedLevel ∧
      context.framework.operatorDimension
        (context.framework.massiveStringOperator context.selectedLevel) =
      context.framework.StrongCouplingLeadingDimension
        context.selectedLevel ∧
        context.framework.EquationsMassiveStringFormulaBundleAt

def interpretAtom
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector) :
    Atom → Prop
  | .d3NearHorizonSetup =>
      context.framework.D3NearHorizonSetup
  | .boundarySourceSetup =>
      context.framework.BoundarySourceSetup
        context.framework.masslessScalarSource
          context.framework.masslessScalarSolution
  | .generatingFunctionalProposal =>
      context.framework.GeneratingFunctionalProposalAt
        context.framework.masslessScalarSource
          context.framework.masslessScalarSolution
  | .sourceGeneratesConnectedCorrelators =>
      context.framework.SourceGeneratesConnectedCorrelators
        context.framework.masslessScalarSource
  | .functionalDifferentiationCalculation =>
      context.framework.FunctionalDifferentiationCalculation
  | .sharedBoundaryDictionary =>
      context.SelectedBoundaryDictionary
  | .leadingLargeNSupergravityScope =>
      context.framework.LeadingLargeNSupergravityScope
  | .controlledCorrelatorApproximation =>
      (context.framework.correlatorApproximationContext
          context.framework.masslessScalarSource
            context.framework.masslessScalarSolution)
        |>.ControlledApproximation
          .classicalSupergravity .strongCouplingGaugeTheory
          .leadingLargeNStrongCoupling (fun _ => True) ()

  | .asymptoticSymmetryCalculation =>
      context.framework.AsymptoticConformalSymmetryCalculation
  | .boundaryConformalSymmetry =>
      context.SelectedBoundaryConformalSymmetry

  | .minimalMasslessScalarSetup =>
      context.framework.MinimalMasslessScalarSetup
  | .masslessScalarFluxCalculation =>
      context.framework.MasslessScalarFluxCalculation
  | .masslessScalarFormula =>
      context.framework
        |>.EquationsTwentyThroughTwentyTwoMasslessScalarFormulaBundleAt
  | .quadraticMasslessActionScope =>
      context.framework.QuadraticMasslessActionScope
  | .masslessTwoPointScaling =>
      context.SelectedMasslessTwoPointResult

  | .stressTensorSetup =>
      context.framework.StressTensorSetup
  | .gravitonMinimalScalarIdentification =>
      context.framework.GravitonMinimalScalarIdentification
  | .stressTensorNormalizationCalculation =>
      context.framework.StressTensorNormalizationCalculation
  | .absorptionComparison =>
      context.framework.StressTensorAbsorptionComparison
  | .stressTensorCentralCharge =>
      context.SelectedStressTensorResult

  | .higherPartialWaveCalculation =>
      context.framework.HigherPartialWaveCalculation
  | .protectedPartialWaveDimensions =>
      context.SelectedPartialWaveResult

  | .massiveStringWaveCalculation =>
      context.framework.MassiveStringWaveCalculation
  | .massiveStringSourceFormula =>
      context.framework.EquationsMassiveStringFormulaBundleAt
  | .strongCouplingDimensionApproximation =>
      context.framework.StrongCouplingDimensionApproximation
  | .selectedLevelModerate =>
      context.framework.moderatelyExcited context.selectedLevel
  | .selectedLevelAsymptoticAccurate =>
      context.framework.strongCouplingAsymptoticAccurateAt
        context.selectedLevel
  | .massiveStringDimensionPrediction =>
      context.SelectedMassiveStringPrediction

  | .massiveStateScopeAssessment =>
      context.framework.MassiveStateScopeAssessment
  | .futureProgramAssessment =>
      context.framework.FutureProgramAssessment
  | .massiveLegFactorObligation =>
      ¬context.framework.legFactorIssueResolvedAt
        context.framework.beyondLinearScopeLevel
  | .arbitraryExcitationExcluded =>
      ¬context.framework.linearizedBulkDescriptionReliableAt
          context.framework.beyondLinearScopeLevel ∧
        ¬context.framework.moderatelyExcited
          context.framework.beyondLinearScopeLevel
  | .higherPointCalculationDeferred =>
      ¬context.framework.actionSupportsCorrelatorOrder
          context.framework.masslessScalarSource 3 ∧
        ¬context.framework.massiveThreePointFunctionsCalculatedAt
          context.framework.beyondLinearScopeLevel
  | .universalMasslessProtectionExpected =>
      ∀ operator,
        context.framework.isMasslessVertexOperator operator →
          context.framework.authorExpectsMasslessVertexOperatorProtected
            operator
  | .supercurrentMultipletExtensionExpected =>
      context.framework.authorExpectsSupercurrentMultipletExtensionFor
        context.framework.stressTensorOperator

def interpretFormula
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector)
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
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector)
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
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector)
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
      (by decide) dependencies stepsSound derivable noReductio
        outputsAvailable

theorem boundary_dictionary_route_is_semantically_realized
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector)
    (nearHorizon : context.framework.D3NearHorizonSetup)
    (sourceSetup :
      context.framework.BoundarySourceSetup
        context.framework.masslessScalarSource
          context.framework.masslessScalarSolution)
    (proposal :
      context.framework.GeneratingFunctionalProposalAt
        context.framework.masslessScalarSource
          context.framework.masslessScalarSolution)
    (generates :
      context.framework.SourceGeneratesConnectedCorrelators
        context.framework.masslessScalarSource)
    (differentiation :
      context.framework.FunctionalDifferentiationCalculation)
    (scope : context.framework.LeadingLargeNSupergravityScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryDictionary := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        boundaryDictionaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateD3Setup, .stateBoundarySourceSetup,
       .proposeFunctionalEquality, .stateSourceGeneratingRole,
       .stateDifferentiationCalculation, .deriveSharedBoundaryDictionary,
       .stateLargeNScope, .deriveControlledApproximation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateD3Setup .d3Setup
        (by decide)
        (atomClaim context .d3Setup .d3NearHorizonSetup (by rfl)
          nearHorizon)
    · exact certifyPremiseFreeStep context .stateBoundarySourceSetup
        .sourceSetup (by decide)
        (atomClaim context .sourceSetup .boundarySourceSetup (by rfl)
          sourceSetup)
    · exact certifyPremiseFreeStep context .proposeFunctionalEquality
        .functionalProposal (by decide)
        (atomClaim context .functionalProposal
          .generatingFunctionalProposal (by rfl) proposal)
    · exact certifyPremiseFreeStep context .stateSourceGeneratingRole
        .sourceGeneration (by decide)
        (atomClaim context .sourceGeneration
          .sourceGeneratesConnectedCorrelators (by rfl) generates)
    · exact certifyPremiseFreeStep context
        .stateDifferentiationCalculation .differentiationCalculation
        (by decide)
        (atomClaim context .differentiationCalculation
          .functionalDifferentiationCalculation (by rfl) differentiation)
    · apply certifyPremiseAwareStep context .deriveSharedBoundaryDictionary
        [.d3Setup, .functionalProposal, .sourceGeneration,
          .differentiationCalculation] .boundaryDictionary (by decide)
      intro premises
      have nearHorizonFromPremises := atomOfPremise context
        [.d3Setup, .functionalProposal, .sourceGeneration,
          .differentiationCalculation] premises .d3Setup
            .d3NearHorizonSetup (by simp) (by rfl)
      have proposalFromPremises := atomOfPremise context
        [.d3Setup, .functionalProposal, .sourceGeneration,
          .differentiationCalculation] premises .functionalProposal
            .generatingFunctionalProposal (by simp) (by rfl)
      have generatesFromPremises := atomOfPremise context
        [.d3Setup, .functionalProposal, .sourceGeneration,
          .differentiationCalculation] premises .sourceGeneration
            .sourceGeneratesConnectedCorrelators (by simp) (by rfl)
      have differentiationFromPremises := atomOfPremise context
        [.d3Setup, .functionalProposal, .sourceGeneration,
          .differentiationCalculation] premises .differentiationCalculation
            .functionalDifferentiationCalculation (by simp) (by rfl)
      exact atomClaim context .boundaryDictionary .sharedBoundaryDictionary
        (by rfl)
        ⟨nearHorizonFromPremises,
          context.framework.proposed_boundary_action_computes_connected_correlators
            context.framework.masslessScalarSource
              context.framework.masslessScalarSolution
                ⟨context.selectedVariation⟩ proposalFromPremises
                  generatesFromPremises differentiationFromPremises⟩
    · exact certifyPremiseFreeStep context .stateLargeNScope .largeNScope
        (by decide)
        (atomClaim context .largeNScope .leadingLargeNSupergravityScope
          (by rfl) scope)
    · apply certifyPremiseAwareStep context .deriveControlledApproximation
        [.boundaryDictionary, .largeNScope] .controlledApproximation
          (by decide)
      intro premises
      have dictionary := atomOfPremise context
        [.boundaryDictionary, .largeNScope] premises .boundaryDictionary
          .sharedBoundaryDictionary (by simp) (by rfl)
      have scopeFromPremises := atomOfPremise context
        [.boundaryDictionary, .largeNScope] premises .largeNScope
          .leadingLargeNSupergravityScope (by simp) (by rfl)
      have computed :=
        context.framework.toBoundaryGeneratingFunctionalContext
            context.framework.masslessScalarSource
              context.framework.masslessScalarSolution
          |>.established_boundary_dictionary_exposes_computed_correlators
            dictionary.2
      exact atomClaim context .controlledApproximation
        .controlledCorrelatorApproximation (by rfl)
        (context.framework.boundary_action_realizes_controlled_correlator_approximation
          context.framework.masslessScalarSource
            context.framework.masslessScalarSolution scopeFromPremises
              computed context.selectedVariation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds boundaryDictionaryRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .boundaryDictionary boundaryDictionaryRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem asymptotic_symmetry_route_is_semantically_realized
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector)
    (calculation :
      context.framework.AsymptoticConformalSymmetryCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .asymptoticSymmetry := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        asymptoticSymmetryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAsymptoticCalculation, .deriveBoundaryConformalSymmetry]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateAsymptoticCalculation
        .asymptoticCalculation (by decide)
        (atomClaim context .asymptoticCalculation
          .asymptoticSymmetryCalculation (by rfl) calculation)
    · apply certifyPremiseAwareStep context
        .deriveBoundaryConformalSymmetry [.asymptoticCalculation]
          .conformalSymmetry (by decide)
      intro premises
      have calculationFromPremises := atomOfPremise context
        [.asymptoticCalculation] premises .asymptoticCalculation
          .asymptoticSymmetryCalculation (by simp) (by rfl)
      exact atomClaim context .conformalSymmetry .boundaryConformalSymmetry
        (by rfl)
        (context.framework
          |>.permitted_bulk_diffeomorphisms_induce_boundary_conformal_symmetry
            calculationFromPremises context.selectedVector)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds asymptoticSymmetryRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .asymptoticSymmetry asymptoticSymmetryRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem massless_scalar_route_is_semantically_realized
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector)
    (boundaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryDictionary)
    (setup : context.framework.MinimalMasslessScalarSetup)
    (calculation : context.framework.MasslessScalarFluxCalculation)
    (scope : context.framework.QuadraticMasslessActionScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .masslessScalar := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        masslessScalarRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMasslessSetup, .stateMasslessFluxCalculation,
       .deriveMasslessFluxFormula, .stateQuadraticScope,
       .deriveMasslessTwoPointScaling]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMasslessSetup
        .masslessSetup (by decide)
        (atomClaim context .masslessSetup .minimalMasslessScalarSetup
          (by rfl) setup)
    · exact certifyPremiseFreeStep context .stateMasslessFluxCalculation
        .masslessCalculation (by decide)
        (atomClaim context .masslessCalculation
          .masslessScalarFluxCalculation (by rfl) calculation)
    · apply certifyPremiseAwareStep context .deriveMasslessFluxFormula
        [.masslessCalculation] .masslessFormula (by decide)
      intro premises
      have calculationFromPremises := atomOfPremise context
        [.masslessCalculation] premises .masslessCalculation
          .masslessScalarFluxCalculation (by simp) (by rfl)
      exact atomClaim context .masslessFormula .masslessScalarFormula
        (by rfl)
        (context.framework
          |>.massless_scalar_flux_calculation_retains_equations_twenty_through_twenty_two
            calculationFromPremises)
    · exact certifyPremiseFreeStep context .stateQuadraticScope
        .quadraticScope (by decide)
        (atomClaim context .quadraticScope .quadraticMasslessActionScope
          (by rfl) scope)
    · apply certifyPremiseAwareStep context
        .deriveMasslessTwoPointScaling
        [.boundaryDictionary, .masslessSetup, .masslessCalculation,
          .masslessFormula, .quadraticScope] .masslessResult (by decide)
      intro premises
      have dictionary := atomOfPremise context
        [.boundaryDictionary, .masslessSetup, .masslessCalculation,
          .masslessFormula, .quadraticScope] premises .boundaryDictionary
            .sharedBoundaryDictionary (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.boundaryDictionary, .masslessSetup, .masslessCalculation,
          .masslessFormula, .quadraticScope] premises .masslessSetup
            .minimalMasslessScalarSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.boundaryDictionary, .masslessSetup, .masslessCalculation,
          .masslessFormula, .quadraticScope] premises .masslessCalculation
            .masslessScalarFluxCalculation (by simp) (by rfl)
      have formulasFromPremises := atomOfPremise context
        [.boundaryDictionary, .masslessSetup, .masslessCalculation,
          .masslessFormula, .quadraticScope] premises .masslessFormula
            .masslessScalarFormula (by simp) (by rfl)
      have scopeFromPremises := atomOfPremise context
        [.boundaryDictionary, .masslessSetup, .masslessCalculation,
          .masslessFormula, .quadraticScope] premises .quadraticScope
            .quadraticMasslessActionScope (by simp) (by rfl)
      exact atomClaim context .masslessResult .masslessTwoPointScaling
        (by rfl)
        ⟨dictionary,
          context.framework.massless_scalar_boundary_flux_fixes_two_point_scaling
            setupFromPremises calculationFromPremises formulasFromPremises
              scopeFromPremises⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds masslessScalarRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.boundaryDictionary]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact boundaryCertificate
  exact
    certifyRoute context .masslessScalar masslessScalarRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem stress_tensor_route_is_semantically_realized
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector)
    (boundaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryDictionary)
    (symmetryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .asymptoticSymmetry)
    (masslessCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .masslessScalar)
    (stressSetup : context.framework.StressTensorSetup)
    (identification :
      context.framework.GravitonMinimalScalarIdentification)
    (normalization :
      context.framework.StressTensorNormalizationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stressTensor := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        stressTensorRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStressSetup, .identifyGravitonWithMinimalScalar,
       .stateStressNormalization, .deriveCentralCharge]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateStressSetup
        .stressSetup (by decide)
        (atomClaim context .stressSetup .stressTensorSetup
          (by rfl) stressSetup)
    · exact certifyPremiseFreeStep context
        .identifyGravitonWithMinimalScalar .gravitonIdentification
        (by decide)
        (atomClaim context .gravitonIdentification
          .gravitonMinimalScalarIdentification (by rfl) identification)
    · exact certifyPremiseFreeStep context .stateStressNormalization
        .stressNormalization (by decide)
        (atomClaim context .stressNormalization
          .stressTensorNormalizationCalculation (by rfl) normalization)
    · apply certifyPremiseAwareStep context .deriveCentralCharge
        [.conformalSymmetry, .masslessResult, .stressSetup,
          .gravitonIdentification, .stressNormalization]
        .centralChargeResult (by decide)
      intro premises
      have conformal := atomOfPremise context
        [.conformalSymmetry, .masslessResult, .stressSetup,
          .gravitonIdentification, .stressNormalization]
        premises .conformalSymmetry .boundaryConformalSymmetry
          (by simp) (by rfl)
      have massless := atomOfPremise context
        [.conformalSymmetry, .masslessResult, .stressSetup,
          .gravitonIdentification, .stressNormalization]
        premises .masslessResult .masslessTwoPointScaling
          (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.conformalSymmetry, .masslessResult, .stressSetup,
          .gravitonIdentification, .stressNormalization]
        premises .stressSetup .stressTensorSetup (by simp) (by rfl)
      have identificationFromPremises := atomOfPremise context
        [.conformalSymmetry, .masslessResult, .stressSetup,
          .gravitonIdentification, .stressNormalization]
        premises .gravitonIdentification
          .gravitonMinimalScalarIdentification (by simp) (by rfl)
      have normalizationFromPremises := atomOfPremise context
        [.conformalSymmetry, .masslessResult, .stressSetup,
          .gravitonIdentification, .stressNormalization]
        premises .stressNormalization
          .stressTensorNormalizationCalculation (by simp) (by rfl)
      rcases massless with
        ⟨_dictionary, _coupling, momentum, _dimension, decay,
          _protected, _twoPoint, _notThreePoint, _nonanalyticFormula,
          _positionFormula⟩
      have central :
          context.framework.StressTensorCentralChargeResult :=
        ⟨setupFromPremises.2.2.2.2,
          identificationFromPremises.1.trans momentum,
          identificationFromPremises.2.trans decay,
          normalizationFromPremises⟩
      exact atomClaim context .centralChargeResult
        .stressTensorCentralCharge (by rfl) ⟨conformal, central⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stressTensorRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.asymptoticSymmetry, .masslessScalar, .boundaryDictionary]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact symmetryCertificate
    · exact masslessCertificate
    · exact boundaryCertificate
  exact
    certifyRoute context .stressTensor stressTensorRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem absorption_check_route_is_semantically_realized
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector)
    (absorption : context.framework.StressTensorAbsorptionComparison) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .absorptionCheck := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        absorptionCheckRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.importAbsorptionComparison]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .importAbsorptionComparison
      .absorptionAgreement (by decide)
      (atomClaim context .absorptionAgreement .absorptionComparison
        (by rfl) absorption)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds absorptionCheckRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .absorptionCheck absorptionCheckRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem higher_partial_waves_route_is_semantically_realized
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector)
    (boundaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryDictionary)
    (calculation : context.framework.HigherPartialWaveCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherPartialWaves := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        higherPartialWavesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePartialWaveCalculation,
       .deriveProtectedPartialWaveDimensions]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .statePartialWaveCalculation
        .partialWaveCalculation (by decide)
        (atomClaim context .partialWaveCalculation
          .higherPartialWaveCalculation (by rfl) calculation)
    · apply certifyPremiseAwareStep context
        .deriveProtectedPartialWaveDimensions
        [.boundaryDictionary, .partialWaveCalculation]
        .partialWaveResult (by decide)
      intro premises
      have dictionary := atomOfPremise context
        [.boundaryDictionary, .partialWaveCalculation] premises
          .boundaryDictionary .sharedBoundaryDictionary (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.boundaryDictionary, .partialWaveCalculation] premises
          .partialWaveCalculation .higherPartialWaveCalculation
            (by simp) (by rfl)
      exact atomClaim context .partialWaveResult
        .protectedPartialWaveDimensions (by rfl)
        ⟨dictionary,
          context.framework.partial_wave_flux_preserves_bare_operator_dimensions
            calculationFromPremises⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds higherPartialWavesRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.boundaryDictionary]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact boundaryCertificate
  exact
    certifyRoute context .higherPartialWaves higherPartialWavesRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem massive_strings_route_is_semantically_realized
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector)
    (boundaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryDictionary)
    (calculation : context.framework.MassiveStringWaveCalculation)
    (approximation :
      context.framework.StrongCouplingDimensionApproximation)
    (moderate :
      context.framework.moderatelyExcited context.selectedLevel)
    (accurate :
      context.framework.strongCouplingAsymptoticAccurateAt
        context.selectedLevel) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .massiveStrings := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        massiveStringsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMassiveWaveCalculation,
       .deriveMassiveStringSourceFormula,
       .stateStrongCouplingApproximation,
       .restrictToModerateLevel, .stateAsymptoticAccuracy,
       .deriveMassiveDimensionPrediction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMassiveWaveCalculation
        .massiveCalculation (by decide)
        (atomClaim context .massiveCalculation
          .massiveStringWaveCalculation (by rfl) calculation)
    · apply certifyPremiseAwareStep context
        .deriveMassiveStringSourceFormula
        [.massiveCalculation] .massiveFormula (by decide)
      intro premises
      have calculationFromPremises := atomOfPremise context
        [.massiveCalculation] premises .massiveCalculation
          .massiveStringWaveCalculation (by simp) (by rfl)
      exact atomClaim context .massiveFormula
        .massiveStringSourceFormula (by rfl)
        (context.framework
          |>.massive_string_wave_calculation_retains_source_formulas
            calculationFromPremises)
    · exact certifyPremiseFreeStep context
        .stateStrongCouplingApproximation .dimensionApproximation
        (by decide)
        (atomClaim context .dimensionApproximation
          .strongCouplingDimensionApproximation (by rfl) approximation)
    · exact certifyPremiseFreeStep context .restrictToModerateLevel
        .moderateLevel (by decide)
        (atomClaim context .moderateLevel .selectedLevelModerate
          (by rfl) moderate)
    · exact certifyPremiseFreeStep context .stateAsymptoticAccuracy
        .accurateAsymptotic (by decide)
        (atomClaim context .accurateAsymptotic
          .selectedLevelAsymptoticAccurate (by rfl) accurate)
    · apply certifyPremiseAwareStep context
        .deriveMassiveDimensionPrediction
        [.boundaryDictionary, .massiveCalculation,
          .massiveFormula, .dimensionApproximation, .moderateLevel,
          .accurateAsymptotic]
        .massiveResult (by decide)
      intro premises
      have dictionary := atomOfPremise context
        [.boundaryDictionary, .massiveCalculation,
          .massiveFormula, .dimensionApproximation, .moderateLevel,
          .accurateAsymptotic]
        premises .boundaryDictionary .sharedBoundaryDictionary
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.boundaryDictionary, .massiveCalculation,
          .massiveFormula, .dimensionApproximation, .moderateLevel,
          .accurateAsymptotic]
        premises .massiveCalculation .massiveStringWaveCalculation
          (by simp) (by rfl)
      have formulasFromPremises := atomOfPremise context
        [.boundaryDictionary, .massiveCalculation,
          .massiveFormula, .dimensionApproximation, .moderateLevel,
          .accurateAsymptotic]
        premises .massiveFormula .massiveStringSourceFormula
          (by simp) (by rfl)
      have approximationFromPremises := atomOfPremise context
        [.boundaryDictionary, .massiveCalculation,
          .massiveFormula, .dimensionApproximation, .moderateLevel,
          .accurateAsymptotic]
        premises .dimensionApproximation
          .strongCouplingDimensionApproximation (by simp) (by rfl)
      have moderateFromPremises := atomOfPremise context
        [.boundaryDictionary, .massiveCalculation,
          .massiveFormula, .dimensionApproximation, .moderateLevel,
          .accurateAsymptotic]
        premises .moderateLevel .selectedLevelModerate
          (by simp) (by rfl)
      have accurateFromPremises := atomOfPremise context
        [.boundaryDictionary, .massiveCalculation,
          .massiveFormula, .dimensionApproximation, .moderateLevel,
          .accurateAsymptotic]
        premises .accurateAsymptotic .selectedLevelAsymptoticAccurate
          (by simp) (by rfl)
      have prediction :=
        context.framework
          |>.moderate_massive_string_levels_have_strong_coupling_prediction
            calculationFromPremises approximationFromPremises
              context.selectedLevel moderateFromPremises
                accurateFromPremises
      exact atomClaim context .massiveResult
        .massiveStringDimensionPrediction (by rfl)
        ⟨dictionary, prediction.1, prediction.2, formulasFromPremises⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds massiveStringsRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.boundaryDictionary]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact boundaryCertificate
  exact
    certifyRoute context .massiveStrings massiveStringsRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem program_scope_route_is_semantically_realized
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector)
    (massiveAssessment :
      context.framework.MassiveStateScopeAssessment)
    (futureAssessment :
      context.framework.FutureProgramAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .programScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        programScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMassiveScopeAssessment, .stateFutureProgramAssessment,
       .retainLegFactorObligation, .excludeArbitraryExcitation,
       .retainHigherPointDeferral,
       .recordMasslessProtectionExpectation,
       .recordMultipletExtensionExpectation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMassiveScopeAssessment
        .massiveScope (by decide)
        (atomClaim context .massiveScope .massiveStateScopeAssessment
          (by rfl) massiveAssessment)
    · exact certifyPremiseFreeStep context .stateFutureProgramAssessment
        .futureScope (by decide)
        (atomClaim context .futureScope .futureProgramAssessment
          (by rfl) futureAssessment)
    · apply certifyPremiseAwareStep context .retainLegFactorObligation
        [.massiveScope] .legFactorOpen (by decide)
      intro premises
      have assessment := atomOfPremise context [.massiveScope] premises
        .massiveScope .massiveStateScopeAssessment (by simp) (by rfl)
      exact atomClaim context .legFactorOpen .massiveLegFactorObligation
        (by rfl)
        (context.framework
          |>.massive_prediction_retains_scope_and_leg_factor_obligations
            assessment |>.2.1)
    · apply certifyPremiseAwareStep context .excludeArbitraryExcitation
        [.massiveScope] .highExcitationExcluded (by decide)
      intro premises
      have assessment := atomOfPremise context [.massiveScope] premises
        .massiveScope .massiveStateScopeAssessment (by simp) (by rfl)
      have outputs :=
        context.framework
          |>.massive_prediction_retains_scope_and_leg_factor_obligations
            assessment
      exact atomClaim context .highExcitationExcluded
        .arbitraryExcitationExcluded (by rfl)
        ⟨outputs.1, by simpa using assessment.1⟩
    · apply certifyPremiseAwareStep context .retainHigherPointDeferral
        [.massiveScope, .futureScope] .higherPointsDeferred (by decide)
      intro premises
      have massiveFromPremises := atomOfPremise context
        [.massiveScope, .futureScope] premises .massiveScope
          .massiveStateScopeAssessment (by simp) (by rfl)
      have futureFromPremises := atomOfPremise context
        [.massiveScope, .futureScope] premises .futureScope
          .futureProgramAssessment (by simp) (by rfl)
      have massiveOutputs :=
        context.framework
          |>.massive_prediction_retains_scope_and_leg_factor_obligations
            massiveFromPremises
      have futureOutputs :=
        context.framework
          |>.future_extensions_remain_expectations_and_deferred_calculations
            futureFromPremises
      exact atomClaim context .higherPointsDeferred
        .higherPointCalculationDeferred (by rfl)
        ⟨futureOutputs.1, massiveOutputs.2.2.2.1.2⟩
    · apply certifyPremiseAwareStep context
        .recordMasslessProtectionExpectation [.futureScope]
        .masslessProtectionExpectation (by decide)
      intro premises
      have assessment := atomOfPremise context [.futureScope] premises
        .futureScope .futureProgramAssessment (by simp) (by rfl)
      exact atomClaim context .masslessProtectionExpectation
        .universalMasslessProtectionExpected (by rfl)
        (context.framework
          |>.future_extensions_remain_expectations_and_deferred_calculations
            assessment |>.2.1)
    · apply certifyPremiseAwareStep context
        .recordMultipletExtensionExpectation [.futureScope]
        .multipletExtensionExpectation (by decide)
      intro premises
      have assessment := atomOfPremise context [.futureScope] premises
        .futureScope .futureProgramAssessment (by simp) (by rfl)
      exact atomClaim context .multipletExtensionExpectation
        .supercurrentMultipletExtensionExpected (by rfl)
        (context.framework
          |>.future_extensions_remain_expectations_and_deferred_calculations
            assessment |>.2.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds programScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .programScope programScopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context :
      SemanticContext
        Source Operator BulkField BulkSolution Variation
          BoundaryPoint AsymptoticVector)
    (nearHorizon : context.framework.D3NearHorizonSetup)
    (sourceSetup :
      context.framework.BoundarySourceSetup
        context.framework.masslessScalarSource
          context.framework.masslessScalarSolution)
    (proposal :
      context.framework.GeneratingFunctionalProposalAt
        context.framework.masslessScalarSource
          context.framework.masslessScalarSolution)
    (generates :
      context.framework.SourceGeneratesConnectedCorrelators
        context.framework.masslessScalarSource)
    (differentiation :
      context.framework.FunctionalDifferentiationCalculation)
    (largeNScope : context.framework.LeadingLargeNSupergravityScope)
    (asymptoticCalculation :
      context.framework.AsymptoticConformalSymmetryCalculation)
    (masslessSetup : context.framework.MinimalMasslessScalarSetup)
    (masslessCalculation :
      context.framework.MasslessScalarFluxCalculation)
    (quadraticScope : context.framework.QuadraticMasslessActionScope)
    (stressSetup : context.framework.StressTensorSetup)
    (identification :
      context.framework.GravitonMinimalScalarIdentification)
    (normalization :
      context.framework.StressTensorNormalizationCalculation)
    (absorption : context.framework.StressTensorAbsorptionComparison)
    (partialWaveCalculation :
      context.framework.HigherPartialWaveCalculation)
    (massiveCalculation :
      context.framework.MassiveStringWaveCalculation)
    (dimensionApproximation :
      context.framework.StrongCouplingDimensionApproximation)
    (moderate :
      context.framework.moderatelyExcited context.selectedLevel)
    (accurate :
      context.framework.strongCouplingAsymptoticAccurateAt
        context.selectedLevel)
    (massiveAssessment :
      context.framework.MassiveStateScopeAssessment)
    (futureAssessment :
      context.framework.FutureProgramAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have boundaryCertificate :=
    boundary_dictionary_route_is_semantically_realized context
      nearHorizon sourceSetup proposal generates differentiation largeNScope
  have symmetryCertificate :=
    asymptotic_symmetry_route_is_semantically_realized
      context asymptoticCalculation
  have masslessCertificate :=
    massless_scalar_route_is_semantically_realized context
      boundaryCertificate masslessSetup masslessCalculation quadraticScope
  have stressCertificate :=
    stress_tensor_route_is_semantically_realized context
      boundaryCertificate symmetryCertificate masslessCertificate
        stressSetup identification normalization
  have absorptionCertificate :=
    absorption_check_route_is_semantically_realized context absorption
  have partialWaveCertificate :=
    higher_partial_waves_route_is_semantically_realized context
      boundaryCertificate partialWaveCalculation
  have massiveCertificate :=
    massive_strings_route_is_semantically_realized context
      boundaryCertificate massiveCalculation dimensionApproximation
        moderate accurate
  have scopeCertificate :=
    program_scope_route_is_semantically_realized context
      massiveAssessment futureAssessment
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.boundaryDictionary, .asymptoticSymmetry, .masslessScalar,
      .stressTensor, .absorptionCheck, .higherPartialWaves,
      .massiveStrings, .programScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact boundaryCertificate
  · exact symmetryCertificate
  · exact masslessCertificate
  · exact stressCertificate
  · exact absorptionCertificate
  · exact partialWaveCertificate
  · exact massiveCertificate
  · exact scopeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.GubserKlebanovPolyakov1998
