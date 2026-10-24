import PhysicsLogic.Papers.HohenbergKohn1964.Coverage
import PhysicsLogic.Papers.HohenbergKohn1964.GroundStateQuotient
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Hohenberg-Kohn Density Functional Theory

The reviewed argument keeps nondegenerate density determination, constant
potential shifts, density-functional minimization, explicitly unresolved
representability, response nonanalyticity and Friedel oscillations, distinct
gradient-validity conditions, printed local formulas, asymptotic rather than
convergent gradient expansions, and untested interpolation proposals.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HohenbergKohn1964

open PhysicsLogic.Logic

namespace Fidelity

universe uPotential uGroundState uDensity uApproximation

def nondegeneratePotentialUniquenessDependencySteps : List StepId :=
  [.derivePotentialUniqueness, .stateDensitySetup,
    .deriveStrictVariationalInequalities, .stateGroundStateEnergyEquation,
    .invokeStrictVariationalPrinciple,
    .definePotentialDifferenceEquation,
    .deriveDistinctStatesForNonconstantPotentials,
    .derivePotentialDifferenceAntisymmetry]

def selectedNondegenerateGroundStateDependencySteps : List StepId :=
  [.deriveSelectedStateUniqueness, .stateDensitySetup,
    .derivePotentialUniqueness, .deriveStrictVariationalInequalities,
    .stateGroundStateEnergyEquation, .invokeStrictVariationalPrinciple,
    .definePotentialDifferenceEquation,
    .deriveDistinctStatesForNonconstantPotentials,
    .derivePotentialDifferenceAntisymmetry,
    .stateConstantShiftGroundStateTransport,
    .invokeNondegenerateGroundStateUniqueness]

def restrictedDensityDeterminationDependencySteps : List StepId :=
  [.realizeRestrictedDetermination, .stateDensitySetup,
    .stateGroundStateEnergyEquation, .invokeStrictVariationalPrinciple,
    .definePotentialDifferenceEquation,
    .deriveDistinctStatesForNonconstantPotentials,
    .stateConstantShiftGroundStateTransport,
    .invokeNondegenerateGroundStateUniqueness]

def universalFunctionalDensityMinimumDependencySteps : List StepId :=
  [.deriveDensityMinimum, .stateVariationalSetup,
    .stateVariationalGroundStateEnergyEquation,
    .constructUniversalFunctional, .realizeRestrictedDetermination,
    .stateDensitySetup, .stateGroundStateEnergyEquation,
    .invokeStrictVariationalPrinciple,
    .definePotentialDifferenceEquation,
    .deriveDistinctStatesForNonconstantPotentials,
    .stateConstantShiftGroundStateTransport,
    .invokeNondegenerateGroundStateUniqueness,
    .stateDensityToUniversalBridge,
    .invokeWavefunctionVariationalPrinciple]

def unresolvedRepresentabilityScopeDependencySteps : List StepId :=
  [.recordRepresentabilityScope]

def firstOrderDensityRepresentabilityDependencySteps : List StepId :=
  [.recordFirstOrderRepresentability]

def expectedGenericRepresentabilityDependencySteps : List StepId :=
  [.recordGenericRepresentabilityExpectation]

def dielectricDefinitionDependencySteps : List StepId :=
  [.stateDielectricDefinition]

def momentumSpaceKernelAsymptoticsDependencySteps : List StepId :=
  [.deriveKernelAsymptotics, .derivePolarizabilityKernel,
    .stateNearlyUniformSetup, .stateNearlyUniformCalculation,
    .stateResponseAsymptotics, .stateKernelAsymptoticCalculation]

def printedPositionKernelFormulaDependencySteps : List StepId :=
  [.derivePositionKernelFormula, .deriveKernelAsymptotics,
    .derivePolarizabilityKernel, .stateNearlyUniformSetup,
    .stateNearlyUniformCalculation, .stateResponseAsymptotics,
    .stateKernelAsymptoticCalculation,
    .statePositionGradientCalculation]

def twoFermiMomentumFriedelTailDependencySteps : List StepId :=
  [.deriveFriedelTail, .derivePolarizabilityKernel,
    .stateNearlyUniformSetup, .stateNearlyUniformCalculation,
    .deriveResponseNonanalyticity, .stateResponseAsymptotics,
    .deriveKernelAsymptotics, .stateKernelAsymptoticCalculation,
    .stateFriedelCalculation]

def finiteGradientFriedelObstructionDependencySteps : List StepId :=
  [.excludeFriedelCapture, .deriveKernelNonanalyticity,
    .deriveKernelAsymptotics, .derivePolarizabilityKernel,
    .stateNearlyUniformSetup, .stateNearlyUniformCalculation,
    .stateResponseAsymptotics, .stateKernelAsymptoticCalculation,
    .deriveFriedelTail, .deriveResponseNonanalyticity,
    .stateFriedelCalculation, .chooseFiniteGradientApproximation,
    .stateFiniteGradientAnalyticity, .stateAnalyticFriedelObstruction]

def printedSlowGradientFormulaDependencySteps : List StepId :=
  [.deriveSlowlyVaryingFormula, .stateSlowlyVaryingSetup,
    .assumeGradientExpansion, .imposeRotationalInvariance,
    .quotientByDivergences, .stateSlowlyVaryingCalculation]

def finiteScaleNonconvergenceDependencySteps : List StepId :=
  [.recordFiniteScaleNonconvergence]

def expectedAsymptoticUsefulnessDependencySteps : List StepId :=
  [.inferAsymptoticUsefulness, .stateSlowlyVaryingSetup,
    .assumeGradientExpansion, .stateGradientValidityInputs,
    .stateAsymptoticExpectation]

def printedPartialSummationKernelDependencySteps : List StepId :=
  [.derivePartialSummationKernelFormula, .introducePartialSummation,
    .deriveNearlyUniformExpansion, .stateNearlyUniformSetup,
    .stateNearlyUniformCalculation, .deriveSlowlyVaryingExpansion,
    .stateSlowlyVaryingSetup, .assumeGradientExpansion,
    .imposeRotationalInvariance, .quotientByDivergences,
    .stateSlowlyVaryingCalculation, .deriveSlowlyVaryingFormula,
    .statePartialSummationCalculation]

def printedPartialSummationEnergyDependencySteps : List StepId :=
  [.derivePartialSummationFormula, .introducePartialSummation,
    .deriveNearlyUniformExpansion, .stateNearlyUniformSetup,
    .stateNearlyUniformCalculation, .deriveSlowlyVaryingExpansion,
    .stateSlowlyVaryingSetup, .assumeGradientExpansion,
    .imposeRotationalInvariance, .quotientByDivergences,
    .stateSlowlyVaryingCalculation, .deriveSlowlyVaryingFormula,
    .statePartialSummationCalculation]

def exactnessInTwoIdealLimitsDependencySteps : List StepId :=
  [.deriveTwoLimitExactness, .introducePartialSummation,
    .deriveNearlyUniformExpansion, .stateNearlyUniformSetup,
    .stateNearlyUniformCalculation, .deriveSlowlyVaryingExpansion,
    .stateSlowlyVaryingSetup, .assumeGradientExpansion,
    .imposeRotationalInvariance, .quotientByDivergences,
    .stateSlowlyVaryingCalculation, .deriveSlowlyVaryingFormula,
    .statePartialSummationCalculation,
    .derivePartialSummationKernelFormula,
    .derivePartialSummationFormula]

def proposedAtomicPredictionsDependencySteps : List StepId :=
  [.deriveAtomicPredictions, .introducePartialSummation,
    .stateAtomicPredictionCalculation]

def untestedActualSystemScopeDependencySteps : List StepId :=
  [.recordUntestedActualSystems]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .potentialUniqueness,
     expectedSteps := nondegeneratePotentialUniquenessDependencySteps },
   { claim := .selectedStateUniqueness,
     expectedSteps := selectedNondegenerateGroundStateDependencySteps },
   { claim := .genericRestrictedDetermination,
     expectedSteps := restrictedDensityDeterminationDependencySteps },
   { claim := .densityMinimum,
     expectedSteps := universalFunctionalDensityMinimumDependencySteps },
   { claim := .representabilityScope,
     expectedSteps := unresolvedRepresentabilityScopeDependencySteps },
   { claim := .firstOrderRepresentability,
     expectedSteps := firstOrderDensityRepresentabilityDependencySteps },
   { claim := .genericRepresentabilityExpectation,
     expectedSteps := expectedGenericRepresentabilityDependencySteps },
   { claim := .dielectricDefinition,
     expectedSteps := dielectricDefinitionDependencySteps },
   { claim := .kernelAsymptotics,
     expectedSteps := momentumSpaceKernelAsymptoticsDependencySteps },
   { claim := .positionKernelFormula,
     expectedSteps := printedPositionKernelFormulaDependencySteps },
   { claim := .friedelTail,
     expectedSteps := twoFermiMomentumFriedelTailDependencySteps },
   { claim := .gradientFailure,
     expectedSteps := finiteGradientFriedelObstructionDependencySteps },
   { claim := .slowFormula,
     expectedSteps := printedSlowGradientFormulaDependencySteps },
   { claim := .finiteScaleNonconvergence,
     expectedSteps := finiteScaleNonconvergenceDependencySteps },
   { claim := .asymptoticUsefulness,
     expectedSteps := expectedAsymptoticUsefulnessDependencySteps },
   { claim := .partialKernelFormula,
     expectedSteps := printedPartialSummationKernelDependencySteps },
   { claim := .partialFormula,
     expectedSteps := printedPartialSummationEnergyDependencySteps },
   { claim := .twoLimitExactness,
     expectedSteps := exactnessInTwoIdealLimitsDependencySteps },
   { claim := .atomicPredictions,
     expectedSteps := proposedAtomicPredictionsDependencySteps },
   { claim := .untestedActualSystems,
     expectedSteps := untestedActualSystemScopeDependencySteps },
   { claim := .polarizabilityKernel,
     expectedSteps :=
       [.derivePolarizabilityKernel, .stateNearlyUniformSetup,
        .stateNearlyUniformCalculation] },
   { claim := .dielectricKernel,
     expectedSteps :=
       [.deriveDielectricKernel, .derivePolarizabilityKernel, .stateNearlyUniformSetup,
        .stateNearlyUniformCalculation, .stateDielectricDefinition] },
   { claim := .responseDeterminedCoefficients,
     expectedSteps :=
       [.deriveResponseDeterminedCoefficients, .deriveSlowlyVaryingExpansion,
        .stateSlowlyVaryingSetup, .assumeGradientExpansion, .imposeRotationalInvariance,
        .quotientByDivergences, .stateSlowlyVaryingCalculation, .deriveSlowlyVaryingFormula,
        .stateUniformResponseInputs, .stateGradientValidityInputs,
        .stateResponseMatchingCalculation] },
   { claim := .slowExpansion,
     expectedSteps :=
       [.deriveSlowlyVaryingExpansion, .stateSlowlyVaryingSetup, .assumeGradientExpansion,
        .imposeRotationalInvariance, .quotientByDivergences, .stateSlowlyVaryingCalculation,
        .deriveSlowlyVaryingFormula] },
   { claim := .nearExpansion,
     expectedSteps :=
       [.deriveNearlyUniformExpansion, .stateNearlyUniformSetup,
        .stateNearlyUniformCalculation] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .potentialUniqueness,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .definition, .importedResult] },
   { claim := .selectedStateUniqueness,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .definition, .importedResult] },
   { claim := .genericRestrictedDetermination,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .definition, .importedResult] },
   { claim := .densityMinimum,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .definition, .importedResult] },
   { claim := .representabilityScope,
     expectedStatuses := [.openObligation] },
   { claim := .firstOrderRepresentability,
     expectedStatuses := [.controlledApproximation] },
   { claim := .genericRepresentabilityExpectation,
     expectedStatuses := [.authorExpectation] },
   { claim := .dielectricDefinition, expectedStatuses := [.definition] },
   { claim := .kernelAsymptotics,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .deferredCalculation, .importedResult] },
   { claim := .positionKernelFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .deferredCalculation, .importedResult] },
   { claim := .friedelTail,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .deferredCalculation, .importedResult] },
   { claim := .gradientFailure,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .deferredCalculation, .importedResult, .logicalRule] },
   { claim := .slowFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .openObligation, .physicalPrinciple, .logicalRule,
       .deferredCalculation] },
   { claim := .finiteScaleNonconvergence,
     expectedStatuses := [.paperDerivation] },
   { claim := .asymptoticUsefulness,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .openObligation, .physicalPrinciple, .authorExpectation] },
   { claim := .partialKernelFormula,
     expectedStatuses := [.paperDerivation, .definition,
       .controlledApproximation, .deferredCalculation, .openObligation,
       .physicalPrinciple, .logicalRule] },
   { claim := .partialFormula,
     expectedStatuses := [.paperDerivation, .definition,
       .controlledApproximation, .deferredCalculation, .openObligation,
       .physicalPrinciple, .logicalRule] },
   { claim := .twoLimitExactness,
     expectedStatuses := [.paperDerivation, .definition,
       .controlledApproximation, .deferredCalculation, .openObligation,
       .physicalPrinciple, .logicalRule] },
   { claim := .atomicPredictions,
     expectedStatuses := [.paperDerivation, .definition,
       .deferredCalculation] },
   { claim := .untestedActualSystems,
     expectedStatuses := [.openObligation] },
   { claim := .polarizabilityKernel,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .dielectricKernel,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .deferredCalculation, .definition] },
   { claim := .responseDeterminedCoefficients,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .openObligation, .physicalPrinciple,
        .logicalRule, .deferredCalculation, .importedResult] },
   { claim := .slowExpansion,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .openObligation, .physicalPrinciple,
        .logicalRule, .deferredCalculation] },
   { claim := .nearExpansion,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .deferredCalculation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .densityDetermination, expectedRoutes := [] },
   { route := .densityVariational,
     expectedRoutes := [.densityDetermination] },
   { route := .representabilityScope, expectedRoutes := [] },
   { route := .nearlyUniform, expectedRoutes := [] },
   { route := .finiteGradientLimitation,
     expectedRoutes := [.nearlyUniform] },
   { route := .slowlyVarying, expectedRoutes := [] },
   { route := .partialSummation,
     expectedRoutes := [.nearlyUniform, .slowlyVarying] }]

inductive BoundaryId where
  | asymptoticGradientSeriesNotEveryFiniteScaleConvergence
  | sameGradientCoefficientsNotExactEnergyDensity
  | convergentAsymptoticSeriesNotSumToPhysicalTarget
  | continuousResponseNotAnalytic
  | finiteGradientPolynomialNotDivergentDerivative
  | asymptoticFriedelTailNotExactProfile
  | nonzeroFriedelTailNotNonvanishingEverywhere
  | inverseCubeDecayNotNonzeroFrequency
  | firstGradientScaleNotFullGradientValidity
  | namedGradientExpansionNotPrintedEquationSixtyThree
  | equalDegenerateDensityNotGroundStateUniqueness
  | positiveNormalizedDensityNotRepresentability
  | firstOrderRepresentabilityNotGenericRepresentability
  | namedLocalKernelNotPrintedEquationEightyFour
  | namedPartialSummationNotPrintedEquationEightyThree
  | exactnessInTwoLimitsNotActualSystemAccuracy
  | densityMinimizationNotPhysicalGroundEnergy
  | externalPotentialDependenceNotUniversalFunctional
deriving DecidableEq, Repr

open DensityFunctionalFramework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .asymptoticGradientSeriesNotEveryFiniteScaleConvergence =>
      PaperFidelity.Separates
        GradientSeries.Countermodels.geometricSeries.AsymptoticAtLargeScale
        (GradientSeries.Countermodels.geometricSeries.ConvergesAt 1)
  | .sameGradientCoefficientsNotExactEnergyDensity =>
      PaperFidelity.Separates
        (GradientSeries.Countermodels.flatCorrectedSeries.AsymptoticAtLargeScale ∧
          GradientSeries.Countermodels.flatCorrectedSeries.coefficient =
            GradientSeries.Countermodels.constantSeries.coefficient)
        (GradientSeries.Countermodels.flatCorrectedSeries.valueAtScale 2 =
          GradientSeries.Countermodels.constantSeries.valueAtScale 2)
  | .convergentAsymptoticSeriesNotSumToPhysicalTarget =>
      PaperFidelity.Separates
        (GradientSeries.Countermodels.flatCorrectedSeries.AsymptoticAtLargeScale ∧
          GradientSeries.Countermodels.flatCorrectedSeries.ConvergesAt 2)
        (Filter.Tendsto (fun order => GradientSeries.Countermodels.flatCorrectedSeries.partialSum order 2)
          Filter.atTop (nhds (GradientSeries.Countermodels.flatCorrectedSeries.valueAtScale 2)))
  | .continuousResponseNotAnalytic =>
      PaperFidelity.Separates
        (Continuous ResponseKernel.Countermodels.criticalOffsetResponse ∧
          Filter.Tendsto (deriv ResponseKernel.Countermodels.criticalOffsetResponse)
            (nhdsWithin 0 ({0}ᶜ : Set Real)) Filter.atBot)
        (AnalyticAt Real ResponseKernel.Countermodels.criticalOffsetResponse 0)
  | .finiteGradientPolynomialNotDivergentDerivative =>
      PaperFidelity.Separates
        (ResponseKernel.FiniteIsotropicGradientKernelAt ResponseKernel.Countermodels.finiteGradientControl)
        (Filter.Tendsto (deriv ResponseKernel.Countermodels.finiteGradientControl)
          (nhdsWithin 2 ({2}ᶜ : Set Real)) Filter.atTop)
  | .asymptoticFriedelTailNotExactProfile =>
      PaperFidelity.Separates
        (ResponseKernel.FriedelTailAt ResponseKernel.Countermodels.correctedTail 2 3 0)
        (ResponseKernel.Countermodels.correctedTail = ResponseKernel.friedelProfile 2 3 0)
  | .nonzeroFriedelTailNotNonvanishingEverywhere =>
      PaperFidelity.Separates
        (ResponseKernel.FriedelTailAt (ResponseKernel.friedelProfile 2 3 0) 2 3 0)
        (∀ radius : Real, 0 < radius -> ResponseKernel.friedelProfile 2 3 0 radius ≠ 0)
  | .inverseCubeDecayNotNonzeroFrequency =>
      PaperFidelity.Separates
        (ResponseKernel.InverseCubeEquivalentAt (ResponseKernel.friedelProfile 0 3 0)
          (fun radius => 3 / radius ^ 3))
        (ResponseKernel.FriedelTailAt (ResponseKernel.friedelProfile 0 3 0) 0 3 0)
  | .firstGradientScaleNotFullGradientValidity =>
      PaperFidelity.Separates
        (firstGradientScaleCondition smallGradientWithRapidCurvature)
        (bothGradientScaleConditions smallGradientWithRapidCurvature)
  | .namedGradientExpansionNotPrintedEquationSixtyThree =>
      PaperFidelity.Separates
        (namedSlowlyVaryingGradientExpansion
          inconsistentEquationSixtyThreeData)
        (EquationSixtyThreeLocalGradientEnergyDensityFormulaAt
          inconsistentEquationSixtyThreeData ())
  | .equalDegenerateDensityNotGroundStateUniqueness =>
      PaperFidelity.Separates
        (degenerateGroundStateFor leftDegenerateGroundState 0 ∧
          degenerateGroundStateFor rightDegenerateGroundState 0 ∧
            commonDegenerateDensity leftDegenerateGroundState =
              commonDegenerateDensity rightDegenerateGroundState)
        (leftDegenerateGroundState = rightDegenerateGroundState)
  | .positiveNormalizedDensityNotRepresentability =>
      PaperFidelity.Separates
        (positiveNormalized normalizedButNotRepresentable 1)
        (representable normalizedButNotRepresentable)
  | .firstOrderRepresentabilityNotGenericRepresentability =>
      PaperFidelity.Separates
        (DensityFunctionalFramework.FirstOrderPerturbativeRealizabilityAt
          firstOrderPerturbationAt realizableToFirstOrderAt 1)
        (DensityFunctionalFramework.GenericNonpathologicalRepresentabilityAt
          footnotePositiveNormalized footnoteNonpathological
            exactlyRepresentableAt 1)
  | .namedLocalKernelNotPrintedEquationEightyFour =>
      PaperFidelity.Separates
        (namedLocalDensityKernel inconsistentEquationEightyThreeData)
        (EquationEightyFourLocalDensityKernelFormula
          inconsistentEquationEightyThreeData)
  | .namedPartialSummationNotPrintedEquationEightyThree =>
      PaperFidelity.Separates
        (namedPartialSummation inconsistentEquationEightyThreeData)
        (EquationEightyThreeLocalEnergyDensityFormulaAt
          inconsistentEquationEightyThreeData () ())
  | .exactnessInTwoLimitsNotActualSystemAccuracy =>
      PaperFidelity.Separates
        (nearlyUniformRegime nearlyUniformSystem ∧
          approximationExact nearlyUniformSystem ∧
            slowlyVaryingRegime slowlyVaryingSystem ∧
              approximationExact slowlyVaryingSystem)
        (approximationExact actualSystem)
  | .densityMinimizationNotPhysicalGroundEnergy =>
      PaperFidelity.Separates
        (∀ density,
          trialFunctionalEnergy .selected ≤ trialFunctionalEnergy density)
        (trialFunctionalEnergy .selected = claimedPhysicalGroundEnergy)
  | .externalPotentialDependenceNotUniversalFunctional =>
      PaperFidelity.Separates
        (potentialDependentInternalEnergy TestPotential.first () ≠
          potentialDependentInternalEnergy TestPotential.second ())
        (∃ universalFunctional : Unit → Real,
          ∀ potential,
            universalFunctional () =
              potentialDependentInternalEnergy potential ())

set_option maxRecDepth 300000 in
set_option maxHeartbeats 56000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | asymptoticGradientSeriesNotEveryFiniteScaleConvergence =>
      exact GradientSeries.Countermodels.asymptotic_usefulness_does_not_give_convergence_at_every_finite_scale
  | sameGradientCoefficientsNotExactEnergyDensity =>
      have witness := GradientSeries.Countermodels.a_nonzero_exponential_correction_is_invisible_at_every_gradient_order
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2 2⟩
  | convergentAsymptoticSeriesNotSumToPhysicalTarget =>
      have witness := GradientSeries.Countermodels.convergent_asymptotic_coefficients_need_not_sum_to_the_target
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | continuousResponseNotAnalytic =>
      have witness := ResponseKernel.Countermodels.the_continuous_critical_response_has_a_divergent_derivative
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | finiteGradientPolynomialNotDivergentDerivative =>
      exact ResponseKernel.Countermodels.a_finite_gradient_control_does_not_have_the_source_derivative_singularity
  | asymptoticFriedelTailNotExactProfile =>
      exact ResponseKernel.Countermodels.a_subleading_correction_preserves_the_tail_but_not_exact_equality
  | nonzeroFriedelTailNotNonvanishingEverywhere =>
      exact ResponseKernel.Countermodels.a_nonzero_oscillatory_leading_tail_has_positive_radius_nodes
  | inverseCubeDecayNotNonzeroFrequency =>
      exact ResponseKernel.Countermodels.inverse_cube_decay_without_nonzero_frequency_is_not_a_friedel_tail
  | firstGradientScaleNotFullGradientValidity =>
      exact first_gradient_condition_alone_does_not_supply_full_gradient_validity
  | namedGradientExpansionNotPrintedEquationSixtyThree =>
      exact named_gradient_expansion_does_not_supply_equation_sixty_three_formula
  | equalDegenerateDensityNotGroundStateUniqueness =>
      obtain ⟨left, right, sameDensity, differentStates⟩ :=
        common_density_does_not_identify_degenerate_ground_states
      exact ⟨⟨left, right, sameDensity⟩, differentStates⟩
  | positiveNormalizedDensityNotRepresentability =>
      exact positive_normalized_density_need_not_be_ground_state_representable
  | firstOrderRepresentabilityNotGenericRepresentability =>
      exact
        first_order_representability_does_not_establish_generic_nonpathological_representability
  | namedLocalKernelNotPrintedEquationEightyFour =>
      exact named_local_density_kernel_does_not_supply_equation_eighty_four_formula
  | namedPartialSummationNotPrintedEquationEightyThree =>
      exact named_partial_summation_does_not_supply_equation_eighty_three_formula
  | exactnessInTwoLimitsNotActualSystemAccuracy =>
      obtain ⟨uniform, uniformExact, slow, slowExact, actualNotExact⟩ :=
        exactness_in_two_limits_does_not_imply_actual_system_accuracy
      exact ⟨⟨uniform, uniformExact, slow, slowExact⟩, actualNotExact⟩
  | densityMinimizationNotPhysicalGroundEnergy =>
      exact minimization_alone_does_not_identify_physical_ground_energy
  | externalPotentialDependenceNotUniversalFunctional =>
      refine ⟨?_,
        potential_dependent_internal_energy_cannot_be_a_universal_density_functional⟩
      norm_num [potentialDependentInternalEnergy]

theorem fidelity_certificate
    {Potential : Type uPotential}
    {GroundState : Type uGroundState}
    {Density : Type uDensity}
    {Approximation : Type uApproximation}
    (context : SemanticContext Potential GroundState Density Approximation)
    (determination : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .densityDetermination)
    (variational : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .densityVariational)
    (representability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .representabilityScope)
    (uniform : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nearlyUniform)
    (finiteGradient : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteGradientLimitation)
    (slow : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .slowlyVarying)
    (summation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .partialSummation) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | densityDetermination => exact determination
  | densityVariational => exact variational
  | representabilityScope => exact representability
  | nearlyUniform => exact uniform
  | finiteGradientLimitation => exact finiteGradient
  | slowlyVarying => exact slow
  | partialSummation => exact summation

/-- B865's restricted variational domain must survive the change of state
representation. This check neither broadens it nor assumes representability. -/
theorem quotient_transport_preserves_the_representable_density_domain
    {Potential : Type uPotential} {State : Type uGroundState}
    {Density : Type uDensity} {Approximation : Type uApproximation}
    (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) (invariant : GroundStateQuotient.Invariant framework relation)
    (density : Density) (number : Nat) :
    (GroundStateQuotient.onClasses framework relation invariant).DensityRepresentableAtParticleNumber density number ↔
      ∃ state potential, framework.groundStateFor state potential ∧
        framework.nondegenerateGroundStateFor state potential ∧ framework.densityOf state = density ∧
          framework.particleNumber density = number :=
  GroundStateQuotient.density_representability_is_unchanged framework relation invariant density number

end Fidelity

end PhysicsLogic.Papers.HohenbergKohn1964
