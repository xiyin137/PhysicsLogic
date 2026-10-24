import PhysicsLogic.Papers.RungeGross1984.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Fidelity Certificate for Runge-Gross 1984

This module is a review artifact for the formalization, not another physics
route. Its hand-written ledgers make source-map drift visible: changing a
dependency edge, dropping an open status, or disconnecting a theorem-one
input makes the static certificate fail.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RungeGross1984

open PhysicsLogic.Logic

namespace Fidelity

/-- The six source-order inputs, retained equation-(6) step, and conclusion
step of theorem one. -/
def theoremOneDependencySteps : List StepId :=
  [
    .statePotentialDomain,
    .supplyGaugeCalculation,
    .supplyTaylorCurrentCalculation,
    .supplyContinuityDensityCalculation,
    .supplyBoundaryReductio,
    .retainPrintedEquationSixFormula,
    .supplyDensityFunctionalConsequences,
    .deriveGaugeDetermination
  ]

/--
Every source-map step is expected to remain in the complete scoped result.
This list is intentionally independent of rawSteps so a changed route graph
does not silently rewrite its own audit expectation.
-/
def completeResultDependencySteps : List StepId :=
  [
    .statePotentialDomain,
    .supplyGaugeCalculation,
    .supplyTaylorCurrentCalculation,
    .supplyContinuityDensityCalculation,
    .supplyBoundaryReductio,
    .retainPrintedEquationSixFormula,
    .supplyDensityFunctionalConsequences,
    .deriveGaugeDetermination,
    .stateHydrodynamicSetup,
    .supplyHydrodynamicCalculation,
    .deriveHydrodynamics,
    .stateDensityActionSetup,
    .supplyDensityActionCalculation,
    .stateNoMinimum,
    .deriveStationaryAction,
    .stateEffectiveOrbitalSetup,
    .supplyEffectiveOrbitalCalculation,
    .deriveEffectiveOrbitals,
    .supplyExactSchemeComparisonCalculation,
    .deriveExactSchemeEquivalence,
    .stateGroundStateExtensionSetup,
    .supplyGroundStateExtensionCalculation,
    .deriveGroundStateExtension,
    .stateRepresentableDomain,
    .stateOpenDomainSize,
    .stateFixedInitialScope,
    .stateInteractionDependence,
    .statePracticalOpenProblem,
    .deriveQualifiedScope,
    .assembleCompleteResult
  ]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [
    { claim := .determinationResult,
      expectedSteps := theoremOneDependencySteps },
    { claim := .completeResult,
      expectedSteps := completeResultDependencySteps },
   { claim := .scopeResult,
     expectedSteps :=
       [.deriveQualifiedScope, .stateRepresentableDomain, .stateOpenDomainSize,
        .stateFixedInitialScope, .stateInteractionDependence, .deriveGroundStateExtension,
        .stateGroundStateExtensionSetup, .supplyGroundStateExtensionCalculation,
        .deriveExactSchemeEquivalence, .deriveHydrodynamics, .deriveGaugeDetermination,
        .statePotentialDomain, .supplyGaugeCalculation, .supplyTaylorCurrentCalculation,
        .supplyContinuityDensityCalculation, .supplyBoundaryReductio,
        .retainPrintedEquationSixFormula, .supplyDensityFunctionalConsequences,
        .stateHydrodynamicSetup, .supplyHydrodynamicCalculation, .deriveStationaryAction,
        .stateDensityActionSetup, .supplyDensityActionCalculation, .stateNoMinimum,
        .deriveEffectiveOrbitals, .stateEffectiveOrbitalSetup,
        .supplyEffectiveOrbitalCalculation, .supplyExactSchemeComparisonCalculation,
        .statePracticalOpenProblem] },
   { claim := .stationaryLimit,
     expectedSteps :=
       [.deriveGroundStateExtension, .stateGroundStateExtensionSetup,
        .supplyGroundStateExtensionCalculation] },
   { claim := .orbitalResult,
     expectedSteps :=
       [.deriveEffectiveOrbitals, .deriveStationaryAction, .deriveGaugeDetermination,
        .statePotentialDomain, .supplyGaugeCalculation, .supplyTaylorCurrentCalculation,
        .supplyContinuityDensityCalculation, .supplyBoundaryReductio,
        .retainPrintedEquationSixFormula, .supplyDensityFunctionalConsequences,
        .stateDensityActionSetup, .supplyDensityActionCalculation, .stateNoMinimum,
        .stateEffectiveOrbitalSetup, .supplyEffectiveOrbitalCalculation] },
   { claim := .actionResult,
     expectedSteps :=
       [.deriveStationaryAction, .deriveGaugeDetermination, .statePotentialDomain,
        .supplyGaugeCalculation, .supplyTaylorCurrentCalculation,
        .supplyContinuityDensityCalculation, .supplyBoundaryReductio,
        .retainPrintedEquationSixFormula, .supplyDensityFunctionalConsequences,
        .stateDensityActionSetup, .supplyDensityActionCalculation, .stateNoMinimum] },
   { claim := .hydroResult,
     expectedSteps :=
       [.deriveHydrodynamics, .deriveGaugeDetermination, .statePotentialDomain,
        .supplyGaugeCalculation, .supplyTaylorCurrentCalculation,
        .supplyContinuityDensityCalculation, .supplyBoundaryReductio,
        .retainPrintedEquationSixFormula, .supplyDensityFunctionalConsequences,
        .stateHydrodynamicSetup, .supplyHydrodynamicCalculation] },
   { claim := .practicalOpen,
     expectedSteps :=
       [.statePracticalOpenProblem] },
   { claim := .openDomain,
     expectedSteps :=
       [.stateOpenDomainSize] },
   { claim := .schemeEquivalence,
     expectedSteps :=
       [.deriveExactSchemeEquivalence, .deriveHydrodynamics, .deriveGaugeDetermination,
        .statePotentialDomain, .supplyGaugeCalculation, .supplyTaylorCurrentCalculation,
        .supplyContinuityDensityCalculation, .supplyBoundaryReductio,
        .retainPrintedEquationSixFormula, .supplyDensityFunctionalConsequences,
        .stateHydrodynamicSetup, .supplyHydrodynamicCalculation, .deriveStationaryAction,
        .stateDensityActionSetup, .supplyDensityActionCalculation, .stateNoMinimum,
        .deriveEffectiveOrbitals, .stateEffectiveOrbitalSetup,
        .supplyEffectiveOrbitalCalculation, .supplyExactSchemeComparisonCalculation] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [
    { claim := .determinationResult,
      expectedStatuses := [.physicalPrinciple, .paperDerivation] },
    { claim := .completeResult,
      expectedStatuses :=
        [.physicalPrinciple, .paperDerivation, .deferredCalculation,
          .openObligation] },
   { claim := .scopeResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .openObligation, .deferredCalculation] },
   { claim := .stationaryLimit,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .orbitalResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple] },
   { claim := .actionResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple] },
   { claim := .hydroResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple] },
   { claim := .practicalOpen,
     expectedStatuses :=
       [.openObligation] },
   { claim := .openDomain,
     expectedStatuses :=
       [.openObligation] },
   { claim := .schemeEquivalence,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [
    { route := .gaugeQualifiedDetermination, expectedRoutes := [] },
    { route := .densityHydrodynamics,
      expectedRoutes := [.gaugeQualifiedDetermination] },
    { route := .stationaryDensityAction,
      expectedRoutes := [.gaugeQualifiedDetermination] },
    { route := .effectiveOrbitalConstruction,
      expectedRoutes := [.stationaryDensityAction] },
    { route := .exactSchemeComparison,
      expectedRoutes :=
        [.densityHydrodynamics, .stationaryDensityAction,
          .effectiveOrbitalConstruction] },
    { route := .groundStateExtension, expectedRoutes := [] },
    { route := .scopeAssessment,
      expectedRoutes := [.exactSchemeComparison, .groundStateExtension] },
    { route := .completeAssessment,
      expectedRoutes :=
        [.gaugeQualifiedDetermination, .densityHydrodynamics,
          .stationaryDensityAction, .effectiveOrbitalConstruction,
          .exactSchemeComparison, .groundStateExtension, .scopeAssessment] }
  ]

/--
The matrix records the original paper's scope, analytic, boundary,
hydrodynamic, action, and effective-orbital distinctions using concrete
value-bearing paper-local countermodels. Source-sensitive provenance has its
own parametric false-source theorem in the primary module.
-/
inductive BoundaryId where
  | namedSeparationNotPrintedEquation
  | gaugeQualifiedNotLiteralEquality
  | stationarityNotMinimum
  | exactNotPractical
  | fixedInitialNotGlobal
  | currentDifferenceNotPrintedTaylorOrder
  | printedCurrentNotSignedContinuity
  | occupiedGradientNotDivergenceWithoutFalloff
  | boundaryFalloffNotOccupiedSupport
  | occupiedSupportNotIntegrationByParts
  | equalTaylorJetsNotAnalyticFuture
  | flatTaylorJetNotTimeAnalytic
  | timeOnlyGaugeNotTimeIndependentConstant
  | fixedInitialDensityNotFixedInitialCurrent
  | stationarityNotPrintedActionDecomposition
  | universalActionNotInteractionIndependent
  | printedStationarityNotNonnegativeSecondVariation
  | reconstructedDensityNotOrbitalEquation
  | externalHartreeNotExchangeCorrelation
  | namedHartreeNotDensityInteractionIntegral
  | selectedRepresentabilityNotUniversalRepresentability
deriving DecidableEq, Repr

open TimeDependentDensityFramework

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedSeparationNotPrintedEquation =>
      PaperFidelity.Separates
        (TimeDependentDensityFramework.Countermodels.hasNamedDensityDerivativeSeparation
          TimeDependentDensityFramework.Countermodels.wrongPrintedEquationSixModel)
        (TimeDependentDensityFramework.Countermodels.realizesPrintedEquationSix
          TimeDependentDensityFramework.Countermodels.wrongPrintedEquationSixModel)
  | .gaugeQualifiedNotLiteralEquality =>
      PaperFidelity.Separates
        (TimeDependentDensityFramework.Countermodels.densityMap
              TimeDependentDensityFramework.Countermodels.TestPotential.reference =
              TimeDependentDensityFramework.Countermodels.densityMap
                TimeDependentDensityFramework.Countermodels.TestPotential.shifted ∧
            TimeDependentDensityFramework.Countermodels.gaugeEquivalent
              TimeDependentDensityFramework.Countermodels.TestPotential.reference
                TimeDependentDensityFramework.Countermodels.TestPotential.shifted)
        (TimeDependentDensityFramework.Countermodels.TestPotential.reference =
          TimeDependentDensityFramework.Countermodels.TestPotential.shifted)
  | .stationarityNotMinimum =>
      PaperFidelity.Separates
        (TimeDependentDensityFramework.Countermodels.stationaryAction
          TimeDependentDensityFramework.Countermodels.stationarySaddleAction)
        (TimeDependentDensityFramework.Countermodels.minimumPrincipleAvailable
          TimeDependentDensityFramework.Countermodels.stationarySaddleAction)
  | .exactNotPractical =>
      PaperFidelity.Separates
        (TimeDependentDensityFramework.Countermodels.exactFunctionalExists
          TimeDependentDensityFramework.Countermodels.exactFunctionalWithoutApproximation)
        (TimeDependentDensityFramework.Countermodels.usableApproximationProvided
          TimeDependentDensityFramework.Countermodels.exactFunctionalWithoutApproximation)
  | .fixedInitialNotGlobal =>
      PaperFidelity.Separates
        (TimeDependentDensityFramework.Countermodels.determinedAtSelectedInitialState
          TimeDependentDensityFramework.Countermodels.fixedInitialStateOnly)
        (TimeDependentDensityFramework.Countermodels.determinedAtDifferentInitialState
          TimeDependentDensityFramework.Countermodels.fixedInitialStateOnly)
  | .currentDifferenceNotPrintedTaylorOrder =>
      PaperFidelity.Separates
        (Countermodels.HasNonzeroWeightedCurrentDifference
          Countermodels.nonzeroCurrentWithWrongDerivativeOrder)
        (TaylorCurrentReadout.HasPrintedTaylorCurrentEquation
          Countermodels.nonzeroCurrentWithWrongDerivativeOrder 1)
  | .printedCurrentNotSignedContinuity =>
      PaperFidelity.Separates
        (TaylorCurrentReadout.HasPrintedTaylorCurrentEquation
          Countermodels.taylorCurrentWithWrongContinuitySign 1)
        (TaylorCurrentReadout.HasPrintedContinuityDensityEquation
          Countermodels.taylorCurrentWithWrongContinuitySign)
  | .occupiedGradientNotDivergenceWithoutFalloff =>
      PaperFidelity.Separates
        (BoundaryIntegrationReadout.HasPrintedIntegrationByPartsIdentity
            Countermodels.occupiedGradientCanceledByBoundaryFlux ∧
          BoundaryIntegrationReadout.HasOccupiedNonconstantPotentialGradient
            Countermodels.occupiedGradientCanceledByBoundaryFlux)
        (Countermodels.HasNonzeroWeightedDivergence
          Countermodels.occupiedGradientCanceledByBoundaryFlux)
  | .boundaryFalloffNotOccupiedSupport =>
      PaperFidelity.Separates
        (BoundaryIntegrationReadout.HasPrintedIntegrationByPartsIdentity
            Countermodels.nonconstantGradientOutsideOccupiedDensity ∧
          BoundaryIntegrationReadout.HasVanishingBoundarySurfaceFlux
            Countermodels.nonconstantGradientOutsideOccupiedDensity)
        (BoundaryIntegrationReadout.HasOccupiedNonconstantPotentialGradient
          Countermodels.nonconstantGradientOutsideOccupiedDensity)
  | .occupiedSupportNotIntegrationByParts =>
      PaperFidelity.Separates
        (BoundaryIntegrationReadout.HasOccupiedNonconstantPotentialGradient
            Countermodels.occupiedGradientWithMissingIntegrationIdentity ∧
          BoundaryIntegrationReadout.HasVanishingBoundarySurfaceFlux
            Countermodels.occupiedGradientWithMissingIntegrationIdentity)
        (BoundaryIntegrationReadout.HasPrintedIntegrationByPartsIdentity
          Countermodels.occupiedGradientWithMissingIntegrationIdentity)
  | .equalTaylorJetsNotAnalyticFuture =>
      PaperFidelity.Separates
        (Countermodels.HasAllVanishingInitialTaylorCoefficients
          Countermodels.flatButNonanalyticPotentialDifference)
        (Countermodels.AnalyticPotentialComparisonReadout.laterPotentialDifferenceValue
          Countermodels.flatButNonanalyticPotentialDifference = 0)
  | .flatTaylorJetNotTimeAnalytic =>
      PaperFidelity.Separates
        (Countermodels.HasAllVanishingInitialTaylorCoefficients
          Countermodels.flatButNonanalyticPotentialDifference)
        (Countermodels.IsAdmissiblyTimeAnalytic
          Countermodels.flatButNonanalyticPotentialDifference)
  | .timeOnlyGaugeNotTimeIndependentConstant =>
      PaperFidelity.Separates
        (Countermodels.HasPrintedTimeDependentGaugeAndPhase
          Countermodels.genuinelyTimeDependentGaugeShift)
        (Countermodels.HasTimeIndependentGaugeShift
          Countermodels.genuinelyTimeDependentGaugeShift)
  | .fixedInitialDensityNotFixedInitialCurrent =>
      PaperFidelity.Separates
        (Countermodels.HasFixedInitialDensityAndHydrodynamicEquations
          Countermodels.matchingDensityWithDifferentInitialCurrent)
        (HydrodynamicReadout.RetainsEquationsSevenAndEight
          Countermodels.matchingDensityWithDifferentInitialCurrent)
  | .stationarityNotPrintedActionDecomposition =>
      PaperFidelity.Separates
        (DensityActionReadout.HasPrintedStationaryDensityVariation
          Countermodels.stationaryDensityWithWrongActionDecomposition)
        (DensityActionReadout.HasPrintedActionDecomposition
          Countermodels.stationaryDensityWithWrongActionDecomposition)
  | .universalActionNotInteractionIndependent =>
      PaperFidelity.Separates
        (DensityActionReadout.HasPrintedActionDecomposition
            Countermodels.physicalStationaryDensityAction ∧
          DensityActionReadout.HasInteractionDependentUniversalAction
            Countermodels.physicalStationaryDensityAction)
        (Countermodels.HasInteractionIndependentUniversalAction
          Countermodels.physicalStationaryDensityAction)
  | .printedStationarityNotNonnegativeSecondVariation =>
      PaperFidelity.Separates
        (DensityActionReadout.RetainsEquationsTenAndEleven
          Countermodels.physicalStationaryDensityAction)
        (Countermodels.HasNonnegativeSecondActionVariation
          Countermodels.physicalStationaryDensityAction)
  | .reconstructedDensityNotOrbitalEquation =>
      PaperFidelity.Separates
        (EffectiveOrbitalReadout.HasPrintedOrbitalDensityFormula
            Countermodels.densityOrbitalsWithoutTheirEvolutionEquation ∧
          EffectiveOrbitalReadout.HasPrintedEffectivePotentialFormula
            Countermodels.densityOrbitalsWithoutTheirEvolutionEquation)
        (EffectiveOrbitalReadout.HasPrintedSingleParticleOrbitalEquations
          Countermodels.densityOrbitalsWithoutTheirEvolutionEquation)
  | .externalHartreeNotExchangeCorrelation =>
      PaperFidelity.Separates
        (EffectiveOrbitalReadout.HasPrintedOrbitalDensityFormula
            Countermodels.externalAndHartreeWithoutExchangeCorrelation ∧
          Countermodels.HasOnlyExternalAndHartreePotential
            Countermodels.externalAndHartreeWithoutExchangeCorrelation)
        (EffectiveOrbitalReadout.HasPrintedEffectivePotentialFormula
          Countermodels.externalAndHartreeWithoutExchangeCorrelation)
  | .namedHartreeNotDensityInteractionIntegral =>
      PaperFidelity.Separates
        (Countermodels.HasSummedExternalHartreeAndExchangeCorrelationValues
          Countermodels.effectivePotentialWithWrongHartreeIntegral)
        (EffectiveOrbitalReadout.HasPrintedEffectivePotentialFormula
          Countermodels.effectivePotentialWithWrongHartreeIntegral)
  | .selectedRepresentabilityNotUniversalRepresentability =>
      PaperFidelity.Separates
        (Countermodels.HasSelectedVRepresentableDensity
          Countermodels.selectedRepresentableDensityWithOpenOtherCandidate)
        (Countermodels.HasUniversallyVRepresentableCandidates
          Countermodels.selectedRepresentableDensityWithOpenOtherCandidate)

set_option maxRecDepth 100000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundaryId
  cases boundaryId with
  | namedSeparationNotPrintedEquation =>
      rcases
          TimeDependentDensityFramework.Countermodels.named_density_separation_does_not_supply_printed_equation_six with
        ⟨named, _rightHandSide, notPrinted⟩
      exact ⟨named, notPrinted⟩
  | gaugeQualifiedNotLiteralEquality =>
      rcases
          TimeDependentDensityFramework.Countermodels.gauge_qualified_uniqueness_does_not_identify_potentials with
        ⟨sameDensity, gaugeEquivalent, _timeOnlyShift, distinctPotentials⟩
      exact ⟨⟨sameDensity, gaugeEquivalent⟩, distinctPotentials⟩
  | stationarityNotMinimum =>
      rcases
          TimeDependentDensityFramework.Countermodels.stationary_action_does_not_supply_a_minimum_principle with
        ⟨stationary, _negativeHessian, _lowerNearbyAction, notMinimum⟩
      exact ⟨stationary, notMinimum⟩
  | exactNotPractical =>
      rcases
          TimeDependentDensityFramework.Countermodels.formal_exact_functionals_do_not_supply_practical_approximations with
        ⟨exactFunctional, _zeroOrder, _error, notPractical⟩
      exact ⟨exactFunctional, notPractical⟩
  | fixedInitialNotGlobal =>
      rcases
          TimeDependentDensityFramework.Countermodels.fixed_initial_state_determination_does_not_imply_global_initial_state_scope with
        ⟨fixedInitial, _distinctDensity, notGlobal⟩
      exact ⟨fixedInitial, notGlobal⟩
  | currentDifferenceNotPrintedTaylorOrder =>
      rcases
          Countermodels.nonzero_current_difference_does_not_supply_the_printed_taylor_derivative_order with
        ⟨nonzeroCurrent, _wrongOrder, notPrintedTaylor⟩
      exact ⟨nonzeroCurrent, notPrintedTaylor⟩
  | printedCurrentNotSignedContinuity =>
      rcases
          Countermodels.printed_current_derivative_does_not_supply_the_signed_continuity_equation with
        ⟨printedCurrent, _wrongDensityDerivative, notContinuity⟩
      exact ⟨printedCurrent, notContinuity⟩
  | occupiedGradientNotDivergenceWithoutFalloff =>
      rcases
          Countermodels.occupied_nonconstant_gradient_does_not_force_nonzero_divergence_without_boundary_falloff with
        ⟨identity, occupied, _surfaceFlux, zeroDivergence⟩
      exact ⟨⟨identity, occupied⟩, zeroDivergence⟩
  | boundaryFalloffNotOccupiedSupport =>
      rcases
          Countermodels.vanishing_surface_and_nonconstant_potential_do_not_supply_occupied_density_support with
        ⟨identity, surface, _nonzeroGradient, unoccupied⟩
      exact ⟨⟨identity, surface⟩, unoccupied⟩
  | occupiedSupportNotIntegrationByParts =>
      rcases
          Countermodels.occupied_support_and_falloff_do_not_supply_integration_by_parts with
        ⟨occupied, surface, missingIdentity⟩
      exact ⟨⟨occupied, surface⟩, missingIdentity⟩
  | equalTaylorJetsNotAnalyticFuture =>
      rcases
          Countermodels.identical_taylor_jets_do_not_determine_nonanalytic_future_potentials with
        ⟨zeroJets, laterDifference, _nonanalytic⟩
      refine ⟨zeroJets, ?_⟩
      rw [laterDifference]
      norm_num
  | flatTaylorJetNotTimeAnalytic =>
      rcases
          Countermodels.identical_taylor_jets_do_not_determine_nonanalytic_future_potentials with
        ⟨zeroJets, _laterDifference, nonanalytic⟩
      exact ⟨zeroJets, nonanalytic⟩
  | timeOnlyGaugeNotTimeIndependentConstant =>
      rcases
          Countermodels.time_only_gauge_equivalence_does_not_mean_a_time_independent_constant with
        ⟨timeDependentGauge, _initialShift, _laterShift, nonconstant⟩
      exact ⟨timeDependentGauge, nonconstant⟩
  | fixedInitialDensityNotFixedInitialCurrent =>
      rcases Countermodels.a_fixed_initial_density_does_not_fix_the_initial_current with
        ⟨fixedDensity, _differentCurrent, currentNotFixed⟩
      exact ⟨fixedDensity, currentNotFixed⟩
  | stationarityNotPrintedActionDecomposition =>
      rcases
          Countermodels.stationarity_does_not_supply_the_universal_minus_external_density_action with
        ⟨stationary, _wrongAction, missingDecomposition⟩
      exact ⟨stationary, missingDecomposition⟩
  | universalActionNotInteractionIndependent =>
      rcases
          Countermodels.universal_density_action_is_not_independent_of_the_particle_interaction with
        ⟨decomposition, interactionDependence, notIndependent⟩
      exact ⟨⟨decomposition, interactionDependence⟩, notIndependent⟩
  | printedStationarityNotNonnegativeSecondVariation =>
      rcases
          Countermodels.the_printed_stationary_density_action_allows_negative_second_variation with
        ⟨stationary, _negativeVariation, notMinimum⟩
      exact ⟨stationary, notMinimum⟩
  | reconstructedDensityNotOrbitalEquation =>
      rcases
          Countermodels.reconstructed_density_does_not_supply_the_single_particle_orbital_equations with
        ⟨density, potential, missingOrbitalEquations⟩
      exact ⟨⟨density, potential⟩, missingOrbitalEquations⟩
  | externalHartreeNotExchangeCorrelation =>
      rcases
          Countermodels.external_and_hartree_terms_do_not_supply_the_exchange_correlation_action_derivative with
        ⟨density, hartreeOnly, _nonzeroExchangeCorrelation, missingXC⟩
      exact ⟨⟨density, hartreeOnly⟩, missingXC⟩
  | namedHartreeNotDensityInteractionIntegral =>
      rcases
          Countermodels.a_named_hartree_contribution_does_not_supply_its_density_interaction_integral with
        ⟨namedHartree, _wrongHartreeValue, missingIntegral⟩
      exact ⟨namedHartree, missingIntegral⟩
  | selectedRepresentabilityNotUniversalRepresentability =>
      rcases
          Countermodels.selected_density_representability_does_not_characterize_all_candidate_densities with
        ⟨selected, _otherCandidate, notUniversal⟩
      exact ⟨selected, notUniversal⟩

/--
Given the paper's explicit route certificates, the source map, dependency
ledger, epistemic ledger, semantic coverage, and countermodel matrix form one
checked fidelity certificate. No physical premise is hidden by this theorem:
the route certificates remain its explicit inputs.
-/
theorem fidelity_certificate
    {T : RungeGrossTypes}
    (context : SemanticContext T)
    (determination :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaugeQualifiedDetermination)
    (hydrodynamics :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityHydrodynamics)
    (action :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryDensityAction)
    (orbitals :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .effectiveOrbitalConstruction)
    (exactSchemes :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactSchemeComparison)
    (groundStateExtension :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .groundStateExtension)
    (scope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scopeAssessment)
    (complete :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  exact
    context.route_semantic_realization_is_exhaustive
      determination hydrodynamics action orbitals exactSchemes
        groundStateExtension scope complete route.id

end Fidelity

end PhysicsLogic.Papers.RungeGross1984
