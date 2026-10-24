import PhysicsLogic.Papers.Gamow1928.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Gamow's 1928 Alpha-Decay Argument

The finite barrier, complex-energy outgoing state, separate radial branches,
printed decay formulas, qualified Geiger-Nuttall comparison, unknown nuclear
potential, and merely expected gamma mechanism have distinct logical roles.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Gamow1928

open PhysicsLogic.Logic

namespace Fidelity

def rectangularPenetrationDependencySteps : List StepId :=
  [.deriveRectangularPenetration, .stateClassicalBarrier,
    .calculateRectangularBarrier]

def rectangularWaveFormulaDependencySteps : List StepId :=
  [.retainSimpleBarrierWaveFormula] ++
    rectangularPenetrationDependencySteps

def orderedFiniteBarrierTransmissionDependencySteps : List StepId :=
  [.deriveOrderedFiniteBarrierTransmission] ++
    rectangularPenetrationDependencySteps

def complexEnergyDampingDependencySteps : List StepId :=
  [.deriveDampedDecay] ++ rectangularPenetrationDependencySteps ++
    [.calculateDampedOutgoingState]

def printedSimpleDecayFormulaDependencySteps : List StepId :=
  [.retainSimpleBarrierDecayFormula] ++
    complexEnergyDampingDependencySteps

def lowerRadialDecayDependencySteps : List StepId :=
  [.deriveLowerRadialDecay] ++ complexEnergyDampingDependencySteps ++
    [.stateLowerRadialSetup, .calculateLowerRadialDecay]

def lowerEquationSixDependencySteps : List StepId :=
  [.retainLowerEquationSixFormula] ++ lowerRadialDecayDependencySteps

def higherRadialDecayDependencySteps : List StepId :=
  [.deriveHigherRadialDecay] ++ complexEnergyDampingDependencySteps ++
    [.stateHigherRadialSetup, .calculateHigherRadialDecay]

def higherEquationSixDependencySteps : List StepId :=
  [.retainHigherEquationSixFormula] ++ higherRadialDecayDependencySteps

def geigerNuttallComparisonDependencySteps : List StepId :=
  [.deriveGeigerNuttallResult, .deriveLowerRadialDecay,
    .deriveDampedDecay, .deriveRectangularPenetration,
    .stateClassicalBarrier, .calculateRectangularBarrier,
    .calculateDampedOutgoingState, .stateLowerRadialSetup,
    .calculateLowerRadialDecay, .deriveHigherRadialDecay,
    .stateHigherRadialSetup, .calculateHigherRadialDecay,
    .calculateGeigerNuttallRelation]

def equationSevenDependencySteps : List StepId :=
  [.retainEquationSevenFormula] ++
    geigerNuttallComparisonDependencySteps

def unresolvedNuclearAndGammaScopeDependencySteps : List StepId :=
  [.assembleQualifiedScope, .retainUnknownPotential,
    .retainGammaAccompaniment, .retainTransitionGammaExpectation,
    .retainOpenTransitionGammaMechanism]

def completeQualifiedArgumentDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveRectangularPenetration,
    .stateClassicalBarrier, .calculateRectangularBarrier,
    .deriveDampedDecay, .calculateDampedOutgoingState,
    .deriveLowerRadialDecay, .stateLowerRadialSetup,
    .calculateLowerRadialDecay, .deriveHigherRadialDecay,
    .stateHigherRadialSetup, .calculateHigherRadialDecay,
    .deriveGeigerNuttallResult, .calculateGeigerNuttallRelation,
    .assembleQualifiedScope, .retainUnknownPotential,
    .retainGammaAccompaniment, .retainTransitionGammaExpectation,
    .retainOpenTransitionGammaMechanism]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .classicalSetup, expectedSteps := [.stateClassicalBarrier] },
   { claim := .rectangularCalculation,
     expectedSteps := [.calculateRectangularBarrier] },
   { claim := .rectangularResult,
     expectedSteps := rectangularPenetrationDependencySteps },
   { claim := .rectangularFormula,
     expectedSteps := rectangularWaveFormulaDependencySteps },
   { claim := .rectangularTransmission,
     expectedSteps := orderedFiniteBarrierTransmissionDependencySteps },
   { claim := .dampedCalculation,
     expectedSteps := [.calculateDampedOutgoingState] },
   { claim := .dampedResult,
     expectedSteps := complexEnergyDampingDependencySteps },
   { claim := .dampedFormula,
     expectedSteps := printedSimpleDecayFormulaDependencySteps },
   { claim := .lowerRadialSetup,
     expectedSteps := [.stateLowerRadialSetup] },
   { claim := .lowerRadialCalculation,
     expectedSteps := [.calculateLowerRadialDecay] },
   { claim := .lowerRadialResult,
     expectedSteps := lowerRadialDecayDependencySteps },
   { claim := .lowerRadialFormula,
     expectedSteps := lowerEquationSixDependencySteps },
   { claim := .higherRadialSetup,
     expectedSteps := [.stateHigherRadialSetup] },
   { claim := .higherRadialCalculation,
     expectedSteps := [.calculateHigherRadialDecay] },
   { claim := .higherRadialResult,
     expectedSteps := higherRadialDecayDependencySteps },
   { claim := .higherRadialFormula,
     expectedSteps := higherEquationSixDependencySteps },
   { claim := .geigerCalculation,
     expectedSteps := [.calculateGeigerNuttallRelation] },
   { claim := .geigerResult,
     expectedSteps := geigerNuttallComparisonDependencySteps },
   { claim := .geigerFormula,
     expectedSteps := equationSevenDependencySteps },
   { claim := .potentialUnknown,
     expectedSteps := [.retainUnknownPotential] },
   { claim := .gammaAccompaniment,
     expectedSteps := [.retainGammaAccompaniment] },
   { claim := .transitionGammaExpectation,
     expectedSteps := [.retainTransitionGammaExpectation] },
   { claim := .transitionGammaMechanismOpen,
     expectedSteps := [.retainOpenTransitionGammaMechanism] },
   { claim := .qualifiedScope,
     expectedSteps := unresolvedNuclearAndGammaScopeDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeQualifiedArgumentDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .classicalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .rectangularCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .rectangularResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation] },
   { claim := .rectangularFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation] },
   { claim := .rectangularTransmission,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation] },
   { claim := .dampedCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .dampedResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation] },
   { claim := .dampedFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation] },
   { claim := .lowerRadialSetup,
     expectedStatuses := [.paperDerivation] },
   { claim := .lowerRadialCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .lowerRadialResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation] },
   { claim := .lowerRadialFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation] },
   { claim := .higherRadialSetup,
     expectedStatuses := [.paperDerivation] },
   { claim := .higherRadialCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .higherRadialResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation] },
   { claim := .higherRadialFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation] },
   { claim := .geigerCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .geigerResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .controlledApproximation] },
   { claim := .geigerFormula,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
       .physicalPrinciple, .controlledApproximation] },
   { claim := .potentialUnknown, expectedStatuses := [.openObligation] },
   { claim := .gammaAccompaniment,
     expectedStatuses := [.importedResult] },
   { claim := .transitionGammaExpectation,
     expectedStatuses := [.authorExpectation] },
   { claim := .transitionGammaMechanismOpen,
     expectedStatuses := [.openObligation] },
   { claim := .qualifiedScope,
     expectedStatuses := [.logicalRule, .openObligation,
       .importedResult, .authorExpectation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation, .interpretiveInference,
       .logicalRule, .openObligation, .importedResult,
       .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .rectangularPenetration, expectedRoutes := [] },
   { route := .dampedOutgoingDecay,
     expectedRoutes := [.rectangularPenetration] },
   { route := .lowerRadialDecay,
     expectedRoutes := [.dampedOutgoingDecay] },
   { route := .higherRadialDecay,
     expectedRoutes := [.dampedOutgoingDecay] },
   { route := .geigerNuttallComparison,
     expectedRoutes := [.lowerRadialDecay, .higherRadialDecay] },
   { route := .qualifiedScope, expectedRoutes := [] },
   { route := .completeScopedResult,
     expectedRoutes := [.rectangularPenetration, .dampedOutgoingDecay,
       .lowerRadialDecay, .higherRadialDecay, .geigerNuttallComparison,
       .qualifiedScope] }]

inductive BoundaryId where
  | coherentOccupationRevivalNotDecayTimeLaw
  | equalWaveDensitiesNotEqualCurrents
  | nonzeroStandingWaveNotTransmittedCurrent
  | printedCosineNotActualDerivative
  | realEnergyOutgoingFluxNotConservation
  | dampedConservationNotNarrowWidth
  | finiteInteriorNotGlobalNormalization
  | exactMatchingNotLeadingExponential
  | literalEquationSixNotProbabilityExponent
  | logSlopeNotBaseIndependent
  | centrifugalSuppressionNotZeroEscape
  | energyOrderWithoutCommonWidthNotTransmissionOrder
  | classicalBarrierNotComplexEnergyDamping
  | expectedGammaAssociationNotEstablishedMechanism
  | qualitativeEnergyTrendNotExactGeigerNuttallLaw
  | orderedEnergiesAndPositiveRatesNotFasterDecay
  | higherLogApproximationNotReferenceCalibration
  | calibratedLogErrorsNotResolvedRateOrder
  | nonstrictErrorMarginNotStrictRateOrder
  | positiveDecayRateNotExponentialSurvivalLaw
  | positiveDecayRateNotPrintedEquationSix
  | namedDampedOutgoingCalculationNotPrintedEquationFive
deriving DecidableEq, Repr

open AlphaDecayFramework.Countermodels
open WaveMechanics.Countermodels
open BarrierMechanics.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .coherentOccupationRevivalNotDecayTimeLaw =>
      PaperFidelity.Separates NormalizedCoherentRevivalAt
        (∃ records : PhysicsLogic.Framework.DecayTimeRecordLaw Real,
          records.NormalizedPositiveTimeLawAt ∧ records.RepresentsSurvivalAt recurrentInteriorProbability)
  | .equalWaveDensitiesNotEqualCurrents =>
      PaperFidelity.Separates
        (∀ coordinate, WaveMechanics.density positivePhaseWave coordinate =
          WaveMechanics.density negativePhaseWave coordinate)
        (WaveMechanics.current (2 * Real.pi) 1 positivePhaseWave 0 =
          WaveMechanics.current (2 * Real.pi) 1 negativePhaseWave 0)
  | .nonzeroStandingWaveNotTransmittedCurrent =>
      PaperFidelity.Separates
        (standingWave 0 ≠ 0)
        (WaveMechanics.current (2 * Real.pi) 1 standingWave 0 ≠ 0)
  | .printedCosineNotActualDerivative =>
      PaperFidelity.Separates (HasDerivAt Real.cos 0 0)
        (HasDerivAt Real.cos (-Real.cos 0) 0)
  | .realEnergyOutgoingFluxNotConservation =>
      PaperFidelity.Separates
        (0 < WaveMechanics.outwardFlux (2 * Real.pi) 1 (1 : Real) outgoingChirp 1 0)
        (WaveMechanics.ConservesInteriorProbabilityAt (2 * Real.pi) 1 (1 : Real) outgoingChirp 1 0)
  | .dampedConservationNotNarrowWidth =>
      PaperFidelity.Separates
        (∀ time, WaveMechanics.ConservesInteriorProbabilityAt (2 * Real.pi) 1
          ((1 : Complex) + Complex.I * ((2 * Real.pi) * 1 / (4 * Real.pi) : Real))
          outgoingChirp 1 time)
        (|(1 : Real)| * (2 * Real.pi) / 1 < 1)
  | .finiteInteriorNotGlobalNormalization =>
      PaperFidelity.Separates
        ((∫ coordinate in (-1 : Real)..1, WaveMechanics.density outgoingChirp coordinate) = 2)
        (MeasureTheory.Integrable (WaveMechanics.density outgoingChirp) MeasureTheory.volume)
  | .exactMatchingNotLeadingExponential =>
      PaperFidelity.Separates (MatchedRectangularControlAt 1)
        (exactRectangularTransmission 1 = Real.exp (-1) ^ 2)
  | .literalEquationSixNotProbabilityExponent =>
      PaperFidelity.Separates
        (BarrierMechanics.barrierAction (fun _ => 2) 1 0 1 = 1)
        (BarrierMechanics.literalEquationSixRate (1 / 2) (2 * Real.pi) 1
            (BarrierMechanics.barrierAction (fun _ => 2) 1 0 1) =
          BarrierMechanics.probabilityExponentRate (1 / 2) (2 * Real.pi) 1
            (BarrierMechanics.barrierAction (fun _ => 2) 1 0 1))
  | .logSlopeNotBaseIndependent =>
      PaperFidelity.Separates
        (HasDerivAt (fun energy : Real => Real.log (Real.exp energy) / Real.log (Real.exp 2)) (1 / 2 : Real) 0)
        (HasDerivAt (fun energy : Real => Real.log (Real.exp energy) / Real.log (Real.exp 2)) (1 : Real) 0)
  | .centrifugalSuppressionNotZeroEscape =>
      PaperFidelity.Separates
        (IntervalIntegrable
            (fun radius => Real.sqrt (centrifugalControlPotential 1 radius - 1))
            MeasureTheory.volume 1 2 ∧
          (∀ radius, 0 < radius -> centrifugalControlPotential 0 radius < centrifugalControlPotential 1 radius) ∧
          0 < centrifugalControlRate 1 ∧ centrifugalControlRate 1 < centrifugalControlRate 0)
        (centrifugalControlRate 1 = 0)
  | .energyOrderWithoutCommonWidthNotTransmissionOrder =>
      PaperFidelity.Separates
        (SimpleBarrierFormulaReadout.Countermodels.OrderedSubBarrierTransmissionAt
          SimpleBarrierFormulaReadout.Countermodels.unequalWidthsReverseEnergyTransmissionOrdering)
        (SimpleBarrierFormulaReadout.Countermodels.unequalWidthsReverseEnergyTransmissionOrdering.lowerTransmissionValue <
          SimpleBarrierFormulaReadout.Countermodels.unequalWidthsReverseEnergyTransmissionOrdering.higherTransmissionValue)
  | .classicalBarrierNotComplexEnergyDamping =>
      PaperFidelity.Separates
        (ClassicallyForbiddenBarrierAt forbiddenBarrierWithoutComplexEnergy)
        (ComplexEnergyDampingAt forbiddenBarrierWithoutComplexEnergy)
  | .expectedGammaAssociationNotEstablishedMechanism =>
      PaperFidelity.Separates
        (ExpectedTransitionGammaAssociationAt
          expectedGammaAssociationWithoutMechanism)
        (GammaMechanismEstablishedAt
          expectedGammaAssociationWithoutMechanism)
  | .qualitativeEnergyTrendNotExactGeigerNuttallLaw =>
      PaperFidelity.Separates
        (QualitativeEnergyRateTrendAt qualitativeTrendWithoutExactLaw)
        (ExactLogLinearLawAt qualitativeTrendWithoutExactLaw)
  | .orderedEnergiesAndPositiveRatesNotFasterDecay =>
      PaperFidelity.Separates
        (OrderedEnergiesAndPositiveRatesAt orderedEnergiesWithoutFasterDecay)
        (IncreasingDecayRatesAt orderedEnergiesWithoutFasterDecay)
  | .positiveDecayRateNotExponentialSurvivalLaw =>
      PaperFidelity.Separates
        (0 < gamowPositiveRateWithoutExponentialSurvival.decayRateValue)
        gamowPositiveRateWithoutExponentialSurvival.PositiveExponentialSurvivalLawAt
  | .higherLogApproximationNotReferenceCalibration =>
      PaperFidelity.Separates
        (LogRateComparison.Countermodels.uncalibrated.PositiveComparison ∧
          LogRateComparison.Countermodels.uncalibrated.HigherApproximation ∧
          LogRateComparison.Countermodels.uncalibrated.ResolvesTrend)
        LogRateComparison.Countermodels.uncalibrated.ReferenceCalibration
  | .calibratedLogErrorsNotResolvedRateOrder =>
      PaperFidelity.Separates LogRateComparison.Countermodels.unresolved.CalibratedComparison
        (LogRateComparison.Countermodels.unresolved.lowerRate <
          LogRateComparison.Countermodels.unresolved.higherRate)
  | .nonstrictErrorMarginNotStrictRateOrder =>
      PaperFidelity.Separates
        (LogRateComparison.Countermodels.threshold.CalibratedComparison ∧
          LogRateComparison.Countermodels.threshold.lowerError +
              LogRateComparison.Countermodels.threshold.higherError ≤
            LogRateComparison.Countermodels.threshold.slope *
              LogRateComparison.Countermodels.threshold.energyIncrement)
        (LogRateComparison.Countermodels.threshold.lowerRate <
          LogRateComparison.Countermodels.threshold.higherRate)
  | .positiveDecayRateNotPrintedEquationSix =>
      PaperFidelity.Separates
        (hasPositiveDecayRate wrongEquationSixRateModel)
        (retainsEquationSixExponentialShape wrongEquationSixRateModel)
  | .namedDampedOutgoingCalculationNotPrintedEquationFive =>
      PaperFidelity.Separates
        (hasNamedDampedOutgoingCalculation
          wrongNamedDampedOutgoingCalculation)
        (retainsEquationFiveSimpleDecayFormula
          wrongNamedDampedOutgoingCalculation)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 25000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | coherentOccupationRevivalNotDecayTimeLaw =>
      exact normalized_coherent_occupation_does_not_supply_a_decay_time_law
  | equalWaveDensitiesNotEqualCurrents =>
      exact equal_densities_do_not_determine_probability_current
  | nonzeroStandingWaveNotTransmittedCurrent =>
      exact nonzero_standing_wave_is_not_a_nonzero_transmitted_current
  | printedCosineNotActualDerivative =>
      exact actual_cosine_derivative_rejects_the_printed_cosine_derivative_term
  | realEnergyOutgoingFluxNotConservation =>
      exact real_energy_outgoing_chirp_violates_conservation
  | dampedConservationNotNarrowWidth =>
      exact damped_conservation_does_not_supply_a_narrow_width
  | finiteInteriorNotGlobalNormalization =>
      exact finite_interior_probability_does_not_globally_normalize_an_outgoing_wave
  | exactMatchingNotLeadingExponential =>
      exact exact_rectangular_transmission_is_not_the_leading_exponential 1 (by norm_num)
  | literalEquationSixNotProbabilityExponent =>
      exact actual_barrier_action_does_not_identify_the_two_printed_rate_readings
  | logSlopeNotBaseIndependent =>
      exact actual_log_rate_slope_depends_on_the_logarithm_base
  | centrifugalSuppressionNotZeroEscape =>
      rcases centrifugal_suppression_does_not_make_the_decay_rate_zero with
        ⟨raised, positive, ordered, nonzero⟩
      exact ⟨⟨centrifugal_control_has_finite_integral 1, raised, positive, ordered⟩, nonzero⟩
  | energyOrderWithoutCommonWidthNotTransmissionOrder =>
      exact
        SimpleBarrierFormulaReadout.Countermodels.energy_order_without_a_common_width_does_not_order_transmission
  | classicalBarrierNotComplexEnergyDamping =>
      exact
        a_classically_forbidden_barrier_does_not_supply_the_complex_energy_step
  | expectedGammaAssociationNotEstablishedMechanism =>
      exact
        an_expected_transition_gamma_association_is_not_an_established_mechanism
  | qualitativeEnergyTrendNotExactGeigerNuttallLaw =>
      exact
        a_qualitative_energy_rate_trend_does_not_supply_an_exact_linear_law
  | orderedEnergiesAndPositiveRatesNotFasterDecay =>
      exact
        ordered_energies_and_positive_rates_do_not_force_faster_decay
  | positiveDecayRateNotExponentialSurvivalLaw =>
      exact a_positive_decay_constant_does_not_supply_the_survival_law
  | higherLogApproximationNotReferenceCalibration =>
      exact LogRateComparison.Countermodels.exact_higher_approximation_does_not_calibrate_the_reference
  | calibratedLogErrorsNotResolvedRateOrder =>
      exact LogRateComparison.Countermodels.bounded_two_endpoint_errors_can_reverse_the_actual_rate_order
  | nonstrictErrorMarginNotStrictRateOrder =>
      exact LogRateComparison.Countermodels.a_nonstrict_error_margin_allows_equal_actual_decay_rates
  | positiveDecayRateNotPrintedEquationSix =>
      exact positive_decay_rate_does_not_supply_equation_six_exponential_formula
  | namedDampedOutgoingCalculationNotPrintedEquationFive =>
      exact
        named_damped_outgoing_calculation_does_not_supply_equation_five_formula

theorem fidelity_certificate
    {T : GamowTypes}
    (context : SemanticContext T)
    (rectangular : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rectangularPenetration)
    (damped : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dampedOutgoingDecay)
    (lower : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowerRadialDecay)
    (higher : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherRadialDecay)
    (comparison : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .geigerNuttallComparison)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | rectangularPenetration => exact rectangular
  | dampedOutgoingDecay => exact damped
  | lowerRadialDecay => exact lower
  | higherRadialDecay => exact higher
  | geigerNuttallComparison => exact comparison
  | qualifiedScope => exact scope
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.Gamow1928
