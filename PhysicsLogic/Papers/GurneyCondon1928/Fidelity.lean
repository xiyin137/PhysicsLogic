import PhysicsLogic.Papers.GurneyCondon1928.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Gurney and Condon's 1928 Alpha Decay

Separate selected lower- and higher-energy wavefunction-overlap routes
support the qualitative decay-rate comparison; inverse-square scattering
consistency and the field-emission analogy remain distinct claims.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GurneyCondon1928

open PhysicsLogic.Logic

namespace Fidelity

def lowerWaveOverlapDecayDependencySteps : List StepId :=
  [.deriveLowerDecay, .stateLowerRadioactivitySetup,
    .supplyLowerWaveOverlapCalculation]

def higherWaveOverlapDecayDependencySteps : List StepId :=
  [.deriveHigherDecay, .stateHigherRadioactivitySetup,
    .supplyHigherWaveOverlapCalculation]

def overlapRateComparisonDependencySteps : List StepId :=
  [.deriveEnergyRateTrend] ++ lowerWaveOverlapDecayDependencySteps ++
    higherWaveOverlapDecayDependencySteps ++
    [.supplyOverlapRateComparisonCalculation]

def independentScatteringConsistencyDependencySteps : List StepId :=
  [.deriveScatteringConsistency] ++ lowerWaveOverlapDecayDependencySteps ++
    [.supplyScatteringConsistencyCalculation]

def qualifiedCompletePaperDependencySteps : List StepId :=
  [.assembleCompleteResult] ++ overlapRateComparisonDependencySteps ++
    [.deriveScatteringConsistency, .supplyScatteringConsistencyCalculation,
      .retainInterpretiveScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .lowerSetup,
     expectedSteps := [.stateLowerRadioactivitySetup] },
   { claim := .lowerWaveCalculation,
     expectedSteps := [.supplyLowerWaveOverlapCalculation] },
   { claim := .lowerDecayResult,
     expectedSteps := lowerWaveOverlapDecayDependencySteps },
   { claim := .higherSetup,
     expectedSteps := [.stateHigherRadioactivitySetup] },
   { claim := .higherWaveCalculation,
     expectedSteps := [.supplyHigherWaveOverlapCalculation] },
   { claim := .higherDecayResult,
     expectedSteps := higherWaveOverlapDecayDependencySteps },
   { claim := .comparisonCalculation,
     expectedSteps := [.supplyOverlapRateComparisonCalculation] },
   { claim := .comparisonResult,
     expectedSteps := overlapRateComparisonDependencySteps },
   { claim := .scatteringCalculation,
     expectedSteps := [.supplyScatteringConsistencyCalculation] },
   { claim := .scatteringResult,
     expectedSteps := independentScatteringConsistencyDependencySteps },
   { claim := .interpretiveScope,
     expectedSteps := [.retainInterpretiveScope] },
   { claim := .completeResult,
     expectedSteps := qualifiedCompletePaperDependencySteps }]

def interpretedWaveDecayStatuses : List JustificationStatus :=
  [.interpretiveInference, .physicalPrinciple, .paperDerivation]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .lowerSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .lowerWaveCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .lowerDecayResult,
     expectedStatuses := interpretedWaveDecayStatuses },
   { claim := .higherSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .higherWaveCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .higherDecayResult,
     expectedStatuses := interpretedWaveDecayStatuses },
   { claim := .comparisonCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .comparisonResult,
     expectedStatuses := interpretedWaveDecayStatuses },
   { claim := .scatteringCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .scatteringResult,
     expectedStatuses := interpretedWaveDecayStatuses },
   { claim := .interpretiveScope,
     expectedStatuses := [.interpretiveInference] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
       .physicalPrinciple] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .lowerWaveOverlapDecay, expectedRoutes := [] },
   { route := .higherWaveOverlapDecay, expectedRoutes := [] },
   { route := .overlapRateComparison,
     expectedRoutes := [.lowerWaveOverlapDecay, .higherWaveOverlapDecay] },
   { route := .scatteringConsistency,
     expectedRoutes := [.lowerWaveOverlapDecay] },
   { route := .interpretiveScope, expectedRoutes := [] },
   { route := .completeScopedResult,
     expectedRoutes := [.overlapRateComparison, .scatteringConsistency,
       .interpretiveScope] }]

inductive BoundaryId where
  | normalizedLifetimeRecordsNotExponentialLaw
  | zeroSurvivorMassNotConditionalLaw
  | classicalConfinementNotWavefunctionOverlap
  | finiteEscapeChanceNotPositiveObservationDuration
  | positiveEscapeRateNotExponentialSurvival
  | exponentialSurvivalNotConditionalHistoryIndependence
  | calculatedDecayNotIndependentScatteringCheck
  | fieldEmissionAnalogyNotNuclearOverlapDerivation
  | printedAlphaEnergyNotUraniumRange
  | uraniumRangeNotSubBarrierIncomingAlpha
  | subBarrierIncomingAlphaNotExteriorTurningPoint
  | exteriorTurningPointNotInverseSquareForce
  | forbiddenAlphaEnergyNotNonzeroWaveOverlap
  | positiveWaveOverlapNotSmallRelativeToSourceScale
  | positiveWaveOverlapNotPositiveEscapeChance
  | positiveWaveOverlapNotSubunitEscapeChance
  | exteriorWaveTailNotIndependentInteriorTail
  | interiorWaveTailNotIndependentExteriorTail
  | finiteEscapeChanceNotHistoryIndependence
  | finiteEscapeChanceNotArbitraryInstabilityPostulate
  | finiteOverlapNotPrintedQuantitativeTunnelingFormula
  | finiteOverlapNotGamowComplexEnergyCalculation
  | higherAlphaEnergyNotComparableNuclearPotentials
  | comparablePotentialsNotUniversalEnergyRateOrdering
  | subBarrierIncomingAlphaNotNuclearPenetration
  | subBarrierIncomingAlphaNotTurningCalculation
  | exteriorTurningNotInverseSquareScatteringProof
  | atomicFieldReversalNotNuclearEscapeDerivation
  | finiteEscapeChanceNotExplosiveAlphaEjection
  | exteriorTurningNotIndependentScatteringAnalysis
deriving DecidableEq, Repr

open RadioactiveDisintegrationFramework.Countermodels
open WaveOverlapChanceReadout.Countermodels
open PhysicsLogic.Framework.FiniteBarrierMetastableDecayContext.Countermodels

noncomputable def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .normalizedLifetimeRecordsNotExponentialLaw =>
      PaperFidelity.Separates
        fixedNuclearDecayRecordLaw.NormalizedPositiveTimeLawAt
        (∃ rate, fixedNuclearDecayRecordLaw.PositiveExponentialTailAt rate)
  | .zeroSurvivorMassNotConditionalLaw =>
      PaperFidelity.Separates
        (fixedNuclearDecayRecordLaw.NormalizedPositiveTimeLawAt ∧
          fixedNuclearDecayRecordLaw.survivalProbabilityAt 1 = 0)
        (fixedNuclearDecayRecordLaw.conditionalSurvivalProbabilityAt 1 1 +
          fixedNuclearDecayRecordLaw.conditionalEscapeProbabilityAt 1 1 = 1)
  | .classicalConfinementNotWavefunctionOverlap =>
      PaperFidelity.Separates
        (ClassicalConfinementAt classicallyConfinedWithoutOverlap)
        (WavefunctionOverlapAt classicallyConfinedWithoutOverlap)
  | .finiteEscapeChanceNotPositiveObservationDuration =>
      PaperFidelity.Separates
        finiteEscapeChanceWithoutPositiveObservationDuration.SmallFiniteEscapeChanceAt
        finiteEscapeChanceWithoutPositiveObservationDuration.ValueDomainAt
  | .positiveEscapeRateNotExponentialSurvival =>
      PaperFidelity.Separates
        (0 < positiveNuclearRateWithoutSurvivalLaw.decayRateValue)
        positiveNuclearRateWithoutSurvivalLaw.PositiveExponentialSurvivalLawAt
  | .exponentialSurvivalNotConditionalHistoryIndependence =>
      PaperFidelity.Separates
        exponentialNuclearSurvivalWithAgeDependentChance.PositiveExponentialSurvivalLawAt
        exponentialNuclearSurvivalWithAgeDependentChance.ConditionalFutureProbabilitiesConsistentAt
  | .calculatedDecayNotIndependentScatteringCheck =>
      PaperFidelity.Separates
        (CompletedDecayCalculationAt decayWithoutScatteringConsistency)
        (InverseSquareScatteringConsistencyAt
          decayWithoutScatteringConsistency)
  | .fieldEmissionAnalogyNotNuclearOverlapDerivation =>
      PaperFidelity.Separates
        (FieldEmissionAnalogyAt fieldEmissionWithoutNuclearOverlap)
        (NuclearWaveOverlapDerivationAt fieldEmissionWithoutNuclearOverlap)
  | .printedAlphaEnergyNotUraniumRange =>
      PaperFidelity.Separates
        (HasPrintedFourMillionVoltAlphaAt
          fourMillionVoltAlphaWithWrongUraniumRange)
        (HasPrintedUraniumAlphaRangeAt
          fourMillionVoltAlphaWithWrongUraniumRange)
  | .uraniumRangeNotSubBarrierIncomingAlpha =>
      PaperFidelity.Separates
        (HasPrintedUraniumAlphaRangeAt
          printedUraniumRangeWithBarrierCrossingIncidentAlpha)
        (HasSubBarrierIncomingAlphaAt
          printedUraniumRangeWithBarrierCrossingIncidentAlpha)
  | .subBarrierIncomingAlphaNotExteriorTurningPoint =>
      PaperFidelity.Separates
        (HasSubBarrierIncomingAlphaAt
          subBarrierIncidentAlphaWithoutExteriorTurningPoint)
        (HasExteriorCoulombTurningPointAt
          subBarrierIncidentAlphaWithoutExteriorTurningPoint)
  | .exteriorTurningPointNotInverseSquareForce =>
      PaperFidelity.Separates
        (HasExteriorCoulombTurningPointAt
          exteriorCoulombTurningWithoutInverseSquareForce)
        (HasInverseSquareForceAtExteriorTurningPoint
          exteriorCoulombTurningWithoutInverseSquareForce)
  | .forbiddenAlphaEnergyNotNonzeroWaveOverlap =>
      PaperFidelity.Separates
        (HasPositiveClassicallyForbiddenSourceAlpha
          physicalGurneyZeroWaveOverlapControl)
        (PhysicalGurneyCondonFiniteOverlapChanceAt
          physicalGurneyZeroWaveOverlapControl)
  | .positiveWaveOverlapNotSmallRelativeToSourceScale =>
      PaperFidelity.Separates
        (HasPositiveSourceWaveOverlap physicalGurneyNonsmallWaveOverlapControl)
        (PhysicalGurneyCondonFiniteOverlapChanceAt
          physicalGurneyNonsmallWaveOverlapControl)
  | .positiveWaveOverlapNotPositiveEscapeChance =>
      PaperFidelity.Separates
        (HasPositiveSourceWaveOverlap physicalGurneyZeroEscapeChanceControl)
        (PhysicalGurneyCondonFiniteOverlapChanceAt
          physicalGurneyZeroEscapeChanceControl)
  | .positiveWaveOverlapNotSubunitEscapeChance =>
      PaperFidelity.Separates
        (HasPositiveSourceWaveOverlap physicalGurneyUnitEscapeChanceControl)
        (PhysicalGurneyCondonFiniteOverlapChanceAt
          physicalGurneyUnitEscapeChanceControl)
  | .exteriorWaveTailNotIndependentInteriorTail =>
      PaperFidelity.Separates
        (physicalGurneyMissingInteriorWaveTailControl.exteriorWaveExponentialTailRetained =
          true)
        (PhysicalGurneyCondonFiniteOverlapChanceAt
          physicalGurneyMissingInteriorWaveTailControl)
  | .interiorWaveTailNotIndependentExteriorTail =>
      PaperFidelity.Separates
        (physicalGurneyMissingExteriorWaveTailControl.interiorWaveExponentialTailRetained =
          true)
        (PhysicalGurneyCondonFiniteOverlapChanceAt
          physicalGurneyMissingExteriorWaveTailControl)
  | .finiteEscapeChanceNotHistoryIndependence =>
      PaperFidelity.Separates
        (HasStrictlyInteriorSourceEscapeChance
          physicalGurneyHistoryDependentChanceControl)
        (PhysicalGurneyCondonFiniteOverlapChanceAt
          physicalGurneyHistoryDependentChanceControl)
  | .finiteEscapeChanceNotArbitraryInstabilityPostulate =>
      PaperFidelity.Separates
        (HasStrictlyInteriorSourceEscapeChance
          physicalGurneyRequiredArbitraryInstabilityControl)
        (PhysicalGurneyCondonFiniteOverlapChanceAt
          physicalGurneyRequiredArbitraryInstabilityControl)
  | .finiteOverlapNotPrintedQuantitativeTunnelingFormula =>
      PaperFidelity.Separates
        (HasPositiveSourceWaveOverlap
          physicalGurneyClaimedPrintedDecayFormulaControl)
        (PhysicalGurneyCondonFiniteOverlapChanceAt
          physicalGurneyClaimedPrintedDecayFormulaControl)
  | .finiteOverlapNotGamowComplexEnergyCalculation =>
      PaperFidelity.Separates
        (HasPositiveSourceWaveOverlap
          physicalGurneyClaimedComplexEnergyCalculationControl)
        (PhysicalGurneyCondonFiniteOverlapChanceAt
          physicalGurneyClaimedComplexEnergyCalculationControl)
  | .higherAlphaEnergyNotComparableNuclearPotentials =>
      PaperFidelity.Separates
        (HasIncreasingSourceAlphaEnergy
          physicalGurneyMissingComparablePotentialControl)
        (PhysicalGurneyCondonConditionalOverlapOrderingAt
          physicalGurneyMissingComparablePotentialControl)
  | .comparablePotentialsNotUniversalEnergyRateOrdering =>
      PaperFidelity.Separates
        (physicalGurneyClaimedUniversalEnergyOrderingControl.comparableNuclearPotentialProfiles =
          true)
        (PhysicalGurneyCondonConditionalOverlapOrderingAt
          physicalGurneyClaimedUniversalEnergyOrderingControl)
  | .subBarrierIncomingAlphaNotNuclearPenetration =>
      PaperFidelity.Separates
        (HasSubBarrierSourceIncomingAlpha
          physicalGurneyIncomingAlphaReachesNucleusControl)
        (PhysicalGurneyCondonScatteringAndAnalogyAt
          physicalGurneyIncomingAlphaReachesNucleusControl)
  | .subBarrierIncomingAlphaNotTurningCalculation =>
      PaperFidelity.Separates
        (HasSubBarrierSourceIncomingAlpha
          physicalGurneyMissingIncomingTurningPointControl)
        (PhysicalGurneyCondonScatteringAndAnalogyAt
          physicalGurneyMissingIncomingTurningPointControl)
  | .exteriorTurningNotInverseSquareScatteringProof =>
      PaperFidelity.Separates
        (physicalGurneyBrokenInverseSquareScatteringControl.incomingAlphaTurnsBeforeNuclearInterior =
          true)
        (PhysicalGurneyCondonScatteringAndAnalogyAt
          physicalGurneyBrokenInverseSquareScatteringControl)
  | .atomicFieldReversalNotNuclearEscapeDerivation =>
      PaperFidelity.Separates
        (physicalGurneyAnalogyClaimedAsNuclearDerivationControl.appliedFieldReversesAtomicAttraction =
          true)
        (PhysicalGurneyCondonScatteringAndAnalogyAt
          physicalGurneyAnalogyClaimedAsNuclearDerivationControl)
  | .finiteEscapeChanceNotExplosiveAlphaEjection =>
      PaperFidelity.Separates
        (HasStrictlyInteriorSourceEscapeChance
          physicalGurneyClaimedExplosiveAlphaEjectionControl)
        (PhysicalGurneyCondonScatteringAndAnalogyAt
          physicalGurneyClaimedExplosiveAlphaEjectionControl)
  | .exteriorTurningNotIndependentScatteringAnalysis =>
      PaperFidelity.Separates
        (physicalGurneyMissingIndependentScatteringControl.incomingAlphaTurnsBeforeNuclearInterior =
          true)
        (PhysicalGurneyCondonScatteringAndAnalogyAt
          physicalGurneyMissingIndependentScatteringControl)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 16000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | normalizedLifetimeRecordsNotExponentialLaw =>
      exact a_normalized_record_law_does_not_supply_the_observed_exponential_law
  | zeroSurvivorMassNotConditionalLaw =>
      exact an_empty_survivor_sample_does_not_define_future_chances
  | classicalConfinementNotWavefunctionOverlap =>
      exact classical_confinement_does_not_supply_wavefunction_overlap
  | finiteEscapeChanceNotPositiveObservationDuration =>
      exact finite_escape_chance_does_not_supply_a_positive_observation_duration
  | positiveEscapeRateNotExponentialSurvival =>
      exact a_positive_escape_rate_does_not_supply_exponential_survival
  | exponentialSurvivalNotConditionalHistoryIndependence =>
      exact
        exponential_survival_without_conditioning_does_not_ensure_history_independence
  | calculatedDecayNotIndependentScatteringCheck =>
      exact a_decay_calculation_does_not_supply_the_scattering_consistency_check
  | fieldEmissionAnalogyNotNuclearOverlapDerivation =>
      exact field_emission_analogy_is_not_the_nuclear_decay_derivation
  | printedAlphaEnergyNotUraniumRange =>
      exact the_four_million_volt_alpha_example_does_not_fix_the_uranium_range
  | uraniumRangeNotSubBarrierIncomingAlpha =>
      exact the_uranium_range_does_not_supply_a_sub_barrier_incoming_alpha
  | subBarrierIncomingAlphaNotExteriorTurningPoint =>
      exact sub_barrier_incident_energy_does_not_fix_the_exterior_turning_point
  | exteriorTurningPointNotInverseSquareForce =>
      exact an_exterior_turning_point_does_not_fix_the_inverse_square_force
  | forbiddenAlphaEnergyNotNonzeroWaveOverlap =>
      exact forbidden_alpha_energy_does_not_supply_nonzero_wave_overlap
  | positiveWaveOverlapNotSmallRelativeToSourceScale =>
      exact positive_overlap_does_not_make_it_small_relative_to_the_source_scale
  | positiveWaveOverlapNotPositiveEscapeChance =>
      exact positive_overlap_does_not_supply_positive_escape_chance
  | positiveWaveOverlapNotSubunitEscapeChance =>
      exact positive_overlap_does_not_keep_escape_probability_below_one
  | exteriorWaveTailNotIndependentInteriorTail =>
      exact the_exterior_wave_tail_does_not_supply_the_independent_interior_tail
  | interiorWaveTailNotIndependentExteriorTail =>
      exact the_interior_wave_tail_does_not_supply_the_independent_exterior_tail
  | finiteEscapeChanceNotHistoryIndependence =>
      exact finite_escape_probability_does_not_supply_history_independence
  | finiteEscapeChanceNotArbitraryInstabilityPostulate =>
      exact finite_escape_chance_does_not_require_an_arbitrary_instability_postulate
  | finiteOverlapNotPrintedQuantitativeTunnelingFormula =>
      exact a_finite_overlap_does_not_print_a_quantitative_tunneling_formula
  | finiteOverlapNotGamowComplexEnergyCalculation =>
      exact a_finite_overlap_does_not_supply_gamows_complex_energy_calculation
  | higherAlphaEnergyNotComparableNuclearPotentials =>
      exact higher_alpha_energy_does_not_supply_similar_nuclear_potentials
  | comparablePotentialsNotUniversalEnergyRateOrdering =>
      exact comparable_potentials_do_not_establish_universal_energy_rate_ordering
  | subBarrierIncomingAlphaNotNuclearPenetration =>
      exact a_sub_barrier_incoming_alpha_does_not_reach_the_nuclear_region
  | subBarrierIncomingAlphaNotTurningCalculation =>
      exact incoming_sub_barrier_energy_does_not_supply_the_turning_calculation
  | exteriorTurningNotInverseSquareScatteringProof =>
      exact an_exterior_turning_point_does_not_prove_inverse_square_scattering
  | atomicFieldReversalNotNuclearEscapeDerivation =>
      exact atomic_field_reversal_does_not_derive_nuclear_alpha_escape
  | finiteEscapeChanceNotExplosiveAlphaEjection =>
      exact a_finite_nuclear_escape_chance_does_not_require_explosive_ejection
  | exteriorTurningNotIndependentScatteringAnalysis =>
      exact an_exterior_turning_point_does_not_supply_independent_scattering_analysis

theorem fidelity_certificate
    {T : GurneyCondonTypes}
    (context : SemanticContext T)
    (lower : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowerWaveOverlapDecay)
    (higher : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherWaveOverlapDecay)
    (comparison : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .overlapRateComparison)
    (scattering : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scatteringConsistency)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interpretiveScope)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | lowerWaveOverlapDecay => exact lower
  | higherWaveOverlapDecay => exact higher
  | overlapRateComparison => exact comparison
  | scatteringConsistency => exact scattering
  | interpretiveScope => exact scope
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.GurneyCondon1928
