import PhysicsLogic.Papers.Nakano1956.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Nakano's 1956 Conductivity Theory

Causal arbitrary-time response, thermal correlation, static conductivity,
the printed equations, and the separately assumed relaxation-time
approximation are distinct logical and physical claims.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Nakano1956

open PhysicsLogic.Logic

namespace Fidelity

universe
  uRegime uSystem uTemperature uTime uProtocol uForce uFlux uHamiltonian
  uKernel uTransport uSubsystem uInteraction uObservable

def causalResponseDependencySteps : List StepId :=
  [.deriveResponseResult, .stateResponseSetup,
    .supplyResponseCalculation]

def printedResponseFormulaDependencySteps : List StepId :=
  [.retainResponseFormula, .stateResponseSetup,
    .supplyResponseCalculation]

def exactStaticConductivityDependencySteps : List StepId :=
  [.deriveStaticResult] ++ causalResponseDependencySteps ++
    [.supplyStaticCalculation]

def printedStaticFormulaDependencySteps : List StepId :=
  [.retainStaticFormula] ++ causalResponseDependencySteps ++
    [.supplyStaticCalculation]

def sharedTransportDependencySteps : List StepId :=
  [.realizeSharedTransport] ++ causalResponseDependencySteps ++
    [.deriveStaticResult, .supplyStaticCalculation]

def relaxationApproximationDependencySteps : List StepId :=
  [.deriveApproximationResult] ++ exactStaticConductivityDependencySteps ++
    [.stateApproximationSetup, .supplyApproximationCalculation]

def qualifiedConductivityConclusionDependencySteps : List StepId :=
  [.deriveScopedConclusion, .deriveStaticResult, .deriveResponseResult,
    .stateResponseSetup, .supplyResponseCalculation,
    .supplyStaticCalculation, .deriveApproximationResult,
    .stateApproximationSetup, .supplyApproximationCalculation,
    .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .responseSetup, expectedSteps := [.stateResponseSetup] },
   { claim := .responseCalculation,
     expectedSteps := [.supplyResponseCalculation] },
   { claim := .responseFormula,
     expectedSteps := printedResponseFormulaDependencySteps },
   { claim := .responseResult,
     expectedSteps := causalResponseDependencySteps },
   { claim := .staticCalculation,
     expectedSteps := [.supplyStaticCalculation] },
   { claim := .staticFormula,
     expectedSteps := printedStaticFormulaDependencySteps },
   { claim := .staticResult,
     expectedSteps := exactStaticConductivityDependencySteps },
   { claim := .sharedTransport,
     expectedSteps := sharedTransportDependencySteps },
   { claim := .approximationSetup,
     expectedSteps := [.stateApproximationSetup] },
   { claim := .approximationCalculation,
     expectedSteps := [.supplyApproximationCalculation] },
   { claim := .approximationResult,
     expectedSteps := relaxationApproximationDependencySteps },
   { claim := .scopeAssessment,
     expectedSteps := [.stateScopeAssessment] },
   { claim := .scopedConclusion,
     expectedSteps := qualifiedConductivityConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .responseSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .responseCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .responseFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .responseResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .staticCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .staticFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .staticResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .sharedTransport,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .approximationSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .approximationCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .approximationResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple] },
   { claim := .scopeAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .scopedConclusion,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .controlledApproximation,
       .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .arbitraryTimeResponse, expectedRoutes := [] },
   { route := .staticConductivity,
     expectedRoutes := [.arbitraryTimeResponse] },
   { route := .relaxationApproximation,
     expectedRoutes := [.staticConductivity] },
   { route := .scope,
     expectedRoutes := [.staticConductivity, .relaxationApproximation] }]

inductive BoundaryId where
  | namedOutputsNotPrintedResponseEquations
  | namedOutputsNotPrintedStaticConductivity
  | causalPulseResponseNotThermalKernel
  | exactStaticFormulaNotRelaxationAnsatz
  | decomposedHamiltonianNotPerturbativeControl
  | resonantInteractionNotOffResonantSelection
  | nonzeroMatrixElementNotResonantEnergyGap
  | finiteFrequencyNotZeroFrequencyCollision
  | initialMemoryValueNotFrequencyResolvedKernel
  | resonantGapNotInteractionPictureEvolution
  | secondOrderMemoryNotExponentialRelaxation
  | exponentialRelaxationNotSecondOrderMemory
  | positiveNamedRateNotExponentialDecay
  | positiveAmplitudeNotPositiveDecayRate
  | positiveConductivityNotPrintedEquationNine
  | exponentialTailNotZeroFrequencyChannel
  | equalCurrentVarianceNotEqualConductivity
  | fixedCollisionWeightNotTemperatureIndependentAmplitude
  | fixedCollisionWeightNotTemperatureIndependentConductivity
  | exactSpectralConductivityNotRelaxationEstimate
  | pointFieldValueNotPulseArea
  | canonicalCurrentNotOrdinaryDcIntegral
  | canonicalCurrentNotLateTimeSettling
  | hermitianGibbsObservableNotPolarizationCurrent
  | zeroGapDivisionNotCanonicalCorrelation
  | fullCorrelationNotInvariantSubtraction
deriving DecidableEq, Repr

open ConductivityFramework.Countermodels
open CanonicalCurrentControls
open PhysicsLogic.Framework.ThermalTransitionSpectrum
open CanonicalOperatorCorrelation CanonicalOperatorCorrelation.Operators
open MeasureTheory Filter Set
open scoped Topology

set_option backward.isDefEq.respectTransparency false in
def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .canonicalCurrentNotOrdinaryDcIntegral =>
      PaperFidelity.Separates
        (NonvacuousCanonicalCorrelationAt currentFamily operators current current 0 ∧
          ∀ time initial final, HasDerivAt
            (fun elapsed => operators.heisenberg elapsed position initial final)
            (operators.heisenberg time current initial final) time)
        (IntegrableOn currentKernel (Ioi (0 : Real)))
  | .canonicalCurrentNotLateTimeSettling =>
      PaperFidelity.Separates
        (NonvacuousCanonicalCorrelationAt currentFamily operators current current 0 ∧
          ∀ time, currentKernel time = ((2 / (3 * Real.log 2) * Real.cos time : Real) : Complex))
        (Tendsto currentKernel atTop (𝓝 0))
  | .hermitianGibbsObservableNotPolarizationCurrent =>
      PaperFidelity.Separates
        (degenerateOperators.RepresentationAt ∧ star position = position ∧
          degenerateOperators.thermalIntegral position position 0 = 1)
        (∃ polarization : Op, position = polarizationCurrent (fun _ : Fin 2 => 0) 1 polarization)
  | .zeroGapDivisionNotCanonicalCorrelation =>
      PaperFidelity.Separates
        (degenerateOperators.RepresentationAt ∧
          degenerateOperators.thermalIntegral position position 0 = 1 ∧ naiveDegenerateQuotientKernel = 0)
        (degenerateOperators.thermalIntegral position position 0 = naiveDegenerateQuotientKernel)
  | .fullCorrelationNotInvariantSubtraction =>
      PaperFidelity.Separates
        (degenerateOperators.RepresentationAt ∧ degenerateOperators.normalizedMean position = 0 ∧
          degenerateOperators.thermalIntegral position position 0 = 1 ∧
          timeCorrelation (Finite.family (fun _ : Fin 2 => 0) 1
            (TransitionSlice.dynamicPart degenerateFamily.ensemble position)
            (TransitionSlice.dynamicPart degenerateFamily.ensemble position)) 1 0 = 0)
        (degenerateOperators.thermalIntegral position position 0 =
          timeCorrelation (Finite.family (fun _ : Fin 2 => 0) 1
            (TransitionSlice.dynamicPart degenerateFamily.ensemble position)
            (TransitionSlice.dynamicPart degenerateFamily.ensemble position)) 1 0)
  | .namedOutputsNotPrintedResponseEquations =>
      PaperFidelity.Separates
        (NakanoFormulaReadout.Countermodels.PositiveThermalInputsAndNamedOutputsAt
          NakanoFormulaReadout.Countermodels.wrongNamedOutputs)
        NakanoFormulaReadout.Countermodels.wrongNamedOutputs.EquationsOneThroughFourAt
  | .namedOutputsNotPrintedStaticConductivity =>
      PaperFidelity.Separates
        (NakanoFormulaReadout.Countermodels.PositiveThermalInputsAndNamedOutputsAt
          NakanoFormulaReadout.Countermodels.wrongNamedOutputs)
        NakanoFormulaReadout.Countermodels.wrongNamedOutputs.EquationFiveStaticConductivityAt
  | .causalPulseResponseNotThermalKernel =>
      PaperFidelity.Separates
        (causalPulseResponseAvailable causalWithoutThermalKernel)
        (thermalKernelFromCurrentCorrelation causalWithoutThermalKernel)
  | .exactStaticFormulaNotRelaxationAnsatz =>
      PaperFidelity.Separates
        (exactStaticConductivityFormula exactStaticWithoutRelaxation)
        (oneRelaxationTimeAndDecayingTail exactStaticWithoutRelaxation)
  | .decomposedHamiltonianNotPerturbativeControl =>
      PaperFidelity.Separates
        (independentSubsystemHamiltonianDecomposition
          decomposedWithLargePairInteraction)
        (pairInteractionPerturbativelyControlled
          decomposedWithLargePairInteraction)
  | .resonantInteractionNotOffResonantSelection =>
      PaperFidelity.Separates
        (HasResonantInteractionMatrixElement
          offResonantInteractionIncorrectlySurvives)
        (HasCorrectOffResonantFrequencySelection
          offResonantInteractionIncorrectlySurvives)
  | .nonzeroMatrixElementNotResonantEnergyGap =>
      PaperFidelity.Separates
        (wrongResonantEnergyGap.resonantInteractionMatrixElementValue ≠ 0)
        (HasResonantInteractionMatrixElement wrongResonantEnergyGap)
  | .finiteFrequencyNotZeroFrequencyCollision =>
      PaperFidelity.Separates
        (HasResonantInteractionMatrixElement
          finiteFrequencyInteractionWithoutStaticChannel)
        (HasZeroFrequencyCollisionChannel
          finiteFrequencyInteractionWithoutStaticChannel)
  | .initialMemoryValueNotFrequencyResolvedKernel =>
      PaperFidelity.Separates
        (HasPrintedInitialMemoryValue constantMemoryWithCorrectInitialValue)
        (constantMemoryWithCorrectInitialValue
          |>.RetainsPrintedFrequencySectorsAndMemoryKernel)
  | .resonantGapNotInteractionPictureEvolution =>
      PaperFidelity.Separates
        (HasResonantInteractionMatrixElement
          interactionWithoutFrequencyEvolution)
        (interactionWithoutFrequencyEvolution
          |>.RetainsPrintedFrequencySectorsAndMemoryKernel)
  | .secondOrderMemoryNotExponentialRelaxation =>
      PaperFidelity.Separates
        (perturbativeMemoryWithoutExponentialTail
          |>.RetainsPrintedSecondOrderMemoryExpansion)
        (perturbativeMemoryWithoutExponentialTail
          |>.RetainsPrintedSingleRelaxationTimeTail)
  | .exponentialRelaxationNotSecondOrderMemory =>
      PaperFidelity.Separates
        (exponentialTailWithoutPerturbativeKernel
          |>.RetainsPrintedSingleRelaxationTimeTail)
        (exponentialTailWithoutPerturbativeKernel
          |>.RetainsPrintedSecondOrderMemoryExpansion)
  | .positiveNamedRateNotExponentialDecay =>
      PaperFidelity.Separates
        (HasPositiveNamedRelaxationRate
          perturbativeMemoryWithoutExponentialTail)
        (perturbativeMemoryWithoutExponentialTail
          |>.RetainsPrintedSingleRelaxationTimeTail)
  | .positiveAmplitudeNotPositiveDecayRate =>
      PaperFidelity.Separates
        (0 < vanishingRelaxationRate.relaxationAmplitudeValue)
        (HasPositiveNamedRelaxationRate vanishingRelaxationRate)
  | .positiveConductivityNotPrintedEquationNine =>
      PaperFidelity.Separates
        (0 < positiveConductivityWithoutPrintedFormula.approximateConductivityValue)
        (positiveConductivityWithoutPrintedFormula
          |>.RetainsPrintedZeroFrequencyConductivity)
  | .exponentialTailNotZeroFrequencyChannel =>
      PaperFidelity.Separates
        missingStaticCollisionChannel.RetainsPrintedSingleRelaxationTimeTail
        missingStaticCollisionChannel.RetainsPrintedZeroFrequencyConductivity
  | .equalCurrentVarianceNotEqualConductivity =>
      PaperFidelity.Separates
        (HasEqualEquilibriumCurrentVariance
          RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity
          strongerZeroFrequencyScattering)
        (HasEqualApproximateConductivity
          RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity
          strongerZeroFrequencyScattering)
  | .fixedCollisionWeightNotTemperatureIndependentAmplitude =>
      PaperFidelity.Separates
        (HasSameZeroFrequencyCollisionWeight
          RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity
          heatedRelaxationConductor)
        (HasSameRelaxationAmplitude
          RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity
          heatedRelaxationConductor)
  | .fixedCollisionWeightNotTemperatureIndependentConductivity =>
      PaperFidelity.Separates
        (HasSameZeroFrequencyCollisionWeight
          RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity
          heatedRelaxationConductor)
        (HasEqualApproximateConductivity
          RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity
          heatedRelaxationConductor)
  | .exactSpectralConductivityNotRelaxationEstimate =>
      PaperFidelity.Separates
        (exactStaticConductivityFormula exactStaticWithoutRelaxation)
        (exactStaticWithoutRelaxation.staticConductivity =
          RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity.approximateConductivityValue)
  | .pointFieldValueNotPulseArea =>
      PaperFidelity.Separates
        (NakanoFormulaReadout.Countermodels.singlePointElectricField 0 = 1 ∧
          PhysicsLogic.Framework.RetardedLinearResponse.NonvacuousImpulseResponseAt
            NakanoFormulaReadout.Countermodels.decayingPulseKernel 1 0 1 ∧
          PhysicsLogic.Framework.RetardedLinearResponse.impulseResponse
            NakanoFormulaReadout.Countermodels.decayingPulseKernel 1 0 1 = (Real.exp (-1) : Real))
        (PhysicsLogic.Framework.RetardedLinearResponse.NonvacuousConvolutionAt
          NakanoFormulaReadout.Countermodels.decayingPulseKernel
          NakanoFormulaReadout.Countermodels.singlePointElectricField 1)

set_option maxRecDepth 140000 in
set_option maxHeartbeats 16000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

set_option backward.isDefEq.respectTransparency false in
theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | canonicalCurrentNotOrdinaryDcIntegral =>
      exact ⟨⟨actual_heisenberg_currents_realize_nonvacuous_canonical_correlation,
        fun time initial final => the_current_is_the_actual_heisenberg_time_derivative
          energy 1 (Real.log 2) time position initial final⟩,
        the_actual_canonical_current_kernel_is_not_absolutely_dc_integrable⟩
  | canonicalCurrentNotLateTimeSettling =>
      exact ⟨⟨actual_heisenberg_currents_realize_nonvacuous_canonical_correlation,
        the_same_current_has_a_computed_full_canonical_kernel⟩,
        the_finite_current_correlation_has_no_ordinary_late_time_limit 0⟩
  | hermitianGibbsObservableNotPolarizationCurrent =>
      have boundary := a_hermitian_conserved_observable_need_not_be_a_finite_polarization_current
      exact ⟨⟨the_degenerate_model_is_a_positive_normalized_gibbs_system.1, boundary.1, boundary.2.1⟩,
        boundary.2.2⟩
  | zeroGapDivisionNotCanonicalCorrelation =>
      have boundary := totalized_zero_gap_division_loses_the_actual_canonical_correlation
      exact ⟨⟨the_degenerate_model_is_a_positive_normalized_gibbs_system.1, boundary.1, boundary.2.1⟩,
        boundary.2.2⟩
  | fullCorrelationNotInvariantSubtraction =>
      have boundary := the_degenerate_correlation_is_not_its_invariant_subtracted_part
      refine ⟨⟨the_degenerate_model_is_a_positive_normalized_gibbs_system.1, boundary⟩, ?_⟩
      rw [boundary.2.1, boundary.2.2]
      exact one_ne_zero
  | namedOutputsNotPrintedResponseEquations =>
      obtain ⟨named, noResponseFormula, _noStaticFormula⟩ :=
        NakanoFormulaReadout.Countermodels.named_outputs_do_not_supply_equations_one_through_five
      exact ⟨named, noResponseFormula⟩
  | namedOutputsNotPrintedStaticConductivity =>
      obtain ⟨named, _noResponseFormula, noStaticFormula⟩ :=
        NakanoFormulaReadout.Countermodels.named_outputs_do_not_supply_equations_one_through_five
      exact ⟨named, noStaticFormula⟩
  | causalPulseResponseNotThermalKernel =>
      exact causal_response_does_not_supply_thermal_kernel
  | exactStaticFormulaNotRelaxationAnsatz =>
      exact exact_static_formula_does_not_supply_relaxation_ansatz
  | decomposedHamiltonianNotPerturbativeControl =>
      exact Hamiltonian_decomposition_does_not_supply_perturbative_control
  | resonantInteractionNotOffResonantSelection =>
      exact a_resonant_interaction_does_not_remove_off_resonant_matrix_elements
  | nonzeroMatrixElementNotResonantEnergyGap =>
      exact a_nonzero_interaction_matrix_element_does_not_fix_its_frequency_sector
  | finiteFrequencyNotZeroFrequencyCollision =>
      exact a_finite_frequency_interaction_does_not_supply_zero_frequency_conductivity
  | initialMemoryValueNotFrequencyResolvedKernel =>
      exact one_correct_memory_value_does_not_supply_the_frequency_resolved_kernel
  | resonantGapNotInteractionPictureEvolution =>
      exact a_resonant_energy_gap_does_not_supply_the_interaction_picture_evolution
  | secondOrderMemoryNotExponentialRelaxation =>
      exact second_order_memory_does_not_imply_a_single_relaxation_time_tail
  | exponentialRelaxationNotSecondOrderMemory =>
      exact an_exponential_relaxation_tail_does_not_supply_the_memory_expansion
  | positiveNamedRateNotExponentialDecay =>
      exact a_positive_named_relaxation_rate_does_not_establish_exponential_decay
  | positiveAmplitudeNotPositiveDecayRate =>
      exact a_positive_relaxation_amplitude_does_not_supply_a_positive_decay_rate
  | positiveConductivityNotPrintedEquationNine =>
      exact a_positive_named_conductivity_does_not_supply_equation_nine
  | exponentialTailNotZeroFrequencyChannel =>
      exact exponential_relaxation_does_not_supply_the_zero_frequency_collision_channel
  | equalCurrentVarianceNotEqualConductivity =>
      exact equal_current_variance_does_not_fix_zero_frequency_conductivity
  | fixedCollisionWeightNotTemperatureIndependentAmplitude =>
      exact fixed_collision_weight_does_not_make_relaxation_amplitude_temperature_independent
  | fixedCollisionWeightNotTemperatureIndependentConductivity =>
      exact fixed_collision_weight_does_not_make_conductivity_temperature_independent
  | exactSpectralConductivityNotRelaxationEstimate =>
      exact
        ⟨exact_static_formula_does_not_supply_relaxation_ansatz.1,
          the_exact_spectral_conductivity_need_not_equal_the_relaxation_estimate⟩
  | pointFieldValueNotPulseArea =>
      obtain ⟨height, activePulse, value, rejected⟩ :=
        NakanoFormulaReadout.Countermodels.a_field_value_at_one_time_is_not_a_nonzero_pulse_area
      exact ⟨⟨height, activePulse, value⟩, rejected⟩

theorem fidelity_certificate
    {T : NakanoTypes.{uRegime, uSystem, uTemperature, uTime, uProtocol,
      uForce, uFlux, uHamiltonian, uKernel, uTransport, uSubsystem,
      uInteraction, uObservable}}
    (context : SemanticContext T)
    (response : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .arbitraryTimeResponse)
    (staticConductivity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .staticConductivity)
    (approximation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relaxationApproximation)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | arbitraryTimeResponse => exact response
  | staticConductivity => exact staticConductivity
  | relaxationApproximation => exact approximation
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.Nakano1956
