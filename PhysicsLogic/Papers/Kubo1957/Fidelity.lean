import PhysicsLogic.Papers.Kubo1957.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Kubo's 1957 Response Theory

The reviewed argument distinguishes the printed after-effect formulas,
ensemble versus operational response, canonical and static limits,
frequency-resolved current correlations, field-reversed reciprocity, the
full quantum fluctuation-dissipation formula, sum rules, and separate simple
and interacting Einstein relations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kubo1957

open PhysicsLogic.Logic

namespace Fidelity

def firstOrderEnsembleResponseDependencySteps : List StepId :=
  [.deriveFirstOrderResponse, .stateResponseSetup, .supplyDensityResponseCalculation]

def printedAfterEffectFormulaDependencySteps : List StepId :=
  [.retainAfterEffectFormula, .deriveFirstOrderResponse, .stateResponseSetup,
    .supplyDensityResponseCalculation]

def establishedLinearResponseDependencySteps : List StepId :=
  [.deriveResponseResult, .deriveFirstOrderResponse, .supplyDensityResponseCalculation,
    .stateResponseSetup, .supplyResponseCalculation]

def qualifiedOperationalResponseDependencySteps : List StepId :=
  [.deriveOperationalResult, .deriveFirstOrderResponse, .supplyDensityResponseCalculation,
    .deriveResponseResult, .stateResponseSetup,
    .supplyResponseCalculation, .stateOperationalAssessment]

def canonicalRelaxationDependencySteps : List StepId :=
  [.deriveRelaxationResult, .deriveFirstOrderResponse, .supplyDensityResponseCalculation,
    .deriveResponseResult, .stateResponseSetup,
    .supplyResponseCalculation, .stateRelaxationSetup,
    .supplyRelaxationCalculation]

def qualifiedStaticEqualityDependencySteps : List StepId :=
  [.deriveStaticResult, .deriveFirstOrderResponse, .supplyDensityResponseCalculation,
    .deriveRelaxationResult, .deriveResponseResult,
    .stateResponseSetup, .supplyResponseCalculation,
    .stateRelaxationSetup, .supplyRelaxationCalculation,
    .supplyStaticCalculation, .supplyStaticEqualityBridge]

def equilibriumCorrelationResponseDependencySteps : List StepId :=
  [.deriveCorrelationResult, .deriveFirstOrderResponse, .supplyDensityResponseCalculation,
    .deriveRelaxationResult,
    .deriveResponseResult, .stateResponseSetup,
    .supplyResponseCalculation, .stateRelaxationSetup,
    .supplyRelaxationCalculation, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .supplyClassicalLimitBridge]

def exactMagneticAndConductionApplicationDependencySteps : List StepId :=
  [.deriveApplicationResult, .deriveFirstOrderResponse, .supplyDensityResponseCalculation,
    .deriveCorrelationResult,
    .deriveRelaxationResult, .deriveResponseResult, .stateResponseSetup,
    .supplyResponseCalculation, .stateRelaxationSetup,
    .supplyRelaxationCalculation, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .supplyClassicalLimitBridge,
    .stateApplicationSetup, .supplyApplicationCalculation]

def fieldReversedReciprocityDependencySteps : List StepId :=
  [.deriveReciprocityResult, .deriveFirstOrderResponse, .supplyDensityResponseCalculation,
    .deriveApplicationResult,
    .deriveCorrelationResult, .deriveRelaxationResult,
    .deriveResponseResult, .stateResponseSetup,
    .supplyResponseCalculation, .stateRelaxationSetup,
    .supplyRelaxationCalculation, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .supplyClassicalLimitBridge,
    .stateApplicationSetup, .supplyApplicationCalculation,
    .stateReciprocitySetup, .supplyReciprocityCalculation]

def quantumCurrentFluctuationDissipationDependencySteps : List StepId :=
  [.deriveFDTResult, .deriveFirstOrderResponse, .supplyDensityResponseCalculation,
    .deriveApplicationResult, .deriveCorrelationResult,
    .deriveRelaxationResult, .deriveResponseResult, .stateResponseSetup,
    .supplyResponseCalculation, .stateRelaxationSetup,
    .supplyRelaxationCalculation, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .supplyClassicalLimitBridge,
    .stateApplicationSetup, .supplyApplicationCalculation, .stateFDTSetup,
    .supplyFDTCalculation]

def sharedNoiseDissipationRealizationDependencySteps : List StepId :=
  [.realizeSharedFDT, .deriveFirstOrderResponse, .supplyDensityResponseCalculation,
    .deriveFDTResult, .deriveApplicationResult,
    .deriveCorrelationResult, .deriveRelaxationResult,
    .deriveResponseResult, .stateResponseSetup,
    .supplyResponseCalculation, .stateRelaxationSetup,
    .supplyRelaxationCalculation, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .supplyClassicalLimitBridge,
    .stateApplicationSetup, .supplyApplicationCalculation, .stateFDTSetup,
    .supplyFDTCalculation]

def fullFrequencySumRuleDependencySteps : List StepId :=
  [.deriveSumRuleResult, .deriveFirstOrderResponse, .supplyDensityResponseCalculation,
    .deriveApplicationResult,
    .deriveCorrelationResult, .deriveRelaxationResult,
    .deriveResponseResult, .stateResponseSetup,
    .supplyResponseCalculation, .stateRelaxationSetup,
    .supplyRelaxationCalculation, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .supplyClassicalLimitBridge,
    .stateApplicationSetup, .supplyApplicationCalculation,
    .deriveFDTResult, .stateFDTSetup, .supplyFDTCalculation,
    .supplySumRuleCalculation]

def diffusionConductivityEinsteinDependencySteps : List StepId :=
  [.deriveEinsteinResult, .deriveFirstOrderResponse, .supplyDensityResponseCalculation,
    .deriveFDTResult, .deriveApplicationResult,
    .deriveCorrelationResult, .deriveRelaxationResult,
    .deriveResponseResult, .stateResponseSetup,
    .supplyResponseCalculation, .stateRelaxationSetup,
    .supplyRelaxationCalculation, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .supplyClassicalLimitBridge,
    .stateApplicationSetup, .supplyApplicationCalculation, .stateFDTSetup,
    .supplyFDTCalculation, .stateEinsteinSetup,
    .supplyEinsteinCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .firstOrderResponseResult,
     expectedSteps := firstOrderEnsembleResponseDependencySteps },
   { claim := .afterEffectFormula,
     expectedSteps := printedAfterEffectFormulaDependencySteps },
   { claim := .responseResult,
     expectedSteps := establishedLinearResponseDependencySteps },
   { claim := .operationalResult,
     expectedSteps := qualifiedOperationalResponseDependencySteps },
   { claim := .relaxationResult,
     expectedSteps := canonicalRelaxationDependencySteps },
   { claim := .staticResult,
     expectedSteps := qualifiedStaticEqualityDependencySteps },
   { claim := .correlationResult,
     expectedSteps := equilibriumCorrelationResponseDependencySteps },
   { claim := .applicationResult,
     expectedSteps := exactMagneticAndConductionApplicationDependencySteps },
   { claim := .reciprocityResult,
     expectedSteps := fieldReversedReciprocityDependencySteps },
   { claim := .fdtResult,
     expectedSteps := quantumCurrentFluctuationDissipationDependencySteps },
   { claim := .sharedFDTResult,
     expectedSteps := sharedNoiseDissipationRealizationDependencySteps },
   { claim := .sumRuleResult,
     expectedSteps := fullFrequencySumRuleDependencySteps },
   { claim := .einsteinResult,
     expectedSteps := diffusionConductivityEinsteinDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .firstOrderResponseResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .afterEffectFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .responseResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .operationalResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .openObligation] },
   { claim := .relaxationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .staticResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple] },
   { claim := .correlationResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple] },
   { claim := .applicationResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple] },
   { claim := .reciprocityResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple] },
   { claim := .fdtResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple] },
   { claim := .sharedFDTResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple] },
   { claim := .sumRuleResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple] },
   { claim := .einsteinResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .firstOrderTimeDomain, expectedRoutes := [] },
   { route := .linearResponse, expectedRoutes := [.firstOrderTimeDomain] },
   { route := .operationalScope, expectedRoutes := [.linearResponse] },
   { route := .canonicalRelaxation, expectedRoutes := [.linearResponse] },
   { route := .relaxationAndStaticLimits,
     expectedRoutes := [.canonicalRelaxation] },
   { route := .correlationResponse,
     expectedRoutes := [.canonicalRelaxation] },
   { route := .magneticAndConduction,
     expectedRoutes := [.correlationResponse] },
   { route := .fieldReversedReciprocity,
     expectedRoutes := [.magneticAndConduction] },
   { route := .fluctuationDissipation,
     expectedRoutes := [.magneticAndConduction] },
   { route := .sumRules,
     expectedRoutes := [.magneticAndConduction,
       .fluctuationDissipation] },
   { route := .einsteinRelations,
     expectedRoutes := [.fluctuationDissipation] }]

inductive BoundaryId where
  | nonzeroFrequencyGainNotAbelRelaxationTail
  | abelRelaxationNotOrdinaryLateTimeLimit
  | canonicalDerivativeNotInvariantNormalization
  | isolatedRemovalNotPerturbedGibbsSusceptibility
  | zeroRemovalProbeNotRelaxationIdentification
  | normalizedDensityNotTraceClassPropagator
  | weakIdentityProbeNotSeparatingGenerator
  | sameKernelNotSameHamiltonianRepresentation
  | injectiveCoefficientsNotOrthonormalBasis
  | linearizedEquationNotRetardedInitialCondition
  | normalizedPhaseDensityNotBoundaryFreeBracket
  | firstOrderDensityResponseNotFiniteResonantAdmittance
  | finiteAbelGainNotOrdinaryFourierIntegrability
  | zeroProbeNotAdmittanceIdentification
  | firstOrderPredictionNotExactAtFiniteAmplitude
  | traceNormalizedTruncationNotPositiveState
  | ensembleMeanNotUndisturbedRepeatedReadout
  | pointSupportedForceNotUnitImpulse
  | staticSpectralAtomNotOrdinaryDensity
  | zeroGapAtomNotExternalStaticAdmittance
  | fixedSystemLocalFDTNotCanonicalSpectralMultiplicity
  | pointwiseThermalFDTNotFixedObservableReversal
  | discreteThermalLineNotIntegrableTimeCorrelation
  | timeInvariantNotDiagonalInDegenerateBasis
  | orderedSpectrumNotSymmetrizedSpectrum
  | hermitianCrossCorrelationNotRealSpectrum
  | scalarStaticContinuationNotInvariantSectorFDT
  | meanCenteringNotInvariantSubtraction
  | diagonalRemovalNotDegenerateBlockRemoval
  | consistentCanonicalSpectrumNotLiteralMixedFourierSign
  | namedAfterEffectNotPrintedEquationsTwoEightThroughTen
  | weakResponseSetupNotResponseCalculation
  | ensembleResponseNotOperationalObservation
  | calibratedMacroscopicResponseNotContinuousObservation
  | canonicalEquilibriumNotStaticIsothermalEquality
  | calculatedKernelLimitNotClassicalCorrelationRecovery
  | exactEnsembleFormulaNotTransportApproximation
  | oneFrequencyRelationNotFullFrequencySector
  | namedCurrentSpectrumNotOrderedTraceFormula
  | orderedCurrentTraceNotSpectrumTransformFormula
  | typedCorrelationPredictionNotTheoremFiveFormula
  | fullFrequencySumRuleNotUnchangedProjectedBand
  | simpleEinsteinRelationNotInteractingRelation
  | fieldReversedReciprocityNotFrequencyParity
deriving DecidableEq, Repr

open AfterEffectFormulaReadout.Countermodels
open ResponseFramework.Countermodels
open PhysicsLogic.Framework.ThermalTransitionSpectrum
open PhysicsLogic.Framework.ThermalTransitionSpectrum.Countermodels
open PhysicsLogic.Framework.ThermalTransitionSpectrum.TransitionSlice (invariantPart dynamicPart)
open MeasureTheory Set Filter
open FirstOrderResponse
open FirstOrderResponse.TwoLevelControls
open scoped Topology

set_option backward.isDefEq.respectTransparency false in
def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .nonzeroFrequencyGainNotAbelRelaxationTail =>
      PaperFidelity.Separates
        ((experiment xSpin).PhysicalAt ∧ Periodic.AbelLimitAt (experiment xSpin).kernel 1 (2 * Complex.I))
        (∃ relaxation, Relaxation.AbelTailAt (experiment xSpin).kernel relaxation)
  | .abelRelaxationNotOrdinaryLateTimeLimit =>
      PaperFidelity.Separates
        (CanonicalOperatorControls.model.PhysicalAt ∧ CanonicalOperatorControls.model.NaturalMotionAt ∧
          (∀ decay, 0 < decay -> CanonicalOperatorControls.model.RetardedBoundaryAt (Relaxation.removedForce decay 1) ∧
            ∀ time, 0 < time -> CanonicalOperatorControls.model.LinearizedEquationAt (Relaxation.removedForce decay 1) time) ∧
          Relaxation.AbelTailAt CanonicalOperatorControls.model.kernel RelaxationControls.oscillatoryRelaxation ∧
          ∀ time, 0 ≤ time -> Tendsto
            (fun decay => CanonicalOperatorControls.model.meanVariation (Relaxation.removedForce decay 1) time)
              (𝓝[>] 0) (𝓝 (RelaxationControls.oscillatoryRelaxation time)))
        (∃ limit, Tendsto RelaxationControls.oscillatoryRelaxation atTop (𝓝 limit))
  | .canonicalDerivativeNotInvariantNormalization =>
      PaperFidelity.Separates
        (RelaxationControls.degenerateModel.PhysicalAt ∧
          QuantumDensity.EnergyBasis.canonicalTimeCorrelation RelaxationControls.degenerateFamily 1 0 = 1 ∧
          Relaxation.canonicalRelaxation RelaxationControls.degenerateFamily 1 0 = 0 ∧
          ∀ time, HasDerivAt (QuantumDensity.EnergyBasis.canonicalTimeCorrelation RelaxationControls.degenerateFamily 1)
            (-RelaxationControls.degenerateModel.kernel time) time)
        (Relaxation.AbelTailAt RelaxationControls.degenerateModel.kernel
          (QuantumDensity.EnergyBasis.canonicalTimeCorrelation RelaxationControls.degenerateFamily 1))
  | .isolatedRemovalNotPerturbedGibbsSusceptibility =>
      PaperFidelity.Separates
        (RelaxationControls.degenerateModel.PhysicalAt ∧
          RelaxationControls.degenerateModel.RetardedBoundaryAt (Relaxation.removedForce 1 1) ∧
          (∀ field, Matrix.diagonal (fun state => (RelaxationControls.perturbedEnergy field state : Complex)) =
            RelaxationControls.degenerateModel.perturbedHamiltonian (fun _ => 1) field 0) ∧
          (∀ field, Matrix.trace (RelaxationControls.perturbedGibbs field) = 1 ∧
            ∀ test : Op, 0 ≤ (Matrix.trace (RelaxationControls.perturbedGibbs field * star test * test)).re ∧
              (Matrix.trace (RelaxationControls.perturbedGibbs field * star test * test)).im = 0) ∧
          HasDerivAt RelaxationControls.perturbedGibbsMean 1 0 ∧
          RelaxationControls.degenerateModel.meanVariation (Relaxation.removedForce 1 1) 0 = 0)
        (deriv RelaxationControls.perturbedGibbsMean 0 =
          RelaxationControls.degenerateModel.meanVariation (Relaxation.removedForce 1 1) 0)
  | .zeroRemovalProbeNotRelaxationIdentification =>
      PaperFidelity.Separates
        (RelaxationControls.degenerateModel.PhysicalAt ∧
          Relaxation.canonicalRelaxation RelaxationControls.degenerateFamily 1 0 = 0 ∧
          ∀ reported : Real → Complex, ∀ time, Tendsto
            (fun decay => RelaxationControls.degenerateModel.meanVariation (Relaxation.removedForce decay 0) time)
              (𝓝[>] 0) (𝓝 ((0 : Complex) * reported time)))
        (∀ time, 0 ≤ time -> (1 : Complex) = Relaxation.canonicalRelaxation RelaxationControls.degenerateFamily 1 time)
  | .normalizedDensityNotTraceClassPropagator =>
      PaperFidelity.Separates
        (HasSum InfiniteDiagonalDomains.canonicalPopulation (1 : Complex) ∧
          (∀ level, 0 < (InfiniteDiagonalDomains.canonicalPopulation level).re ∧
            (InfiniteDiagonalDomains.canonicalPopulation level).im = 0) ∧
          (∀ level, InfiniteDiagonalDomains.canonicalPopulation level =
            (Real.exp (-Real.log 2 * ((level : Real) + 1)) : Complex)) ∧
          (∀ time level, ‖InfiniteDiagonalDomains.evolution time level‖ = 1) ∧
          ∀ time selected, HasSum (fun level => InfiniteDiagonalDomains.evolution time level *
            InfiniteDiagonalDomains.probe selected level) (InfiniteDiagonalDomains.evolution time selected))
        (Summable (InfiniteDiagonalDomains.evolution 0))
  | .weakIdentityProbeNotSeparatingGenerator =>
      PaperFidelity.Separates
        (traceOnlyEvolution.PhysicalAt ∧ traceOnlyEvolution.EvolutionGeneratorAt ∧
          (∀ time, traceOnlyEvolution.evolution time = 1) ∧ traceOnlyEvolution.hamiltonian 0 0 = 1)
        traceOnlyEvolution.NaturalMotionAt
  | .sameKernelNotSameHamiltonianRepresentation =>
      PaperFidelity.Separates
        (CanonicalOperatorControls.model.PhysicalAt ∧ CanonicalOperatorControls.model.NaturalMotionAt ∧
          QuantumDensity.EnergyBasis.RepresentsOperatorsAt CanonicalOperatorControls.spectral
            CanonicalOperatorControls.basis CanonicalOperatorControls.model ∧
          CanonicalOperatorControls.model.kernel 0 = 1 / 3 ∧
          ∀ time, CanonicalOperatorControls.wrongHamiltonian.kernel time = CanonicalOperatorControls.model.kernel time)
        (CanonicalOperatorControls.basis.HamiltonianActionAt CanonicalOperatorControls.wrongHamiltonian)
  | .injectiveCoefficientsNotOrthonormalBasis =>
      PaperFidelity.Separates
        (CanonicalOperatorControls.model.PhysicalAt ∧
          QuantumDensity.EnergyBasis.RepresentsOperatorsAt CanonicalOperatorControls.spectral
            CanonicalOperatorControls.basis CanonicalOperatorControls.model ∧
          CanonicalOperatorControls.scaledBasis.FaithfulAt)
        CanonicalOperatorControls.scaledBasis.OrthonormalAt
  | .linearizedEquationNotRetardedInitialCondition =>
      PaperFidelity.Separates
        (unretardedProbabilityShift.PhysicalAt ∧ unretardedProbabilityShift.NaturalMotionAt ∧
          (∀ time, unretardedProbabilityShift.LinearizedEquationAt Real.exp time) ∧
          (∀ time, unretardedProbabilityShift.trace (unretardedProbabilityShift.firstOrderDensity Real.exp time) = 0) ∧
          (∀ amplitude time, 0 ≤ amplitude -> amplitude ≤ 1 ->
            Matrix.trace (unretardedProbabilityShift.truncatedDensity Real.exp amplitude time) = 1 ∧
              ∀ test : Op, 0 ≤ (Matrix.trace (unretardedProbabilityShift.truncatedDensity Real.exp amplitude time * star test * test)).re ∧
                (Matrix.trace (unretardedProbabilityShift.truncatedDensity Real.exp amplitude time * star test * test)).im = 0) ∧
          (∀ amplitude time test, HasDerivAt (fun elapsed => unretardedProbabilityShift.trace
            (unretardedProbabilityShift.truncatedDensity Real.exp amplitude elapsed * test))
            ((1 / (Complex.I * (unretardedProbabilityShift.hbar : Complex))) *
              unretardedProbabilityShift.trace (QuantumDensity.commutator
                (unretardedProbabilityShift.perturbedHamiltonian Real.exp amplitude time)
                (unretardedProbabilityShift.truncatedDensity Real.exp amplitude time) * test)) time) ∧
          Tendsto Real.exp atBot (𝓝 0))
        (unretardedProbabilityShift.RetardedBoundaryAt Real.exp)
  | .normalizedPhaseDensityNotBoundaryFreeBracket =>
      PaperFidelity.Separates
        ((∫ _point : CanonicalPhase 1, (1 : Real) ∂volume.restrict canonicalUnitBox) = 1 ∧
          (-∫ point : CanonicalPhase 1, CanonicalPhase.poisson qCoordinate (fun _ => 1) point * pCoordinate point
            ∂volume.restrict canonicalUnitBox) = 0)
        ((-∫ point : CanonicalPhase 1, CanonicalPhase.poisson qCoordinate (fun _ => 1) point * pCoordinate point
          ∂volume.restrict canonicalUnitBox) =
          ∫ point : CanonicalPhase 1, (1 : Real) * CanonicalPhase.poisson qCoordinate pCoordinate point
            ∂volume.restrict canonicalUnitBox)
  | .firstOrderDensityResponseNotFiniteResonantAdmittance =>
      PaperFidelity.Separates
        ((experiment xSpin).PhysicalAt ∧ (experiment xSpin).NaturalMotionAt ∧
          (experiment xSpin).RetardedBoundaryAt Real.exp ∧
          (∀ time, (experiment xSpin).LinearizedEquationAt Real.exp time ∧
            (experiment xSpin).DensityCalculationAt Real.exp time) ∧
          (experiment xSpin).meanVariation Real.exp 0 = -2)
        (∃ admittance, Periodic.AbelLimitAt (experiment xSpin).kernel 0 admittance)
  | .finiteAbelGainNotOrdinaryFourierIntegrability =>
      PaperFidelity.Separates
        ((experiment xSpin).PhysicalAt ∧ Periodic.AbelLimitAt (experiment xSpin).kernel 1 (2 * Complex.I))
        (Periodic.RegulatedFiniteAt (experiment xSpin).kernel 0 1)
  | .zeroProbeNotAdmittanceIdentification =>
      PaperFidelity.Separates
        ((experiment xSpin).PhysicalAt ∧ (experiment xSpin).kernel 0 = -2 ∧
          ∀ admittance : Complex, Tendsto (fun decay =>
            Retarded.convolution (experiment xSpin).kernel (Periodic.switchedHarmonicForce 0 decay 0) 0)
            (𝓝[>] 0) (𝓝 ((0 : Complex) * admittance)))
        (Periodic.AbelLimitAt (experiment xSpin).kernel 0 0)
  | .firstOrderPredictionNotExactAtFiniteAmplitude =>
      PaperFidelity.Separates
        ((experiment xSpin).PhysicalAt ∧
          (∀ amplitude, Matrix.trace (fullDensity amplitude) = 1) ∧
          (∀ amplitude time, HasDerivAt (fun elapsed => rotation (amplitude * Real.exp elapsed))
            ((-Complex.I) • ((experiment xSpin).perturbedHamiltonian Real.exp amplitude time *
              rotation (amplitude * Real.exp time))) time) ∧
          ∀ amplitude, Tendsto (fun time => rotation (amplitude * Real.exp time)) atBot (𝓝 1))
        (∃ epsilon : Real, 0 < epsilon ∧ ∀ amplitude : Real,
          0 < amplitude -> amplitude < epsilon ->
            fullMeanChange amplitude xSpin = (amplitude : Complex) * (experiment xSpin).meanVariation Real.exp 0)
  | .traceNormalizedTruncationNotPositiveState =>
      PaperFidelity.Separates
        ((experiment xSpin).PhysicalAt ∧ Matrix.trace ((experiment xSpin).truncatedDensity Real.exp 1 0) = 1)
        (∀ test : Op, 0 ≤ (Matrix.trace ((experiment xSpin).truncatedDensity Real.exp 1 0 * star test * test)).re)
  | .ensembleMeanNotUndisturbedRepeatedReadout =>
      PaperFidelity.Separates
        ((experiment xSpin).PhysicalAt ∧
          (star (rotation (Real.pi / 4)) * rotation (Real.pi / 4) = 1 ∧
            rotation (Real.pi / 4) * star (rotation (Real.pi / 4)) = 1) ∧
          Matrix.trace (unreadZMeasurement (fullDensity (Real.pi / 4))) = 1)
        (Matrix.trace (secondEvolution (Real.pi / 4) (fullDensity (Real.pi / 4)) * zSpin) =
          Matrix.trace (secondEvolution (Real.pi / 4) (unreadZMeasurement (fullDensity (Real.pi / 4))) * zSpin))
  | .pointSupportedForceNotUnitImpulse =>
      PaperFidelity.Separates
        ((experiment xSpin).PhysicalAt ∧ pointForce 0 = 1 ∧ (experiment xSpin).kernel 0 = -2)
        ((experiment xSpin).meanVariation pointForce 0 = (experiment xSpin).kernel 0)
  | .staticSpectralAtomNotOrdinaryDensity =>
      PaperFidelity.Separates
        (invariantSlice.NonvacuousCanonicalResponseAt 0 ∧
          staticInvariantFamily.canonicalForwardSpectralMeasure Set.univ {0} = 1)
        (staticInvariantFamily.HasOrdinaryEnergyGapDensityOn Set.univ)
  | .zeroGapAtomNotExternalStaticAdmittance =>
      PaperFidelity.Separates
        (twoLevelSelfSlice.NonvacuousSelfAt (Real.log 2) ∧
          twoFrequencyFamily.canonicalForwardBand {0} = 0)
        (StaticCanonicalResponse.isolatedStaticAdmittance twoFrequencyFamily = 0)
  | .fixedSystemLocalFDTNotCanonicalSpectralMultiplicity =>
      PaperFidelity.Separates
        (twoFrequencyFamily.canonicalPairResolution.NonvacuousBandAt Set.univ Set.univ ∧
          doubledPairResolution.forwardBand Set.univ = 2 ∧
          ∀ states : Fin 2 × Fin 2, twoFrequencyFamily.pairEnergyGap states ≠ 0 →
            (twoFrequencyFamily.canonicalPairFamily.sliceAt states).symmetrizedSpectrum =
              (oscillatorEnergy 1 (twoFrequencyFamily.pairEnergyGap states) : Complex) *
                (twoFrequencyFamily.canonicalPairFamily.sliceAt states).relaxationSpectrum
                  (twoFrequencyFamily.pairEnergyGap states))
        (doubledPairResolution.ReconstructsCanonicalOn Set.univ)
  | .pointwiseThermalFDTNotFixedObservableReversal =>
      PaperFidelity.Separates
        (changedObservableReverseSlice.NonvacuousAt (-Real.log 2) ∧
          changedObservableReverseSlice.symmetrizedSpectrum =
            (oscillatorEnergy 1 (-Real.log 2) : Complex) *
              changedObservableReverseSlice.relaxationSpectrum (-Real.log 2))
        (changedObservableReverseSlice.forwardSpectrum = twoLevelSelfSlice.backwardSpectrum)
  | .discreteThermalLineNotIntegrableTimeCorrelation =>
      PaperFidelity.Separates
        (twoLevelSelfSlice.NonvacuousSelfAt (Real.log 2))
        (MeasureTheory.Integrable
          (fun time : Real => twoLevelSelfSlice.orderedTwoTimeIntegrand 1 0 time 0)
          MeasureTheory.volume)
  | .timeInvariantNotDiagonalInDegenerateBasis =>
      PaperFidelity.Separates
        (∀ time : Real, degenerateEnsemble.heisenbergMatrix 1 time pauliX = pauliX)
        (∀ initial final : Fin 2, initial ≠ final → pauliX initial final = 0)
  | .orderedSpectrumNotSymmetrizedSpectrum =>
      PaperFidelity.Separates
        (twoLevelSelfSlice.NonvacuousSelfAt (Real.log 2))
        (twoLevelSelfSlice.forwardSpectrum = twoLevelSelfSlice.symmetrizedSpectrum)
  | .hermitianCrossCorrelationNotRealSpectrum =>
      PaperFidelity.Separates
        (twoLevelCrossSlice.ThermalAt (Real.log 2) ∧
          (∀ initial final : Fin 2, pauliX final initial = star (pauliX initial final)) ∧
          (∀ initial final : Fin 2, pauliY final initial = star (pauliY initial final)))
        (twoLevelCrossSlice.symmetrizedSpectrum.im = 0)
  | .scalarStaticContinuationNotInvariantSectorFDT =>
      PaperFidelity.Separates
        (invariantSlice.ThermalAt 0 ∧ degenerateEnsemble.operatorMean pauliZ = 0 ∧
          oscillatorEnergy 1 0 = 1)
        (invariantSlice.symmetrizedSpectrum =
          (oscillatorEnergy 1 0 : Complex) * invariantSlice.relaxationSpectrum 0)
  | .meanCenteringNotInvariantSubtraction =>
      PaperFidelity.Separates
        (degenerateEnsemble.operatorMean pauliZ = 0)
        (∀ initial final : Fin 2, invariantPart degenerateEnsemble pauliZ initial final = 0)
  | .diagonalRemovalNotDegenerateBlockRemoval =>
      PaperFidelity.Separates
        (degenerateEnsemble.energy 0 = degenerateEnsemble.energy 1 ∧
          dynamicPart degenerateEnsemble pauliX 0 1 = 0)
        ((if (0 : Fin 2) = 1 then (0 : Complex) else pauliX 0 1) =
          dynamicPart degenerateEnsemble pauliX 0 1)
  | .consistentCanonicalSpectrumNotLiteralMixedFourierSign =>
      PaperFidelity.Separates
        (twoLevelSelfSlice.NonvacuousSelfAt (Real.log 2))
        (SectionFourSpectralReading.LiteralMixedSignSelfReading twoLevelSelfSlice (Real.log 2))
  | .namedAfterEffectNotPrintedEquationsTwoEightThroughTen =>
      PaperFidelity.Separates
        (NamedAfterEffectOutputAt wrongNamedAfterEffectOutput)
        (wrongNamedAfterEffectOutput.EquationsTwoEightThroughTenAt
          fun sourceTime responseTime =>
            wrongNamedAfterEffectOutput.timeCoordinateValueAt sourceTime ≤
              wrongNamedAfterEffectOutput.timeCoordinateValueAt responseTime)
  | .weakResponseSetupNotResponseCalculation =>
      PaperFidelity.Separates
        (weakLinearResponseSetupAvailable weakSetupWithoutCalculation)
        (linearResponseCalculationCompleted weakSetupWithoutCalculation)
  | .ensembleResponseNotOperationalObservation =>
      PaperFidelity.Separates
        (exactEnsembleResponseAvailable ensembleWithoutOperationalObservation)
        (ensembleResponseIdentifiedWithObservation
          ensembleWithoutOperationalObservation)
  | .calibratedMacroscopicResponseNotContinuousObservation =>
      PaperFidelity.Separates
        (ensembleResponseIdentifiedWithObservation
          identifiedWithoutContinuousObservation)
        (continuousParticularObservationAvailable
          identifiedWithoutContinuousObservation)
  | .canonicalEquilibriumNotStaticIsothermalEquality =>
      PaperFidelity.Separates
        (canonicalEquilibriumAvailable canonicalWithDistinctStaticValues)
        (StaticCanonicalResponse.isolatedStaticAdmittance canonicalWithDistinctStaticValues =
          StaticCanonicalResponse.isothermalAdmittance canonicalWithDistinctStaticValues)
  | .calculatedKernelLimitNotClassicalCorrelationRecovery =>
      PaperFidelity.Separates
        (quantumKernelClassicalLimitCalculated
          kernelLimitWithoutClassicalRecovery)
        (classicalCorrelationRecovered kernelLimitWithoutClassicalRecovery)
  | .exactEnsembleFormulaNotTransportApproximation =>
      PaperFidelity.Separates
        (exactAbstractFormulaAvailable exactFormulaWithoutTransportJustification)
        (transportEquationJustified exactFormulaWithoutTransportJustification)
  | .oneFrequencyRelationNotFullFrequencySector =>
      PaperFidelity.Separates
        (correlationRelationAtSelectedFrequency relationWithoutFrequencyScope)
        (correlationRelationAcrossSelectedSector relationWithoutFrequencyScope)
  | .namedCurrentSpectrumNotOrderedTraceFormula =>
      PaperFidelity.Separates
        (namedSymmetrizedCurrentSpectrumAvailable
          spectrumWithoutCurrentTraceFormula)
        (orderedCurrentCorrelationTraceFormula
          spectrumWithoutCurrentTraceFormula)
  | .orderedCurrentTraceNotSpectrumTransformFormula =>
      PaperFidelity.Separates
        (orderedCurrentCorrelationTraceFormula
          traceWithoutSpectrumTransformFormula)
        (currentCorrelationSpectrumTransformFormula
          traceWithoutSpectrumTransformFormula)
  | .typedCorrelationPredictionNotTheoremFiveFormula =>
      PaperFidelity.Separates
        (typedCorrelationPredictionAcrossSelectedSector
          typedRelationWithoutTheoremFiveFormula)
        (theoremFiveTensorFormulaAcrossSelectedSector
          typedRelationWithoutTheoremFiveFormula)
  | .fullFrequencySumRuleNotUnchangedProjectedBand =>
      PaperFidelity.Separates
        (fullFrequencySumRuleAvailable fullRuleWithModifiedBand)
        (unchangedRuleHoldsInProjectedBand fullRuleWithModifiedBand)
  | .simpleEinsteinRelationNotInteractingRelation =>
      PaperFidelity.Separates
        (simpleEinsteinRelationAvailable simpleWithoutInteractingRelation)
        (interactingEinsteinRelationAvailable
          simpleWithoutInteractingRelation)
  | .fieldReversedReciprocityNotFrequencyParity =>
      PaperFidelity.Separates
        (fieldReciprocityWithoutFrequencyParity.HasFieldReversedReciprocityAt
          ())
        (fieldReciprocityWithoutFrequencyParity.HasFrequencyParityAt ())

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

set_option backward.isDefEq.respectTransparency false in
theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | nonzeroFrequencyGainNotAbelRelaxationTail =>
      refine ⟨⟨the_stationary_model_realizes_the_retarded_first_order_quantum_problem.1,
        the_nonresonant_abel_admittance_exists_with_the_negative_fourier_sign⟩, ?_⟩
      rintro ⟨relaxation, tail⟩
      exact RelaxationControls.a_finite_nonzero_frequency_gain_does_not_supply_an_abel_relaxation_tail relaxation tail
  | abelRelaxationNotOrdinaryLateTimeLimit =>
      have physical := CanonicalOperatorControls.the_nonzero_hamiltonian_model_is_physical_and_canonically_represented
      refine ⟨⟨physical.1, physical.2.1, ?_,
        RelaxationControls.the_oscillating_canonical_system_has_an_actual_abel_relaxation, ?_⟩, ?_⟩
      · intro decay positive
        exact ⟨Relaxation.FiniteCanonical.the_removed_density_has_the_actual_remote_past_preparation
          CanonicalOperatorControls.energy 1 2 decay 1 positive xSpin ySpin,
          fun time after => Relaxation.FiniteCanonical.the_removed_density_solves_the_actual_post_cutoff_weak_equation
            CanonicalOperatorControls.energy 1 2 decay 1 time positive xSpin ySpin after⟩
      · intro time after
        simpa only [Complex.ofReal_one, one_mul] using
          Relaxation.FiniteCanonical.the_finite_canonical_removed_density_converges_to_the_derived_relaxation
            CanonicalOperatorControls.energy 1 2 1 time (by norm_num) xSpin ySpin after
      · rintro ⟨limit, ordinary⟩
        exact RelaxationControls.the_abel_relaxation_has_no_ordinary_late_time_limit limit ordinary
  | canonicalDerivativeNotInvariantNormalization =>
      have values := RelaxationControls.the_full_degenerate_correlation_is_not_its_isolated_relaxation 0
      have boundary := RelaxationControls.the_full_correlation_derivative_does_not_fix_the_relaxation_normalization
      exact ⟨⟨RelaxationControls.the_degenerate_background_is_an_actual_normalized_canonical_system.1,
        values.1, values.2, boundary.1⟩, boundary.2⟩
  | isolatedRemovalNotPerturbedGibbsSusceptibility =>
      have values := RelaxationControls.the_isolated_preparation_does_not_equal_the_isothermal_susceptibility
      exact ⟨⟨RelaxationControls.the_degenerate_background_is_an_actual_normalized_canonical_system.1,
        Relaxation.FiniteCanonical.the_removed_density_has_the_actual_remote_past_preparation
          (fun _ : Fin 2 => 0) 1 1 1 1 (by norm_num) zSpin zSpin,
        RelaxationControls.the_perturbed_gibbs_state_uses_the_same_hamiltonian_force_term,
        RelaxationControls.every_perturbed_gibbs_state_is_normalized_and_positive,
        RelaxationControls.the_perturbed_gibbs_state_has_unit_isothermal_susceptibility, values.2.1⟩, values.2.2⟩
  | zeroRemovalProbeNotRelaxationIdentification =>
      have boundary := RelaxationControls.a_zero_removal_probe_cannot_identify_the_relaxation_curve
      exact ⟨⟨RelaxationControls.the_degenerate_background_is_an_actual_normalized_canonical_system.1,
        (RelaxationControls.the_full_degenerate_correlation_is_not_its_isolated_relaxation 0).2, boundary.1⟩, boundary.2⟩
  | normalizedDensityNotTraceClassPropagator =>
      exact ⟨⟨InfiniteDiagonalDomains.the_infinite_population_is_normalized,
        InfiniteDiagonalDomains.every_population_is_strictly_positive,
        InfiniteDiagonalDomains.the_population_is_the_gibbs_weight_for_the_same_energy,
        InfiniteDiagonalDomains.each_evolution_entry_has_unit_norm,
        InfiniteDiagonalDomains.a_rank_one_probe_has_an_actual_finite_evolution_trace⟩,
        InfiniteDiagonalDomains.the_unweighted_evolution_is_not_trace_summable 0⟩
  | weakIdentityProbeNotSeparatingGenerator =>
      exact ⟨⟨the_trace_only_candidate_retains_a_normalized_stationary_physical_state,
        the_identity_probe_misses_a_nonzero_hamiltonian, fun _ => rfl, rfl⟩,
        trace_only_evolution_cannot_certify_the_declared_hamiltonian⟩
  | sameKernelNotSameHamiltonianRepresentation =>
      have physical := CanonicalOperatorControls.the_nonzero_hamiltonian_model_is_physical_and_canonically_represented
      exact ⟨⟨physical.1, physical.2.1, physical.2.2,
        CanonicalOperatorControls.the_same_canonical_operator_model_has_a_computed_nonzero_response,
        CanonicalOperatorControls.a_changed_declared_hamiltonian_preserves_the_ungrounded_kernel⟩,
        CanonicalOperatorControls.the_common_energy_representation_rejects_the_changed_hamiltonian⟩
  | injectiveCoefficientsNotOrthonormalBasis =>
      have physical := CanonicalOperatorControls.the_nonzero_hamiltonian_model_is_physical_and_canonically_represented
      exact ⟨⟨physical.1, physical.2.2,
        CanonicalOperatorControls.the_rescaled_matrix_coefficients_are_still_injective⟩,
        CanonicalOperatorControls.injective_coefficients_do_not_supply_an_orthonormal_energy_basis⟩
  | linearizedEquationNotRetardedInitialCondition =>
      exact ⟨⟨the_population_shift_has_a_physical_stationary_background.1,
        the_population_shift_has_a_physical_stationary_background.2,
        the_homogeneous_population_shift_solves_the_linearized_density_equation Real.exp,
        fun time => (the_population_shift_has_zero_trace_and_nonzero_mean Real.exp time).1,
        the_stationary_population_mixture_is_normalized_and_positive Real.exp,
        the_stationary_mixture_solves_the_exact_weak_density_equation Real.exp, Real.tendsto_exp_atBot⟩,
        the_normalized_homogeneous_solution_does_not_have_the_retarded_preparation⟩
  | normalizedPhaseDensityNotBoundaryFreeBracket =>
      obtain ⟨normalized, original, moved⟩ := normalized_phase_volume_does_not_remove_the_poisson_boundary_term
      refine ⟨⟨normalized, original⟩, ?_⟩
      intro equality
      rw [original, moved] at equality
      exact zero_ne_one equality
  | firstOrderDensityResponseNotFiniteResonantAdmittance =>
      refine ⟨the_stationary_model_realizes_the_retarded_first_order_quantum_problem, ?_⟩
      rintro ⟨admittance, finite⟩
      exact the_resonant_admittance_has_no_finite_abel_limit admittance finite
  | finiteAbelGainNotOrdinaryFourierIntegrability =>
      exact ⟨⟨the_stationary_model_realizes_the_retarded_first_order_quantum_problem.1,
        the_nonresonant_abel_admittance_exists_with_the_negative_fourier_sign⟩,
        the_unregulated_fourier_integrand_is_not_absolutely_integrable⟩
  | zeroProbeNotAdmittanceIdentification =>
      exact ⟨⟨the_stationary_model_realizes_the_retarded_first_order_quantum_problem.1,
        the_actual_x_response_kernel_is_nonzero 0, a_zero_probe_cannot_determine_the_resonant_admittance.1⟩,
        a_zero_probe_cannot_determine_the_resonant_admittance.2⟩
  | firstOrderPredictionNotExactAtFiniteAmplitude =>
      refine ⟨⟨the_stationary_model_realizes_the_retarded_first_order_quantum_problem.1,
        the_finite_amplitude_state_is_normalized, the_switched_rotation_solves_the_same_hamiltonian_equation,
        the_actual_unitary_has_the_same_remote_past_initial_condition⟩, ?_⟩
      rintro ⟨epsilon, positive, exactAtAmplitude⟩
      obtain ⟨amplitude, positiveAmplitude, small, different⟩ :=
        arbitrarily_small_finite_drives_still_retain_a_nonlinear_correction epsilon positive
      exact different (exactAtAmplitude amplitude positiveAmplitude small)
  | traceNormalizedTruncationNotPositiveState =>
      have diagnostic := the_normalized_first_order_truncation_has_a_negative_quadratic_expectation 1 (by norm_num)
      refine ⟨⟨the_stationary_model_realizes_the_retarded_first_order_quantum_problem.1, diagnostic.1⟩, ?_⟩
      intro positive
      exact (not_lt_of_ge (positive (positivityProbe 1))) diagnostic.2
  | ensembleMeanNotUndisturbedRepeatedReadout =>
      refine ⟨⟨the_stationary_model_realizes_the_retarded_first_order_quantum_problem.1,
        the_actual_rotation_is_unitary (Real.pi / 4), the_midpoint_measurement_preserves_normalization⟩, ?_⟩
      intro equality
      rw [fresh_preparation_and_intermediate_measurement_have_different_later_means.1,
        fresh_preparation_and_intermediate_measurement_have_different_later_means.2] at equality
      norm_num at equality
  | pointSupportedForceNotUnitImpulse =>
      have diagnostic := a_nonzero_point_force_is_not_a_unit_impulse_response
      refine ⟨⟨the_stationary_model_realizes_the_retarded_first_order_quantum_problem.1, diagnostic.1, diagnostic.2.1⟩, ?_⟩
      intro equality
      rw [diagnostic.2.2 0, diagnostic.2.1] at equality
      norm_num at equality
  | staticSpectralAtomNotOrdinaryDensity =>
      exact ⟨⟨invariant_response_is_nonzero_despite_zero_commutator.1,
        static_canonical_spectrum_has_an_atom_not_an_ordinary_density.1⟩,
        static_canonical_spectrum_has_an_atom_not_an_ordinary_density.2⟩
  | zeroGapAtomNotExternalStaticAdmittance =>
      obtain ⟨active, noAtom, notZero⟩ := no_zero_gap_atom_does_not_mean_zero_static_admittance
      exact ⟨⟨active, noAtom⟩, notZero⟩
  | fixedSystemLocalFDTNotCanonicalSpectralMultiplicity =>
      obtain ⟨active, doubled, localFDT, notReconstruction⟩ :=
        fixed_system_local_fdt_does_not_fix_spectral_multiplicity
      exact ⟨⟨active, doubled, localFDT⟩, notReconstruction⟩
  | pointwiseThermalFDTNotFixedObservableReversal =>
      obtain ⟨active, fdt, different⟩ := pointwise_thermal_fdt_does_not_fix_opposite_observable_lines
      exact ⟨⟨active, fdt⟩, different⟩
  | discreteThermalLineNotIntegrableTimeCorrelation =>
      exact thermal_line_coefficients_do_not_give_an_integrable_time_correlation
  | timeInvariantNotDiagonalInDegenerateBasis =>
      refine ⟨an_off_diagonal_degenerate_observable_is_time_invariant.1, ?_⟩
      intro diagonal
      exact an_off_diagonal_degenerate_observable_is_time_invariant.2
        (diagonal 0 1 (by decide))
  | orderedSpectrumNotSymmetrizedSpectrum =>
      exact ordered_and_symmetrized_noise_are_distinct
  | hermitianCrossCorrelationNotRealSpectrum =>
      obtain ⟨thermal, firstHermitian, secondHermitian, notReal⟩ :=
        hermitian_cross_correlations_need_not_have_real_spectra
      exact ⟨⟨thermal, firstHermitian, secondHermitian⟩, notReal⟩
  | scalarStaticContinuationNotInvariantSectorFDT =>
      obtain ⟨thermal, centered, scalar, notFDT⟩ :=
        scalar_static_continuation_does_not_supply_invariant_sector_fdt
      exact ⟨⟨thermal, centered, scalar⟩, notFDT⟩
  | meanCenteringNotInvariantSubtraction =>
      refine ⟨invariant_subtraction_is_stronger_than_mean_centering.1, ?_⟩
      intro removed
      have retained := invariant_subtraction_is_stronger_than_mean_centering.2.1
      rw [removed 0 0] at retained
      norm_num at retained
  | diagonalRemovalNotDegenerateBlockRemoval =>
      have values := invariant_subtraction_removes_degenerate_off_diagonal_elements
      refine ⟨⟨rfl, values.2.1⟩, ?_⟩
      simpa only [show (0 : Fin 2) ≠ 1 by decide, if_false, values.2.1] using values.2.2
  | consistentCanonicalSpectrumNotLiteralMixedFourierSign =>
      exact SectionFourSpectralReading.canonical_self_spectrum_rejects_the_literal_mixed_sign_reading
  | namedAfterEffectNotPrintedEquationsTwoEightThroughTen =>
      exact
        named_after_effect_output_does_not_supply_equations_two_eight_through_ten
  | weakResponseSetupNotResponseCalculation =>
      exact weak_linear_response_setup_does_not_perform_the_calculation
  | ensembleResponseNotOperationalObservation =>
      exact exact_ensemble_response_does_not_supply_operational_observation
  | calibratedMacroscopicResponseNotContinuousObservation =>
      obtain ⟨_macroscopic, _ensemble, calibrated, notContinuous⟩ :=
        macroscopic_identification_does_not_supply_continuous_particular_observation
      exact ⟨calibrated, notContinuous⟩
  | canonicalEquilibriumNotStaticIsothermalEquality =>
      exact canonical_equilibrium_does_not_identify_static_and_isothermal_values
  | calculatedKernelLimitNotClassicalCorrelationRecovery =>
      obtain ⟨_limit, calculated, notRecovered⟩ :=
        kernel_limit_calculation_does_not_by_itself_establish_classical_recovery
      exact ⟨calculated, notRecovered⟩
  | exactEnsembleFormulaNotTransportApproximation =>
      exact exact_abstract_formula_does_not_justify_transport_equation
  | oneFrequencyRelationNotFullFrequencySector =>
      obtain ⟨_distinct, selected, notFullSector⟩ :=
        relation_at_one_frequency_does_not_establish_the_full_sector
      exact ⟨selected, notFullSector⟩
  | namedCurrentSpectrumNotOrderedTraceFormula =>
      exact named_current_spectrum_does_not_supply_current_trace_formula
  | orderedCurrentTraceNotSpectrumTransformFormula =>
      exact current_trace_does_not_supply_spectrum_transform_formula
  | typedCorrelationPredictionNotTheoremFiveFormula =>
      exact typed_correlation_prediction_does_not_supply_theorem_five_formula
  | fullFrequencySumRuleNotUnchangedProjectedBand =>
      exact a_full_frequency_rule_does_not_transfer_unchanged_to_one_band
  | simpleEinsteinRelationNotInteractingRelation =>
      exact the_simple_einstein_relation_does_not_supply_the_interacting_relation
  | fieldReversedReciprocityNotFrequencyParity =>
      exact field_reciprocity_does_not_supply_frequency_parity

theorem fidelity_certificate
    {T : KuboTypes}
    (context : SemanticContext T)
    (firstOrder : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .firstOrderTimeDomain)
    (response : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearResponse)
    (operational : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .operationalScope)
    (relaxation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalRelaxation)
    (static : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relaxationAndStaticLimits)
    (correlation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .correlationResponse)
    (applications : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magneticAndConduction)
    (reciprocity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fieldReversedReciprocity)
    (fluctuations : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fluctuationDissipation)
    (sumRules : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sumRules)
    (einstein : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .einsteinRelations) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | firstOrderTimeDomain => exact firstOrder
  | linearResponse => exact response
  | operationalScope => exact operational
  | canonicalRelaxation => exact relaxation
  | relaxationAndStaticLimits => exact static
  | correlationResponse => exact correlation
  | magneticAndConduction => exact applications
  | fieldReversedReciprocity => exact reciprocity
  | fluctuationDissipation => exact fluctuations
  | sumRules => exact sumRules
  | einsteinRelations => exact einstein

end Fidelity

end PhysicsLogic.Papers.Kubo1957
