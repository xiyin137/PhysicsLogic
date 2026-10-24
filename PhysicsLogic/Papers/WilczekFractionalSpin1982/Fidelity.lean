import PhysicsLogic.Papers.WilczekFractionalSpin1982.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for WilczekFractionalSpin1982

Charge-flux composites, selected Bose and Fermi exchange endpoints, fractional exchange phases, full winding versus exchange, continuous interpolation, harmonic spectra, and unresolved many-anyon dynamics remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WilczekFractionalSpin1982

open PhysicsLogic.Logic

namespace Fidelity

open FractionalSpinFramework.Countermodels

def oneResultDependencySteps : List StepId :=
  [.deriveOneAnyonResult, .stateOneAnyonSetup, .supplyOneAnyonCalculation]

def twoSetupDependencySteps : List StepId :=
  [.deriveTwoAnyonSetup, .deriveOneAnyonResult, .stateOneAnyonSetup,
   .supplyOneAnyonCalculation, .stateTwoAnyonLocalSetup]

def exchangePhaseDependencySteps : List StepId :=
  [.deriveExchangePhase, .deriveTwoAnyonSetup, .deriveOneAnyonResult,
   .stateOneAnyonSetup, .supplyOneAnyonCalculation, .stateTwoAnyonLocalSetup,
   .supplyTwoAnyonCalculation]

def fractionalStatisticsDependencySteps : List StepId :=
  [.deriveFractionalStatistics, .deriveExchangePhase, .deriveTwoAnyonSetup,
   .deriveOneAnyonResult, .stateOneAnyonSetup, .supplyOneAnyonCalculation,
   .stateTwoAnyonLocalSetup, .supplyTwoAnyonCalculation, .stateIntermediateParameter,
   .stateClassificationBridge]

def continuousFamilyDependencySteps : List StepId :=
  [.retainContinuousChargeFluxFamily, .deriveExchangePhase,
   .deriveTwoAnyonSetup, .deriveOneAnyonResult, .stateOneAnyonSetup,
   .supplyOneAnyonCalculation, .stateTwoAnyonLocalSetup,
   .supplyTwoAnyonCalculation, .stateIntermediateParameter,
   .stateClassificationBridge]

def spinSetupDependencySteps : List StepId :=
  [.deriveSpinSetup, .deriveExchangePhase, .deriveTwoAnyonSetup, .deriveOneAnyonResult,
   .stateOneAnyonSetup, .supplyOneAnyonCalculation, .stateTwoAnyonLocalSetup,
   .supplyTwoAnyonCalculation, .stateSpinLocalSetup]

def spinResultDependencySteps : List StepId :=
  [.deriveSpinResult, .deriveSpinSetup, .deriveExchangePhase, .deriveTwoAnyonSetup,
   .deriveOneAnyonResult, .stateOneAnyonSetup, .supplyOneAnyonCalculation,
   .stateTwoAnyonLocalSetup, .supplyTwoAnyonCalculation, .stateSpinLocalSetup,
   .supplySpinCalculation]

def relativeResultDependencySteps : List StepId :=
  [.deriveRelativeResult, .deriveExchangePhase, .deriveTwoAnyonSetup,
   .deriveOneAnyonResult, .stateOneAnyonSetup, .supplyOneAnyonCalculation,
   .stateTwoAnyonLocalSetup, .supplyTwoAnyonCalculation, .stateRelativeLocalData,
   .supplyRelativeAssessment]

def harmonicSetupDependencySteps : List StepId :=
  [.deriveHarmonicSetup, .deriveExchangePhase, .deriveTwoAnyonSetup,
   .deriveOneAnyonResult, .stateOneAnyonSetup, .supplyOneAnyonCalculation,
   .stateTwoAnyonLocalSetup, .supplyTwoAnyonCalculation, .stateHarmonicLocalSetup]

def harmonicResultDependencySteps : List StepId :=
  [.deriveHarmonicResult, .deriveHarmonicSetup, .deriveExchangePhase,
   .deriveTwoAnyonSetup, .deriveOneAnyonResult, .stateOneAnyonSetup,
   .supplyOneAnyonCalculation, .stateTwoAnyonLocalSetup, .supplyTwoAnyonCalculation,
   .stateHarmonicLocalSetup, .stateHarmonicIntermediateParameter,
   .supplyHarmonicCalculation]

def windingSetupDependencySteps : List StepId :=
  [.deriveWindingSetup, .deriveExchangePhase, .deriveTwoAnyonSetup,
   .deriveOneAnyonResult, .stateOneAnyonSetup, .supplyOneAnyonCalculation,
   .stateTwoAnyonLocalSetup, .supplyTwoAnyonCalculation]

def windingResultDependencySteps : List StepId :=
  [.deriveWindingResult, .deriveWindingSetup, .deriveExchangePhase,
   .deriveTwoAnyonSetup, .deriveOneAnyonResult, .stateOneAnyonSetup,
   .supplyOneAnyonCalculation, .stateTwoAnyonLocalSetup, .supplyTwoAnyonCalculation,
   .supplyWindingCalculation]

def manySetupDependencySteps : List StepId :=
  [.deriveManyAnyonSetup, .deriveFractionalStatistics, .deriveExchangePhase,
   .deriveTwoAnyonSetup, .deriveOneAnyonResult, .stateOneAnyonSetup,
   .supplyOneAnyonCalculation, .stateTwoAnyonLocalSetup, .supplyTwoAnyonCalculation,
   .stateIntermediateParameter, .stateClassificationBridge, .stateManyAnyonLocalSetup]

def manyResultDependencySteps : List StepId :=
  [.retainManyAnyonLimitation, .deriveManyAnyonSetup, .deriveFractionalStatistics,
   .deriveExchangePhase, .deriveTwoAnyonSetup, .deriveOneAnyonResult,
   .stateOneAnyonSetup, .supplyOneAnyonCalculation, .stateTwoAnyonLocalSetup,
   .supplyTwoAnyonCalculation, .stateIntermediateParameter, .stateClassificationBridge,
   .stateManyAnyonLocalSetup, .supplyManyAnyonAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .oneSetup, expectedSteps := [.stateOneAnyonSetup] },
   { claim := .oneCalculation, expectedSteps := [.supplyOneAnyonCalculation] },
   { claim := .oneResult, expectedSteps := oneResultDependencySteps },
   { claim := .twoLocalSetup, expectedSteps := [.stateTwoAnyonLocalSetup] },
   { claim := .twoSetup, expectedSteps := twoSetupDependencySteps },
   { claim := .twoCalculation, expectedSteps := [.supplyTwoAnyonCalculation] },
   { claim := .exchangePhase, expectedSteps := exchangePhaseDependencySteps },
   { claim := .intermediateParameter, expectedSteps := [.stateIntermediateParameter] },
   { claim := .classificationBridge, expectedSteps := [.stateClassificationBridge] },
   { claim := .fractionalStatistics, expectedSteps := fractionalStatisticsDependencySteps },
   { claim := .continuousFamily, expectedSteps := continuousFamilyDependencySteps },
   { claim := .spinLocalSetup, expectedSteps := [.stateSpinLocalSetup] },
   { claim := .spinSetup, expectedSteps := spinSetupDependencySteps },
   { claim := .spinCalculation, expectedSteps := [.supplySpinCalculation] },
   { claim := .spinResult, expectedSteps := spinResultDependencySteps },
   { claim := .relativeLocalData, expectedSteps := [.stateRelativeLocalData] },
   { claim := .relativeAssessment, expectedSteps := [.supplyRelativeAssessment] },
   { claim := .relativeResult, expectedSteps := relativeResultDependencySteps },
   { claim := .harmonicLocalSetup, expectedSteps := [.stateHarmonicLocalSetup] },
   { claim := .harmonicSetup, expectedSteps := harmonicSetupDependencySteps },
   { claim := .harmonicIntermediateParameter, expectedSteps := [.stateHarmonicIntermediateParameter] },
   { claim := .harmonicCalculation, expectedSteps := [.supplyHarmonicCalculation] },
   { claim := .harmonicResult, expectedSteps := harmonicResultDependencySteps },
   { claim := .windingSetup, expectedSteps := windingSetupDependencySteps },
   { claim := .windingCalculation, expectedSteps := [.supplyWindingCalculation] },
   { claim := .windingResult, expectedSteps := windingResultDependencySteps },
   { claim := .manyLocalSetup, expectedSteps := [.stateManyAnyonLocalSetup] },
   { claim := .manySetup, expectedSteps := manySetupDependencySteps },
   { claim := .manyAssessment, expectedSteps := [.supplyManyAnyonAssessment] },
   { claim := .manyResult, expectedSteps := manyResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .oneSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .oneCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .oneResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .twoLocalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .twoSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .twoCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .exchangePhase,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .intermediateParameter,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .classificationBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .fractionalStatistics,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .interpretiveInference] },
   { claim := .continuousFamily,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .interpretiveInference] },
   { claim := .spinLocalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .spinSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .spinCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .spinResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .relativeLocalData,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .relativeAssessment,
     expectedStatuses := [.paperDerivation] },
   { claim := .relativeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .harmonicLocalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .harmonicSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .harmonicIntermediateParameter,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .harmonicCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .harmonicResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .windingSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .windingCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .windingResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .manyLocalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .manySetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .interpretiveInference] },
   { claim := .manyAssessment,
     expectedStatuses := [.paperDerivation] },
   { claim := .manyResult,
     expectedStatuses := [.openObligation, .paperDerivation, .physicalPrinciple, .controlledApproximation, .interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .oneAnyonAngularMomentum, expectedRoutes := [] },
   { route := .twoAnyonExchange, expectedRoutes := [.oneAnyonAngularMomentum] },
   { route := .generalizedSpinStatistics, expectedRoutes := [.twoAnyonExchange] },
   { route := .relativeMotion, expectedRoutes := [.twoAnyonExchange] },
   { route := .harmonicWell, expectedRoutes := [.twoAnyonExchange] },
   { route := .windingPaths, expectedRoutes := [.twoAnyonExchange] },
   { route := .manyAnyonScope, expectedRoutes := [.twoAnyonExchange] }]

inductive BoundaryId where
  | discreteExchangePhasesNotContinuousInterpolation
  | threePhysicalCompositesNotFullChargeFluxFamily
  | formalPhaseContinuumNotPhysicalComposites
  | fixedChargeFluxProductNotStatisticsInterpolation
  | chargeFluxAndWindingNotExchangePhaseLaw
  | nonendpointParameterNotIntermediate
  | fullWindingNotExchangeBoundaryCondition
  | twoAnyonSpectrumNotManyAnyonSolution
  | completeChargeFluxFamilyNotManyAnyonSolution
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .discreteExchangePhasesNotContinuousInterpolation =>
      PaperFidelity.Separates
        (testBosonicEndpointAt discreteExchangePhasesWithoutContinuousFamily ∧ testFermionicEndpointAt discreteExchangePhasesWithoutContinuousFamily ∧ testIntermediateClassificationAt discreteExchangePhasesWithoutContinuousFamily ∧ testFractionalExchangePhaseAt discreteExchangePhasesWithoutContinuousFamily)
        (testContinuousStatisticsInterpolationAt discreteExchangePhasesWithoutContinuousFamily)
  | .threePhysicalCompositesNotFullChargeFluxFamily =>
      PaperFidelity.Separates
        (threeChargeFluxCompositesWithoutFullFamily.HasSourceChargeFluxLaw ∧
          (threeChargeFluxCompositesWithoutFullFamily
            |>.HasSourceExchangeAndWindingLaws) ∧
            (threeChargeFluxCompositesWithoutFullFamily
              |>.HasBoseFermiAndSelectedMembers))
        (threeChargeFluxCompositesWithoutFullFamily
          |>.HasPhysicalMemberAtEveryParameter)
  | .formalPhaseContinuumNotPhysicalComposites =>
      PaperFidelity.Separates
        (formalPhaseContinuumWithoutPhysicalComposites.HasSourceChargeFluxLaw ∧
          (formalPhaseContinuumWithoutPhysicalComposites
            |>.HasSourceExchangeAndWindingLaws))
        (formalPhaseContinuumWithoutPhysicalComposites
          |>.HasPhysicalMemberAtEveryParameter)
  | .fixedChargeFluxProductNotStatisticsInterpolation =>
      PaperFidelity.Separates
        ((physicalPhaseFamilyWithFixedWrongChargeFluxProduct
            |>.HasPhysicalMemberAtEveryParameter) ∧
          (physicalPhaseFamilyWithFixedWrongChargeFluxProduct
            |>.HasSourceExchangeAndWindingLaws) ∧
            (physicalPhaseFamilyWithFixedWrongChargeFluxProduct
              |>.HasOneFixedChargeFluxProduct))
        (physicalPhaseFamilyWithFixedWrongChargeFluxProduct
          |>.HasSourceChargeFluxLaw)
  | .chargeFluxAndWindingNotExchangePhaseLaw =>
      PaperFidelity.Separates
        ((physicalChargeFluxFamilyWithWrongExchangePhases
            |>.HasSourceChargeFluxLaw) ∧
          (physicalChargeFluxFamilyWithWrongExchangePhases
            |>.HasPhysicalMemberAtEveryParameter) ∧
            (physicalChargeFluxFamilyWithWrongExchangePhases
              |>.HasTwoExchangeWindingRelation))
        (physicalChargeFluxFamilyWithWrongExchangePhases
          |>.HasSourceExchangeAndWindingLaws)
  | .nonendpointParameterNotIntermediate =>
      PaperFidelity.Separates
        (nonendpointParameterOutsideInterpolationInterval
          |>.DiffersFromBothStatisticsEndpoints)
        (nonendpointParameterOutsideInterpolationInterval
          |>.IsStrictlyBetweenStatisticsEndpoints)
  | .fullWindingNotExchangeBoundaryCondition =>
      PaperFidelity.Separates
        (fullWindingWithoutExchangeBoundaryCalculation.HasMeasuredFullWindingPhase)
        (fullWindingWithoutExchangeBoundaryCalculation.HasExchangeBoundaryRelation)
  | .twoAnyonSpectrumNotManyAnyonSolution =>
      PaperFidelity.Separates
        (twoAnyonSpectrumWithoutManyAnyonSolution.HasSolvedTwoAnyonSpectrum)
        (twoAnyonSpectrumWithoutManyAnyonSolution.HasSolvedManyAnyonDynamics)
  | .completeChargeFluxFamilyNotManyAnyonSolution =>
      PaperFidelity.Separates
        (physicallyRealizedSourceChargeFluxFamily.HasCompleteSourceFamily ∧
          twoAnyonSpectrumWithoutManyAnyonSolution.HasSolvedTwoAnyonSpectrum)
        (twoAnyonSpectrumWithoutManyAnyonSolution.HasSolvedManyAnyonDynamics)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1700000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | discreteExchangePhasesNotContinuousInterpolation =>
      exact by have w := endpoint_intermediate_and_fractional_phase_do_not_supply_continuous_interpolation; exact ⟨⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1⟩, w.2.2.2.2⟩
  | threePhysicalCompositesNotFullChargeFluxFamily =>
      have witness :=
        three_physical_charge_flux_composites_do_not_supply_the_full_family
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩,
        witness.2.2.2⟩
  | formalPhaseContinuumNotPhysicalComposites =>
      have witness :=
        continuous_phase_formulas_do_not_realize_charge_flux_composites
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | fixedChargeFluxProductNotStatisticsInterpolation =>
      have witness :=
        fixed_charge_flux_product_does_not_interpolate_between_statistics
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩,
        witness.2.2.2⟩
  | chargeFluxAndWindingNotExchangePhaseLaw =>
      have witness :=
        charge_flux_and_two_exchange_relation_do_not_fix_source_phases
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩,
        witness.2.2.2⟩
  | nonendpointParameterNotIntermediate =>
      exact
        differing_from_bose_and_fermi_endpoints_does_not_make_delta_intermediate
  | fullWindingNotExchangeBoundaryCondition =>
      exact full_winding_phase_does_not_supply_the_exchange_boundary_condition
  | twoAnyonSpectrumNotManyAnyonSolution =>
      exact two_anyon_spectrum_does_not_solve_many_anyon_statistical_mechanics
  | completeChargeFluxFamilyNotManyAnyonSolution =>
      have witness :=
        complete_charge_flux_family_does_not_solve_many_anyon_dynamics
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩

theorem fidelity_certificate
    {T : WilczekTypes}
    (context : SemanticContext T)
    (oneAnyonAngularMomentum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneAnyonAngularMomentum)
    (twoAnyonExchange : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twoAnyonExchange)
    (generalizedSpinStatistics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalizedSpinStatistics)
    (relativeMotion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativeMotion)
    (harmonicWell : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .harmonicWell)
    (windingPaths : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .windingPaths)
    (manyAnyonScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .manyAnyonScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | oneAnyonAngularMomentum => exact oneAnyonAngularMomentum
  | twoAnyonExchange => exact twoAnyonExchange
  | generalizedSpinStatistics => exact generalizedSpinStatistics
  | relativeMotion => exact relativeMotion
  | harmonicWell => exact harmonicWell
  | windingPaths => exact windingPaths
  | manyAnyonScope => exact manyAnyonScope

end Fidelity

end PhysicsLogic.Papers.WilczekFractionalSpin1982
