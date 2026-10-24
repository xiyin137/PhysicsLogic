import PhysicsLogic.Papers.Nyquist1928.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Nyquist's 1928 Thermal-Noise Argument

The independently reviewed ledgers retain frequency balance, the printed
classical voltage-noise law, the general-impedance extension, qualified
carrier interpretation, the uncompleted kinetic-theory alternative, and the
separate Planck-energy replacement.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Nyquist1928

open PhysicsLogic.Logic

namespace Fidelity

def equilibriumFrequencyBalanceDependencySteps : List StepId :=
  [.deriveFrequencyResult, .stateTemperatureSetup,
    .supplyFrequencyCalculation]

def printedClassicalNoiseEquationDependencySteps : List StepId :=
  [.retainEquationOneFormula, .deriveFrequencyResult,
    .stateTemperatureSetup, .supplyFrequencyCalculation,
    .stateLineSetup, .supplyModeCalculation,
    .supplyClassicalCalculation]

def classicalVoltageNoiseDependencySteps : List StepId :=
  [.deriveClassicalResult, .statePureResistance,
    .stateLinearDissipation, .stateVoltageFluctuation,
    .deriveFrequencyResult, .stateTemperatureSetup,
    .supplyFrequencyCalculation, .stateLineSetup,
    .supplyModeCalculation, .supplyResistanceReadout,
    .supplyNoiseReadout, .supplyClassicalCalculation,
    .retainEquationOneFormula]

def sharedNoiseDissipationDependencySteps : List StepId :=
  [.realizeSharedResult, .statePureResistance,
    .stateLinearDissipation, .stateVoltageFluctuation,
    .deriveFrequencyResult, .stateTemperatureSetup,
    .supplyFrequencyCalculation, .stateLineSetup,
    .supplyModeCalculation, .supplyResistanceReadout,
    .supplyNoiseReadout, .supplyClassicalCalculation]

def generalImpedanceNetworkDependencySteps : List StepId :=
  [.deriveNetworkResult, .deriveClassicalResult,
    .statePureResistance, .stateLinearDissipation,
    .stateVoltageFluctuation, .deriveFrequencyResult,
    .stateTemperatureSetup, .supplyFrequencyCalculation,
    .stateLineSetup, .supplyModeCalculation,
    .supplyResistanceReadout, .supplyNoiseReadout,
    .supplyClassicalCalculation, .retainEquationOneFormula,
    .stateNetworkSetup, .supplyNetworkCalculation]

def qualifiedMicroscopicCarrierDependencySteps : List StepId :=
  [.deriveCarrierResult, .stateCarrierAssessment]

def unfinishedKineticTheoryDependencySteps : List StepId :=
  [.stateKineticTheoryAssessment]

def qualifiedGasReceiverAnalogyDependencySteps : List StepId :=
  [.deriveGasReceiverResult, .stateGasReceiverSetup,
    .supplyGasReceiverEquilibrium, .stateKineticTheoryAssessment]

def printedPlanckEquationsDependencySteps : List StepId :=
  [.retainEquationsSevenAndEightFormula, .deriveClassicalResult,
    .statePureResistance, .stateLinearDissipation,
    .stateVoltageFluctuation, .deriveFrequencyResult,
    .stateTemperatureSetup, .supplyFrequencyCalculation,
    .stateLineSetup, .supplyModeCalculation,
    .supplyResistanceReadout, .supplyNoiseReadout,
    .supplyClassicalCalculation, .retainEquationOneFormula,
    .supplyPlanckCalculation]

def planckEnergyReplacementDependencySteps : List StepId :=
  [.derivePlanckResult, .deriveClassicalResult,
    .statePureResistance, .stateLinearDissipation,
    .stateVoltageFluctuation, .deriveFrequencyResult,
    .stateTemperatureSetup, .supplyFrequencyCalculation,
    .stateLineSetup, .supplyModeCalculation,
    .supplyResistanceReadout, .supplyNoiseReadout,
    .supplyClassicalCalculation, .retainEquationOneFormula,
    .supplyPlanckCalculation, .retainEquationsSevenAndEightFormula]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .frequencyResult,
     expectedSteps := equilibriumFrequencyBalanceDependencySteps },
   { claim := .equationOneFormula,
     expectedSteps := printedClassicalNoiseEquationDependencySteps },
   { claim := .classicalResult,
     expectedSteps := classicalVoltageNoiseDependencySteps },
   { claim := .sharedResult,
     expectedSteps := sharedNoiseDissipationDependencySteps },
   { claim := .networkResult,
     expectedSteps := generalImpedanceNetworkDependencySteps },
   { claim := .carrierResult,
     expectedSteps := qualifiedMicroscopicCarrierDependencySteps },
   { claim := .kineticTheoryAssessment,
     expectedSteps := unfinishedKineticTheoryDependencySteps },
   { claim := .gasReceiverResult,
     expectedSteps := qualifiedGasReceiverAnalogyDependencySteps },
   { claim := .equationsSevenAndEightFormula,
     expectedSteps := printedPlanckEquationsDependencySteps },
   { claim := .planckResult,
     expectedSteps := planckEnergyReplacementDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .frequencyResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .equationOneFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .classicalResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .sharedResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .networkResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .carrierResult,
     expectedStatuses := [.interpretiveInference] },
   { claim := .kineticTheoryAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .gasReceiverResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .interpretiveInference,
         .authorExpectation] },
   { claim := .equationsSevenAndEightFormula,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .planckResult,
     expectedStatuses :=
       [.controlledApproximation, .paperDerivation,
         .physicalPrinciple] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .frequencyBalance, expectedRoutes := [] },
   { route := .classicalVoltageNoise,
     expectedRoutes := [.frequencyBalance] },
   { route := .generalImpedance,
     expectedRoutes := [.classicalVoltageNoise] },
   { route := .carrierScope, expectedRoutes := [] },
   { route := .gasReceiverAnalogy, expectedRoutes := [] },
   { route := .planckReplacement,
     expectedRoutes := [.classicalVoltageNoise] }]

inductive BoundaryId where
  | namedClassicalNoiseNotPrintedEquation
  | namedPlanckReplacementNotPrintedEquations
  | zeroPointFreePlanckNotHalfQuantum
  | gasReceiverEquilibriumNotCompletedKineticTheory
  | equilibriumDissipativeSetupNotNoiseCalculation
  | separateNoiseAndDissipationNotRelationBridge
  | oneFrequencyRelationNotFullSectorRelation
  | numericalEqualityNotPhysicalNoiseReadout
  | totalPowerNotFrequencyBalance
  | bandPowerNotPointwiseDensity
  | finiteModeCountNotContinuumIdentity
  | thermalModesNotSourceCorrespondence
  | lineLengthAndBandwidthLimitsNotCommuting
  | reactanceModulusNotDissipation
  | imaginaryTransferNotRealPartSquared
  | whiteDensityNotFiniteNoiseIntegral
  | literalEquationEightNotSubstitution
  | matchingNotShortedReflection
  | twoQuadraturesNotTwoThermalEnergies
  | bothDirectionsNotOneWayPower
deriving DecidableEq, Repr

open ThermalNoiseFramework
open PlanckReplacementFormulaReadout.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedClassicalNoiseNotPrintedEquation =>
      PaperFidelity.Separates
        (Countermodels.hasNamedClassicalNoiseRelation
          Countermodels.wrongEquationOneModel)
        (Countermodels.realizesEquationOne
          Countermodels.wrongEquationOneModel)
  | .namedPlanckReplacementNotPrintedEquations =>
      PaperFidelity.Separates
        (NamedPlanckReplacementAt wrongNamedPlanckReplacementReadout)
        (wrongNamedPlanckReplacementReadout.SourceFormulaAt)
  | .zeroPointFreePlanckNotHalfQuantum =>
      PaperFidelity.Separates
        (zeroPointFreePlanckReplacementReadout.SourceFormulaAt)
        (zeroPointFreePlanckReplacementReadout.IncludesHalfQuantumZeroPointAt)
  | .gasReceiverEquilibriumNotCompletedKineticTheory =>
      PaperFidelity.Separates
        (Countermodels.gasReceiverEquilibriumRetained
          Countermodels.equilibriumWithoutKineticCalculation)
        (Countermodels.kineticTheoryCalculationCompleted
          Countermodels.equilibriumWithoutKineticCalculation)
  | .equilibriumDissipativeSetupNotNoiseCalculation =>
      PaperFidelity.Separates
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.setupWithoutNoiseCalculationModel.Setup
        (PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.setupWithoutNoiseCalculationModel.equilibriumNoiseCalculation
          PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.setupWithoutNoiseCalculationModel.system)
  | .separateNoiseAndDissipationNotRelationBridge =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.calculationsWithoutRelationModel.dissipationCalculation () ∧
          PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.calculationsWithoutRelationModel.equilibriumNoiseCalculation () ∧
            PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.calculationsWithoutRelationModel.noiseDissipationRelationCalculation ())
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.calculationsWithoutRelationModel.NoiseDissipationRelationBridge
  | .oneFrequencyRelationNotFullSectorRelation =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.oneFrequencyOnlyModel.noiseValueAt
            .target .drive .low =
          PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.oneFrequencyOnlyModel.noisePredictedFromDissipationAt
            .selected .low
              (PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.oneFrequencyOnlyModel.dissipationValueAt
                .target .low))
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.oneFrequencyOnlyModel.NoiseDissipationRelationBridge
  | .numericalEqualityNotPhysicalNoiseReadout =>
      PaperFidelity.Separates
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.equalValuesWithoutPhysicalReadoutModel.NoiseDissipationRelationBridge
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.equalValuesWithoutPhysicalReadoutModel.NoiseReadoutBridge
  | .totalPowerNotFrequencyBalance =>
      PaperFidelity.Separates
        (ThermalCircuit.Countermodels.equalTotalUnequalBands.PhysicalAt ∧ ThermalCircuit.Countermodels.equalTotalUnequalBands.netPower = 0)
        (ThermalCircuit.Countermodels.equalTotalUnequalBands.bandNetPower (Set.Ioc 0 1) = 0)
  | .bandPowerNotPointwiseDensity =>
      PaperFidelity.Separates
        (ThermalCircuit.Countermodels.pointChangedSpectrum.PhysicalAt ∧ ∀ band, ThermalCircuit.Countermodels.pointChangedSpectrum.bandNetPower band = 0)
        (∀ frequency, 0 < frequency -> ThermalCircuit.Countermodels.pointChangedSpectrum.firstVoltageSpectrum frequency = ThermalCircuit.Countermodels.pointChangedSpectrum.secondVoltageSpectrum frequency)
  | .finiteModeCountNotContinuumIdentity =>
      PaperFidelity.Separates
        (ThermalCircuit.Countermodels.unitLine.PhysicalAt ∧ (ThermalCircuit.Countermodels.lowBand (1 / 8)).PhysicalAt ∧ (ThermalCircuit.Countermodels.lowBand (1 / 8)).carrier.Nonempty)
        (((ThermalCircuit.Countermodels.unitLine.modes (ThermalCircuit.Countermodels.lowBand (1 / 8))).card : Real) = ThermalCircuit.Countermodels.unitLine.continuumCount (ThermalCircuit.Countermodels.lowBand (1 / 8)))
  | .thermalModesNotSourceCorrespondence =>
      PaperFidelity.Separates
        (ThermalCircuit.Countermodels.unmatchedThermalSource.PhysicalAt ∧ ThermalCircuit.Countermodels.unmatchedThermalSource.ModeThermalizationAt)
        ThermalCircuit.Countermodels.unmatchedThermalSource.SourceCorrespondenceAt
  | .lineLengthAndBandwidthLimitsNotCommuting =>
      PaperFidelity.Separates
        ThermalCircuit.Countermodels.lineBandwidthFamily.NoncommutingLimitsAt
        ThermalCircuit.Countermodels.lineBandwidthFamily.CommutingLimitsAt
  | .reactanceModulusNotDissipation =>
      PaperFidelity.Separates
        (ThermalCircuit.Countermodels.reactiveNetwork.PhysicalAt ∧ ThermalCircuit.Countermodels.reactiveNetwork.BalancedAt ∧ ThermalCircuit.Countermodels.reactiveNetwork.networkVoltageDensity = 4 * ThermalCircuit.Countermodels.reactiveNetwork.networkImpedance.re)
        (ThermalCircuit.Countermodels.reactiveNetwork.networkVoltageDensity = 4 * ‖ThermalCircuit.Countermodels.reactiveNetwork.networkImpedance‖)
  | .imaginaryTransferNotRealPartSquared =>
      PaperFidelity.Separates
        (ThermalCircuit.Countermodels.unfilteredWhiteCurrent.ClassicalSourceAt ∧ ThermalCircuit.Countermodels.unfilteredWhiteCurrent.TransferAt)
        (ThermalCircuit.Countermodels.unfilteredWhiteCurrent.ordinaryCurrentDensity 1 = ThermalCircuit.Countermodels.unfilteredWhiteCurrent.voltageDensity 1 * (ThermalCircuit.Countermodels.unfilteredWhiteCurrent.admittance (2 * Real.pi)).re ^ 2)
  | .whiteDensityNotFiniteNoiseIntegral =>
      PaperFidelity.Separates
        (ThermalCircuit.Countermodels.unfilteredWhiteCurrent.ClassicalSourceAt ∧ ThermalCircuit.Countermodels.unfilteredWhiteCurrent.TransferAt)
        ThermalCircuit.Countermodels.unfilteredWhiteCurrent.FiniteResponseAt
  | .literalEquationEightNotSubstitution =>
      PaperFidelity.Separates
        literalAndSubstitutedReadout.SourceFormulaAt
        (literalAndSubstitutedReadout.printedVoltageNoiseSpectralDensityValueAt () = literalAndSubstitutedReadout.alternativeVoltageNoiseSpectralDensityValueAt ())
  | .matchingNotShortedReflection =>
      PaperFidelity.Separates
        (ThermalCircuit.Countermodels.unitLine.PhysicalAt ∧ ThermalCircuit.Countermodels.unitLine.reflection ThermalCircuit.Countermodels.unitLine.impedance = 0)
        (ThermalCircuit.Countermodels.unitLine.reflection 0 = 0)
  | .twoQuadraturesNotTwoThermalEnergies =>
      PaperFidelity.Separates
        ((ThermalCircuit.Countermodels.momentMode 1).EquipartitionAt 1 1 ∧ (ThermalCircuit.Countermodels.momentMode 1).meanEnergy = 1)
        ((ThermalCircuit.Countermodels.momentMode 1).meanEnergy = 2)
  | .bothDirectionsNotOneWayPower =>
      PaperFidelity.Separates
        (ThermalCircuit.Countermodels.unitLine.PhysicalAt ∧ (ThermalCircuit.Countermodels.lowBand 1).PhysicalAt ∧ ThermalCircuit.Countermodels.unitLine.finiteDirectionalPower (ThermalCircuit.Countermodels.lowBand 1) 1 = 1)
        (((ThermalCircuit.Countermodels.unitLine.modes (ThermalCircuit.Countermodels.lowBand 1)).card : Real) / ThermalCircuit.Countermodels.unitLine.transitTime = ThermalCircuit.Countermodels.unitLine.finiteDirectionalPower (ThermalCircuit.Countermodels.lowBand 1) 1)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 30000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedClassicalNoiseNotPrintedEquation =>
      exact
        Countermodels.named_classical_noise_relation_does_not_supply_equation_one
  | namedPlanckReplacementNotPrintedEquations =>
      exact named_planck_replacement_does_not_supply_equations_seven_and_eight
  | zeroPointFreePlanckNotHalfQuantum =>
      exact nyquist_planck_formula_does_not_include_callen_welton_zero_point
  | gasReceiverEquilibriumNotCompletedKineticTheory =>
      exact
        Countermodels.gas_receiver_equilibrium_does_not_supply_completed_kinetic_theory_calculation
  | equilibriumDissipativeSetupNotNoiseCalculation =>
      exact
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.equilibrium_dissipative_setup_does_not_supply_noise_calculation
  | separateNoiseAndDissipationNotRelationBridge =>
      obtain ⟨dissipation, noise, calculation, notBridge⟩ :=
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.dissipation_and_noise_calculations_do_not_supply_relation_bridge
      exact ⟨⟨dissipation, noise, calculation⟩, notBridge⟩
  | oneFrequencyRelationNotFullSectorRelation =>
      exact
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.one_frequency_relation_does_not_establish_sector_relation
  | numericalEqualityNotPhysicalNoiseReadout =>
      obtain ⟨equality, _notDissipation, notNoise⟩ :=
        PhysicsLogic.Framework.EquilibriumNoiseDissipationContext.Countermodels.numerical_equality_does_not_supply_physical_readout
      exact ⟨equality, notNoise⟩
  | totalPowerNotFrequencyBalance =>
      have result := ThermalCircuit.Countermodels.equal_total_transferred_power_does_not_establish_frequency_local_balance
      exact ⟨⟨result.1, result.2.1⟩, result.2.2⟩
  | bandPowerNotPointwiseDensity =>
      have result := ThermalCircuit.Countermodels.every_band_power_can_agree_without_pointwise_density_agreement
      exact ⟨⟨result.1, result.2.1⟩, result.2.2⟩
  | finiteModeCountNotContinuumIdentity =>
      have result := ThermalCircuit.Countermodels.a_finite_line_with_positive_bandwidth_need_not_have_any_mode_in_that_band
      refine ⟨⟨result.1, result.2.1, (ThermalCircuit.Countermodels.lowBand (1 / 8)).a_positive_width_band_has_an_actual_frequency result.2.1⟩, ?_⟩
      intro equality
      rw [result.2.2.1, result.2.2.2.1] at equality
      norm_num at equality
  | thermalModesNotSourceCorrespondence =>
      have result := ThermalCircuit.Countermodels.thermal_line_modes_do_not_identify_an_unrelated_source_voltage_law
      exact ⟨⟨result.1, result.2.1⟩, result.2.2⟩
  | lineLengthAndBandwidthLimitsNotCommuting =>
      exact ThermalCircuit.Countermodels.the_shared_ordered_limit_paradigm_rejects_interchanging_the_line_and_bandwidth_limits
  | reactanceModulusNotDissipation =>
      have result := ThermalCircuit.Countermodels.a_reactive_impedance_has_no_dissipative_noise_even_though_its_modulus_is_nonzero
      exact ⟨⟨result.1, result.2.1, result.2.2.1⟩, result.2.2.2⟩
  | imaginaryTransferNotRealPartSquared =>
      have result := ThermalCircuit.Countermodels.imaginary_transfer_has_nonzero_noise_and_requires_the_modulus_square
      exact ⟨⟨result.1, result.2.1⟩, result.2.2⟩
  | whiteDensityNotFiniteNoiseIntegral =>
      have result := ThermalCircuit.Countermodels.imaginary_transfer_has_nonzero_noise_and_requires_the_modulus_square
      exact ⟨⟨result.1, result.2.1⟩, ThermalCircuit.Countermodels.an_unfiltered_white_spectrum_does_not_define_a_finite_total_noise.2⟩
  | literalEquationEightNotSubstitution =>
      have result := the_literal_equation_eight_is_not_its_equation_seven_substitution
      exact ⟨result.2.1, result.2.2⟩
  | matchingNotShortedReflection =>
      have result := ThermalCircuit.Countermodels.matching_the_loaded_line_does_not_make_the_shorted_line_reflection_free
      exact ⟨⟨result.1, result.2.1⟩, result.2.2⟩
  | twoQuadraturesNotTwoThermalEnergies =>
      have result := ThermalCircuit.Countermodels.two_quadratures_share_one_thermal_mode_energy_instead_of_two
      exact ⟨⟨result.1, result.2.1⟩, result.2.2⟩
  | bothDirectionsNotOneWayPower =>
      have result := ThermalCircuit.Countermodels.counting_both_propagation_directions_as_one_doubles_the_computed_power
      exact ⟨⟨result.1, result.2.1, result.2.2.1⟩, result.2.2.2⟩

theorem fidelity_certificate
    {T : NyquistTypes}
    (context : SemanticContext T)
    (frequency : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .frequencyBalance)
    (classical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .classicalVoltageNoise)
    (network : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalImpedance)
    (carrier : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .carrierScope)
    (gas : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gasReceiverAnalogy)
    (planck : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .planckReplacement) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | frequencyBalance => exact frequency
  | classicalVoltageNoise => exact classical
  | generalImpedance => exact network
  | carrierScope => exact carrier
  | gasReceiverAnalogy => exact gas
  | planckReplacement => exact planck

end Fidelity

end PhysicsLogic.Papers.Nyquist1928
