import PhysicsLogic.Papers.Nyquist1928
import PhysicsLogic.Papers.Nyquist1928.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Nyquist 1928

Every source-map atom receives proposition-valued paper-local semantics and
every route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Nyquist1928

open PhysicsLogic.Logic

structure SemanticContext (T : NyquistTypes) where
  framework : ThermalNoiseFramework T

namespace SemanticContext

variable {T : NyquistTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .equalTemperatureSetup =>
      context.framework.EqualTemperatureExchangeSetup
  | .frequencyBalanceCalculation =>
      context.framework.FrequencyBalanceCalculation
  | .frequencyLocalEquilibrium =>
      context.framework.EstablishedFrequencyLocalEquilibrium
  | .pureResistance =>
      context.framework.pureResistanceAt
        context.framework.conductorI context.framework.equilibriumRegime
  | .linearDissipation =>
      context.framework.linearDissipativeAt
        context.framework.conductorI context.framework.equilibriumRegime
  | .thermalVoltageFluctuation =>
      context.framework.thermalVoltageFluctuationsAt
        context.framework.conductorI context.framework.equilibriumRegime
  | .matchedLineSetup =>
      context.framework.MatchedTransmissionLineSetup
  | .modeCountingCalculation =>
      context.framework.ModeCountingCalculation
  | .resistanceReadoutCalculation =>
      context.framework.ResistanceReadoutCalculation
  | .circuitNoiseReadoutCalculation =>
      context.framework.CircuitNoiseReadoutCalculation
  | .classicalRelationCalculation =>
      context.framework.ClassicalNoiseRelationCalculation
  | .printedEquationOneClassicalVoltageNoiseFormula =>
      context.framework.PrintedEquationOneClassicalVoltageNoiseFormula
  | .classicalVoltageNoiseLaw =>
      context.framework.EstablishedClassicalVoltageNoiseLaw
  | .sharedNoiseDissipation =>
      context.framework.toEquilibriumNoiseDissipationContext
        |>.EstablishedEquilibriumNoiseDissipationAt
          context.framework.equilibriumNoiseDissipationModel
  | .equilibriumNetworkSetup =>
      context.framework.equilibriumImpedanceNetworkAt
        context.framework.selectedNetwork context.framework.selectedTemperature
          context.framework.equilibriumRegime
  | .generalImpedanceCalculation =>
      context.framework.GeneralImpedanceCalculation
  | .generalImpedanceAndCurrentResult =>
      context.framework.EstablishedGeneralImpedanceAndCurrentNoise
  | .carrierScopeAssessment =>
      context.framework.CarrierScopeAssessment
  | .carrierScopeResult =>
      ¬context.framework.carrierPropertyAppearsExplicitlyInUniversalLaw
          context.framework.carrierCharge ∧
        ¬context.framework.carrierPropertyAppearsExplicitlyInUniversalLaw
          context.framework.carrierNumber ∧
        ¬context.framework.carrierPropertyAppearsExplicitlyInUniversalLaw
          context.framework.carrierMass ∧
        context.framework.carrierPropertyInfluencesResistance
          context.framework.carrierCharge context.framework.conductorI ∧
        context.framework.carrierPropertyInfluencesResistance
          context.framework.carrierNumber context.framework.conductorI ∧
        context.framework.carrierPropertyInfluencesResistance
          context.framework.carrierMass context.framework.conductorI
  | .gasReceiverAnalogySetup =>
      context.framework.GasReceiverAnalogySetup
  | .gasReceiverEquilibriumCalculation =>
      context.framework.GasReceiverEquilibriumCalculation
  | .kineticTheoryAlternativeAssessment =>
      context.framework.KineticTheoryAlternativeAssessment
  | .qualifiedGasReceiverAnalogy =>
      context.framework.EstablishedQualifiedGasReceiverAnalogy
  | .planckReplacementCalculation =>
      context.framework.PlanckReplacementCalculation
  | .printedEquationsSevenAndEightPlanckNoiseFormula =>
      context.framework.PrintedEquationsSevenAndEightPlanckNoiseFormula
  | .planckReplacementResult =>
      context.framework.PrintedEquationsSevenAndEightPlanckNoiseFormula ∧
        ∀ frequency,
          context.framework.selectedFrequencySector frequency →
            context.framework.planckVoltageNoiseValueAt
                context.framework.conductorI frequency =
                context.framework.planckNoiseFromResistanceAt
                  context.framework.selectedTemperature frequency
                    (context.framework.resistanceValueAt
                      context.framework.conductorI frequency) ∧
              ¬context.framework.zeroPointContributionIncludedInPaperFormulaAt
                  context.framework.conductorI frequency ∧
                ¬(context.framework
                  |>.classicalAndPlanckPredictionsExperimentallyDistinguishableAt
                    context.framework.conductorI frequency
                      context.framework.equilibriumRegime)

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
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
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem frequency_balance_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.EqualTemperatureExchangeSetup)
    (calculation : context.framework.FrequencyBalanceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .frequencyBalance := by
  have setupClaim :=
    atomClaim context .temperatureSetup .equalTemperatureSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .frequencyCalculation .frequencyBalanceCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom frequencyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTemperatureSetup, .supplyFrequencyCalculation,
        .deriveFrequencyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTemperatureSetup
        .temperatureSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyFrequencyCalculation
        .frequencyCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFrequencyResult
        [.temperatureSetup, .frequencyCalculation]
        .frequencyResult (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.temperatureSetup, .frequencyCalculation]
          premises .temperatureSetup .equalTemperatureSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.temperatureSetup, .frequencyCalculation]
          premises .frequencyCalculation .frequencyBalanceCalculation
            (by simp) (by rfl)
      exact atomClaim context .frequencyResult .frequencyLocalEquilibrium
        (by rfl)
          (context.framework
            |>.second_law_filter_argument_yields_frequency_local_balance
              selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds frequencyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .frequencyBalance frequencyRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem classical_voltage_noise_route_is_semantically_realized
    (context : SemanticContext T)
    (frequencyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .frequencyBalance)
    (pureResistance :
      context.framework.pureResistanceAt
        context.framework.conductorI context.framework.equilibriumRegime)
    (linear :
      context.framework.linearDissipativeAt
        context.framework.conductorI context.framework.equilibriumRegime)
    (fluctuation :
      context.framework.thermalVoltageFluctuationsAt
        context.framework.conductorI context.framework.equilibriumRegime)
    (line : context.framework.MatchedTransmissionLineSetup)
    (modes : context.framework.ModeCountingCalculation)
    (resistance : context.framework.ResistanceReadoutCalculation)
    (noise : context.framework.CircuitNoiseReadoutCalculation)
    (relation : context.framework.ClassicalNoiseRelationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .classicalVoltageNoise := by
  have pureResistanceClaim :=
    atomClaim context .pureResistance .pureResistance
      (by rfl) pureResistance
  have linearClaim :=
    atomClaim context .linearDissipation .linearDissipation
      (by rfl) linear
  have fluctuationClaim :=
    atomClaim context .voltageFluctuation .thermalVoltageFluctuation
      (by rfl) fluctuation
  have lineClaim :=
    atomClaim context .lineSetup .matchedLineSetup (by rfl) line
  have modesClaim :=
    atomClaim context .modeCalculation .modeCountingCalculation
      (by rfl) modes
  have resistanceClaim :=
    atomClaim context .resistanceReadout .resistanceReadoutCalculation
      (by rfl) resistance
  have noiseClaim :=
    atomClaim context .noiseReadout .circuitNoiseReadoutCalculation
      (by rfl) noise
  have relationClaim :=
    atomClaim context .classicalCalculation .classicalRelationCalculation
      (by rfl) relation
  have stepsSound :
      argument.StepsSound context.interpretAtom classicalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePureResistance, .stateLinearDissipation,
        .stateVoltageFluctuation, .stateLineSetup,
        .supplyModeCalculation, .supplyResistanceReadout,
        .supplyNoiseReadout, .supplyClassicalCalculation,
        .retainEquationOneFormula, .deriveClassicalResult,
        .realizeSharedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePureResistance
        .pureResistance (by decide) pureResistanceClaim
    · exact certifyPremiseFreeStep context .stateLinearDissipation
        .linearDissipation (by decide) linearClaim
    · exact certifyPremiseFreeStep context .stateVoltageFluctuation
        .voltageFluctuation (by decide) fluctuationClaim
    · exact certifyPremiseFreeStep context .stateLineSetup
        .lineSetup (by decide) lineClaim
    · exact certifyPremiseFreeStep context .supplyModeCalculation
        .modeCalculation (by decide) modesClaim
    · exact certifyPremiseFreeStep context .supplyResistanceReadout
        .resistanceReadout (by decide) resistanceClaim
    · exact certifyPremiseFreeStep context .supplyNoiseReadout
        .noiseReadout (by decide) noiseClaim
    · exact certifyPremiseFreeStep context .supplyClassicalCalculation
        .classicalCalculation (by decide) relationClaim
    · apply certifyPremiseAwareStep context .retainEquationOneFormula
        [.frequencyResult, .lineSetup, .modeCalculation,
          .classicalCalculation]
        .equationOneFormula (by decide)
      intro premises
      have selectedEquilibrium :=
        atomOfPremise context
          [.frequencyResult, .lineSetup, .modeCalculation,
            .classicalCalculation]
          premises .frequencyResult .frequencyLocalEquilibrium
            (by simp) (by rfl)
      have selectedLine :=
        atomOfPremise context
          [.frequencyResult, .lineSetup, .modeCalculation,
            .classicalCalculation]
          premises .lineSetup .matchedLineSetup (by simp) (by rfl)
      have selectedModes :=
        atomOfPremise context
          [.frequencyResult, .lineSetup, .modeCalculation,
            .classicalCalculation]
          premises .modeCalculation .modeCountingCalculation
            (by simp) (by rfl)
      have selectedRelation :=
        atomOfPremise context
          [.frequencyResult, .lineSetup, .modeCalculation,
            .classicalCalculation]
          premises .classicalCalculation .classicalRelationCalculation
            (by simp) (by rfl)
      exact atomClaim context .equationOneFormula
        .printedEquationOneClassicalVoltageNoiseFormula (by rfl)
          (context.framework
            |>.classical_relation_calculation_retains_printed_equation_one
              selectedEquilibrium selectedLine selectedModes
                selectedRelation)
    · apply certifyPremiseAwareStep context .deriveClassicalResult
        [.pureResistance, .linearDissipation,
          .voltageFluctuation, .frequencyResult, .lineSetup,
          .modeCalculation, .resistanceReadout, .noiseReadout,
          .classicalCalculation, .equationOneFormula]
        .classicalResult (by decide)
      intro premises
      have selectedPure :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation, .equationOneFormula]
          premises .pureResistance .pureResistance (by simp) (by rfl)
      have selectedLinear :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation, .equationOneFormula]
          premises .linearDissipation .linearDissipation
            (by simp) (by rfl)
      have selectedFluctuation :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation, .equationOneFormula]
          premises .voltageFluctuation .thermalVoltageFluctuation
            (by simp) (by rfl)
      have selectedEquilibrium :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation, .equationOneFormula]
          premises .frequencyResult .frequencyLocalEquilibrium
            (by simp) (by rfl)
      have selectedLine :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation, .equationOneFormula]
          premises .lineSetup .matchedLineSetup (by simp) (by rfl)
      have selectedModes :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation, .equationOneFormula]
          premises .modeCalculation .modeCountingCalculation
            (by simp) (by rfl)
      have selectedResistance :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation, .equationOneFormula]
          premises .resistanceReadout .resistanceReadoutCalculation
            (by simp) (by rfl)
      have selectedNoise :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation, .equationOneFormula]
          premises .noiseReadout .circuitNoiseReadoutCalculation
            (by simp) (by rfl)
      have selectedRelation :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation, .equationOneFormula]
          premises .classicalCalculation .classicalRelationCalculation
            (by simp) (by rfl)
      have selectedFormula :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation, .equationOneFormula]
          premises .equationOneFormula
            .printedEquationOneClassicalVoltageNoiseFormula
              (by simp) (by rfl)
      exact atomClaim context .classicalResult .classicalVoltageNoiseLaw
        (by rfl)
          (context.framework
            |>.transmission_line_modes_establish_classical_voltage_noise
              selectedPure selectedLinear selectedFluctuation
                selectedEquilibrium selectedLine selectedModes
                  selectedResistance selectedNoise selectedRelation
                    selectedFormula)
    · apply certifyPremiseAwareStep context .realizeSharedResult
        [.pureResistance, .linearDissipation,
          .voltageFluctuation, .frequencyResult, .lineSetup,
          .modeCalculation, .resistanceReadout, .noiseReadout,
          .classicalCalculation]
        .sharedResult (by decide)
      intro premises
      have selectedPure :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation]
          premises .pureResistance .pureResistance (by simp) (by rfl)
      have selectedLinear :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation]
          premises .linearDissipation .linearDissipation
            (by simp) (by rfl)
      have selectedFluctuation :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation]
          premises .voltageFluctuation .thermalVoltageFluctuation
            (by simp) (by rfl)
      have selectedEquilibrium :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation]
          premises .frequencyResult .frequencyLocalEquilibrium
            (by simp) (by rfl)
      have selectedLine :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation]
          premises .lineSetup .matchedLineSetup (by simp) (by rfl)
      have selectedModes :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation]
          premises .modeCalculation .modeCountingCalculation
            (by simp) (by rfl)
      have selectedResistance :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation]
          premises .resistanceReadout .resistanceReadoutCalculation
            (by simp) (by rfl)
      have selectedNoise :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation]
          premises .noiseReadout .circuitNoiseReadoutCalculation
            (by simp) (by rfl)
      have selectedRelation :=
        atomOfPremise context
          [.pureResistance, .linearDissipation,
            .voltageFluctuation, .frequencyResult, .lineSetup,
            .modeCalculation, .resistanceReadout, .noiseReadout,
            .classicalCalculation]
          premises .classicalCalculation .classicalRelationCalculation
            (by simp) (by rfl)
      exact atomClaim context .sharedResult .sharedNoiseDissipation
        (by rfl)
          (context.framework
            |>.nyquist_classical_law_realizes_shared_noise_dissipation
              selectedPure selectedLinear selectedFluctuation
                selectedEquilibrium selectedLine selectedModes
                  selectedResistance selectedNoise selectedRelation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds classicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.frequencyBalance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact frequencyCertificate
  exact certifyRoute context .classicalVoltageNoise classicalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem general_impedance_route_is_semantically_realized
    (context : SemanticContext T)
    (frequencyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .frequencyBalance)
    (classicalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .classicalVoltageNoise)
    (network :
      context.framework.equilibriumImpedanceNetworkAt
        context.framework.selectedNetwork context.framework.selectedTemperature
          context.framework.equilibriumRegime)
    (calculation : context.framework.GeneralImpedanceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalImpedance := by
  have networkClaim :=
    atomClaim context .networkSetup .equilibriumNetworkSetup
      (by rfl) network
  have calculationClaim :=
    atomClaim context .networkCalculation .generalImpedanceCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom networkRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNetworkSetup, .supplyNetworkCalculation,
        .deriveNetworkResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNetworkSetup
        .networkSetup (by decide) networkClaim
    · exact certifyPremiseFreeStep context .supplyNetworkCalculation
        .networkCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveNetworkResult
        [.classicalResult, .networkSetup, .networkCalculation]
        .networkResult (by decide)
      intro premises
      have selectedClassical :=
        atomOfPremise context
          [.classicalResult, .networkSetup, .networkCalculation]
          premises .classicalResult .classicalVoltageNoiseLaw
            (by simp) (by rfl)
      have selectedNetwork :=
        atomOfPremise context
          [.classicalResult, .networkSetup, .networkCalculation]
          premises .networkSetup .equilibriumNetworkSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.classicalResult, .networkSetup, .networkCalculation]
          premises .networkCalculation .generalImpedanceCalculation
            (by simp) (by rfl)
      exact atomClaim context .networkResult
        .generalImpedanceAndCurrentResult (by rfl)
          (context.framework
            |>.the_selected_network_and_finite_current_readout_derive_equations_four_five_and_six
              selectedClassical selectedNetwork selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds networkRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.classicalVoltageNoise, .frequencyBalance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact classicalCertificate
    · exact frequencyCertificate
  exact certifyRoute context .generalImpedance networkRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem carrier_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (assessment : context.framework.CarrierScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .carrierScope := by
  have assessmentClaim :=
    atomClaim context .carrierAssessment .carrierScopeAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom carrierRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCarrierAssessment, .deriveCarrierResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateCarrierAssessment
        .carrierAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveCarrierResult
        [.carrierAssessment] .carrierResult (by decide)
      intro premises
      have selectedAssessment :=
        atomOfPremise context [.carrierAssessment] premises
          .carrierAssessment .carrierScopeAssessment
            (by simp) (by rfl)
      exact atomClaim context .carrierResult .carrierScopeResult
        (by rfl)
          (context.framework
            |>.microscopic_carrier_data_enter_only_through_resistance
              selectedAssessment)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds carrierRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .carrierScope carrierRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem gas_receiver_analogy_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.GasReceiverAnalogySetup)
    (equilibrium : context.framework.GasReceiverEquilibriumCalculation)
    (alternative : context.framework.KineticTheoryAlternativeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gasReceiverAnalogy := by
  have setupClaim :=
    atomClaim context .gasReceiverSetup .gasReceiverAnalogySetup
      (by rfl) setup
  have equilibriumClaim :=
    atomClaim context .gasReceiverEquilibrium
      .gasReceiverEquilibriumCalculation (by rfl) equilibrium
  have alternativeClaim :=
    atomClaim context .kineticTheoryAssessment
      .kineticTheoryAlternativeAssessment (by rfl) alternative
  have stepsSound :
      argument.StepsSound context.interpretAtom gasReceiverRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGasReceiverSetup, .supplyGasReceiverEquilibrium,
        .stateKineticTheoryAssessment, .deriveGasReceiverResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGasReceiverSetup
        .gasReceiverSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplyGasReceiverEquilibrium .gasReceiverEquilibrium
          (by decide) equilibriumClaim
    · exact certifyPremiseFreeStep context
        .stateKineticTheoryAssessment .kineticTheoryAssessment
          (by decide) alternativeClaim
    · apply certifyPremiseAwareStep context .deriveGasReceiverResult
        [.gasReceiverSetup, .gasReceiverEquilibrium,
          .kineticTheoryAssessment]
        .gasReceiverResult (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.gasReceiverSetup, .gasReceiverEquilibrium,
            .kineticTheoryAssessment]
          premises .gasReceiverSetup .gasReceiverAnalogySetup
            (by simp) (by rfl)
      have selectedEquilibrium :=
        atomOfPremise context
          [.gasReceiverSetup, .gasReceiverEquilibrium,
            .kineticTheoryAssessment]
          premises .gasReceiverEquilibrium
            .gasReceiverEquilibriumCalculation (by simp) (by rfl)
      have selectedAlternative :=
        atomOfPremise context
          [.gasReceiverSetup, .gasReceiverEquilibrium,
            .kineticTheoryAssessment]
          premises .kineticTheoryAssessment
            .kineticTheoryAlternativeAssessment (by simp) (by rfl)
      exact atomClaim context .gasReceiverResult
        .qualifiedGasReceiverAnalogy (by rfl)
          (context.framework
            |>.gas_receiver_equilibrium_and_scope_retain_qualified_kinetic_theory_analogy
              selectedSetup selectedEquilibrium selectedAlternative)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gasReceiverRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .gasReceiverAnalogy gasReceiverRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem planck_replacement_route_is_semantically_realized
    (context : SemanticContext T)
    (frequencyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .frequencyBalance)
    (classicalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .classicalVoltageNoise)
    (calculation : context.framework.PlanckReplacementCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .planckReplacement := by
  have calculationClaim :=
    atomClaim context .planckCalculation .planckReplacementCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom planckRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyPlanckCalculation, .retainEquationsSevenAndEightFormula,
        .derivePlanckResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyPlanckCalculation
        .planckCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .retainEquationsSevenAndEightFormula
        [.classicalResult, .planckCalculation]
        .equationsSevenAndEightFormula (by decide)
      intro premises
      have selectedClassical :=
        atomOfPremise context
          [.classicalResult, .planckCalculation]
          premises .classicalResult .classicalVoltageNoiseLaw
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.classicalResult, .planckCalculation]
          premises .planckCalculation .planckReplacementCalculation
            (by simp) (by rfl)
      exact atomClaim context .equationsSevenAndEightFormula
        .printedEquationsSevenAndEightPlanckNoiseFormula (by rfl)
          (context.framework
            |>.planck_calculation_retains_printed_equations_seven_and_eight
              selectedClassical selectedCalculation)
    · apply certifyPremiseAwareStep context .derivePlanckResult
        [.classicalResult, .equationsSevenAndEightFormula,
          .planckCalculation]
        .planckResult (by decide)
      intro premises
      have selectedClassical :=
        atomOfPremise context
          [.classicalResult, .equationsSevenAndEightFormula,
            .planckCalculation]
          premises .classicalResult .classicalVoltageNoiseLaw
            (by simp) (by rfl)
      have selectedFormula :=
        atomOfPremise context
          [.classicalResult, .equationsSevenAndEightFormula,
            .planckCalculation]
          premises .equationsSevenAndEightFormula
            .printedEquationsSevenAndEightPlanckNoiseFormula
              (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.classicalResult, .equationsSevenAndEightFormula,
            .planckCalculation]
          premises .planckCalculation .planckReplacementCalculation
            (by simp) (by rfl)
      exact atomClaim context .planckResult .planckReplacementResult
        (by rfl)
          (context.framework
            |>.planck_replacement_retains_nyquists_experimental_qualification
              selectedClassical selectedFormula selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds planckRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.classicalVoltageNoise, .frequencyBalance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact classicalCertificate
    · exact frequencyCertificate
  exact certifyRoute context .planckReplacement planckRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (temperatureSetup : context.framework.EqualTemperatureExchangeSetup)
    (frequencyCalculation : context.framework.FrequencyBalanceCalculation)
    (pureResistance :
      context.framework.pureResistanceAt
        context.framework.conductorI context.framework.equilibriumRegime)
    (linear :
      context.framework.linearDissipativeAt
        context.framework.conductorI context.framework.equilibriumRegime)
    (fluctuation :
      context.framework.thermalVoltageFluctuationsAt
        context.framework.conductorI context.framework.equilibriumRegime)
    (line : context.framework.MatchedTransmissionLineSetup)
    (modes : context.framework.ModeCountingCalculation)
    (resistance : context.framework.ResistanceReadoutCalculation)
    (noise : context.framework.CircuitNoiseReadoutCalculation)
    (relation : context.framework.ClassicalNoiseRelationCalculation)
    (networkSetup :
      context.framework.equilibriumImpedanceNetworkAt
        context.framework.selectedNetwork context.framework.selectedTemperature
          context.framework.equilibriumRegime)
    (networkCalculation : context.framework.GeneralImpedanceCalculation)
    (carrierAssessment : context.framework.CarrierScopeAssessment)
    (gasSetup : context.framework.GasReceiverAnalogySetup)
    (gasEquilibrium : context.framework.GasReceiverEquilibriumCalculation)
    (kineticTheory : context.framework.KineticTheoryAlternativeAssessment)
    (planckCalculation : context.framework.PlanckReplacementCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have frequency :=
    context.frequency_balance_route_is_semantically_realized
      temperatureSetup frequencyCalculation
  have classical :=
    context.classical_voltage_noise_route_is_semantically_realized
      frequency pureResistance linear fluctuation line modes resistance
        noise relation
  have network :=
    context.general_impedance_route_is_semantically_realized
      frequency classical networkSetup networkCalculation
  have carrier :=
    context.carrier_scope_route_is_semantically_realized carrierAssessment
  have gasReceiver :=
    context.gas_receiver_analogy_route_is_semantically_realized
      gasSetup gasEquilibrium kineticTheory
  have planck :=
    context.planck_replacement_route_is_semantically_realized
      frequency classical planckCalculation
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.frequencyBalance, .classicalVoltageNoise, .generalImpedance,
      .carrierScope, .gasReceiverAnalogy, .planckReplacement]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact frequency
  · exact classical
  · exact network
  · exact carrier
  · exact gasReceiver
  · exact planck

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Nyquist1928
