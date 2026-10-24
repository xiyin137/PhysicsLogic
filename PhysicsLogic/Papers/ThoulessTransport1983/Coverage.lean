import PhysicsLogic.Papers.ThoulessTransport1983
import PhysicsLogic.Papers.ThoulessTransport1983.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Thouless 1983

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ThoulessTransport1983

open PhysicsLogic.Logic

structure SemanticContext (T : ThoulessTypes) where
  framework : ParticleTransportFramework T

namespace SemanticContext

variable {T : ThoulessTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .infiniteFilledBandSetup => context.framework.InfiniteFilledBandSetup
  | .adiabaticCurrentFormulaCalculation =>
      context.framework.AdiabaticCurrentFormulaCalculation
  | .printedFilledBandCurrentFormulaTwoSeven =>
      context.framework.PrintedFilledBandCurrentFormulaTwoSeven
  | .adiabaticCurrentFormulaResult =>
      context.framework.EstablishedAdiabaticCurrentFormulas
  | .finiteTorusWeakPotentialExample =>
      context.framework.movingWeakPotentialCounterexampleCalculatedAt
        context.framework.selectedPotential context.framework.finiteTorusSystem
          context.framework.finiteTorusRegime
  | .finiteTorusNonquantizationCalculation =>
      context.framework.FiniteTorusNonquantizationCalculation
  | .finiteTorusNonquantizationResult =>
      context.framework.EstablishedFiniteTorusNonquantization
  | .bandGapAdiabaticFollowingCalculation =>
      context.framework.BandGapAdiabaticFollowingCalculation
  | .filledBandIntegratedTransportCalculation =>
      context.framework.FilledBandIntegratedTransportCalculation
  | .chernIntegerIndexCalculation =>
      context.framework.ChernIntegerIndexCalculation
  | .particleIndexCorrespondenceCalculation =>
      context.framework.ParticleIndexCorrespondenceCalculation
  | .quantizedParticleTransport =>
      context.framework.toAdiabaticCycleTransportContext
        |>.EstablishedQuantizedAdiabaticCycleTransportAt
          context.framework.sharedTransportModel
  | .blochSubstitutionCalculation =>
      context.framework.BlochSubstitutionCalculation
  | .transportIntegralCalculation =>
      context.framework.TransportIntegralCalculation
  | .printedFilledBandTransportFormulaFourFive =>
      context.framework.PrintedFilledBandTransportFormulaFourFive
  | .topologicalIndexInterpretationCalculation =>
      context.framework.TopologicalIndexInterpretationCalculation
  | .blochAndChernCalculation =>
      context.framework.blochDerivativeSubstitutionCalculatedAt
          context.framework.periodicPotentialFamily
            context.framework.filledBandSector
              context.framework.infinitePeriodicRegime ∧
        context.framework.twoParameterTransportIntegralCalculatedAt
            context.framework.periodicPotentialFamily
              context.framework.filledBandSector context.framework.onePeriodCycle
                context.framework.integratedParticleTransport
                  context.framework.infinitePeriodicRegime ∧
          context.framework.firstChernClassInterpretsIndexAt
            context.framework.periodicPotentialFamily
              context.framework.filledBandSector context.framework.onePeriodCycle
                context.framework.transportIndex
                  context.framework.infinitePeriodicRegime
  | .singularityAndNodeFluxCalculation =>
      context.framework.singularitySumCalculatesSameIndexAt
          context.framework.periodicPotentialFamily
            context.framework.filledBandSector context.framework.onePeriodCycle
              context.framework.transportIndex
                context.framework.infinitePeriodicRegime ∧
        context.framework.energyContourContinuationCalculatedAt
            context.framework.periodicPotentialFamily
              context.framework.selectedFermiEnergy
                context.framework.infinitePeriodicRegime ∧
          context.framework.transportedParticlesEqualNetNodeFluxAt
            context.framework.integratedParticleTransport
              context.framework.selectedFermiEnergy
                context.framework.infinitePeriodicRegime
  | .topologicalInterpretation =>
      context.framework.EstablishedTopologicalInterpretation
  | .competingPeriodSetup =>
      context.framework.CompetingPeriodSetup
  | .phaseShiftIntegerCalculation =>
      context.framework.PhaseShiftIntegerCalculation
  | .commensurateTranslationCalculation =>
      context.framework.CommensurateTranslationCalculation
  | .gapClosureQualification =>
      context.framework.GapClosureQualificationAssessment
  | .singleCrossingHalfIntegerQualification =>
      context.framework.SingleCrossingHalfIntegerAssessment
  | .incommensurateContinuityExpectation =>
      context.framework.IncommensurateContinuityExpectationAssessment
  | .competingPeriodClassification =>
      context.framework.CompetingPeriodGapClassification
  | .typeASolitonScope =>
      context.framework.TypeASolitonScope
  | .typeBSolitonSetup =>
      context.framework.TypeBSolitonSetup
  | .solitonTranslationCalculations =>
      context.framework.SolitonTranslationCalculation
  | .prangeChargeCalculation =>
      context.framework.PrangeChargeCalculationContract
  | .solitonChargeResult => context.framework.SolitonChargeCalculation
  | .completePaperResult => context.framework.CompletePaperResult

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

/-- The Section V source atom retains an inhabited gap open at every phase. -/
theorem competing_period_atom_retains_inhabited_all_phase_gap
    (context : SemanticContext T)
    (classification :
      context.interpretAtom .competingPeriodClassification) :
    (∃ phase,
      context.framework.phaseBelongsToParameterSpaceAt
        phase context.framework.phaseParameterSpace
          context.framework.competingPeriodRegime) ∧
      ∀ phase,
        context.framework.phaseBelongsToParameterSpaceAt
            phase context.framework.phaseParameterSpace
              context.framework.competingPeriodRegime →
          context.framework.gapLowerEnergyValueAt
              context.framework.selectedBandGap
                context.framework.competingPotentialFamily phase
                  context.framework.competingPeriodRegime <
            context.framework.fermiEnergyAtPhaseValueAt
              context.framework.selectedFermiEnergy
                context.framework.competingPotentialFamily phase
                  context.framework.competingPeriodRegime ∧
            context.framework.fermiEnergyAtPhaseValueAt
                context.framework.selectedFermiEnergy
                  context.framework.competingPotentialFamily phase
                    context.framework.competingPeriodRegime <
              context.framework.gapUpperEnergyValueAt
                context.framework.selectedBandGap
                  context.framework.competingPotentialFamily phase
                    context.framework.competingPeriodRegime :=
  context.framework
    |>.competing_period_classification_retains_inhabited_all_phase_gap
      classification

/-- The selected adiabatic component has one integer throughout that phase family. -/
theorem competing_period_atom_retains_phase_independent_transport_index
    (context : SemanticContext T)
    (classification :
      context.interpretAtom .competingPeriodClassification) :
    ∃ component,
      component ∈ context.framework.selectedCommensurateComponents ∧
        context.framework.componentTransportIndexValueAt
            context.framework.competingPotentialFamily component
              context.framework.competingPeriodRegime =
          context.framework.transportIndex ∧
          ∀ phase,
            context.framework.phaseBelongsToParameterSpaceAt
                phase context.framework.phaseParameterSpace
                  context.framework.competingPeriodRegime →
              context.framework.phaseDependentComponentTransportIndexValueAt
                  context.framework.competingPotentialFamily component phase
                    context.framework.competingPeriodRegime =
                context.framework.transportIndex :=
  context.framework
    |>.competing_period_classification_retains_phase_independent_index
      classification

/-- Equation (5.3) is an actual integer sum, not a named translation label. -/
theorem competing_period_atom_retains_printed_equation_five_three
    (context : SemanticContext T)
    (classification :
      context.interpretAtom .competingPeriodClassification) :
    0 < context.framework.particleCountInCommonPeriodValueAt
        context.framework.competingPotentialFamily
          context.framework.competingPeriodRegime ∧
      context.framework.commensurateTransportIndexSumAt
          context.framework.competingPotentialFamily
            context.framework.competingPeriodRegime =
        context.framework.particleCountInCommonPeriodValueAt
          context.framework.competingPotentialFamily
            context.framework.competingPeriodRegime := by
  have equation :=
    context.framework
      |>.competing_period_classification_retains_printed_equation_five_three
        classification
  exact equation.2.2.2

/-- The final paper atom cannot discard the all-phase gap or equation (5.3). -/
theorem complete_result_atom_retains_all_phase_gap_and_commensurate_relation
    (context : SemanticContext T)
    (complete : context.interpretAtom .completePaperResult) :
    (∃ phase,
      context.framework.phaseBelongsToParameterSpaceAt
        phase context.framework.phaseParameterSpace
          context.framework.competingPeriodRegime) ∧
      (∀ phase,
        context.framework.phaseBelongsToParameterSpaceAt
            phase context.framework.phaseParameterSpace
              context.framework.competingPeriodRegime →
          context.framework.gapLowerEnergyValueAt
              context.framework.selectedBandGap
                context.framework.competingPotentialFamily phase
                  context.framework.competingPeriodRegime <
            context.framework.gapUpperEnergyValueAt
              context.framework.selectedBandGap
                context.framework.competingPotentialFamily phase
                  context.framework.competingPeriodRegime) ∧
        context.framework.commensurateTransportIndexSumAt
            context.framework.competingPotentialFamily
              context.framework.competingPeriodRegime =
          context.framework.particleCountInCommonPeriodValueAt
            context.framework.competingPotentialFamily
              context.framework.competingPeriodRegime :=
  context.framework
    |>.complete_result_retains_all_phase_gap_and_commensurate_relation complete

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
      argument.ClaimsHold context.interpretAtom premises →
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyIndependentRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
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
    routedArgument.RouteSemanticallyCertified context.interpretAtom id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom id route lookup
  · rw [routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
      route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputs

private theorem certifyDependentRoute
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

theorem adiabatic_current_formula_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.InfiniteFilledBandSetup)
    (calculation : context.framework.AdiabaticCurrentFormulaCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .adiabaticCurrentFormulas := by
  have setupClaim := atomClaim context .infiniteSetup .infiniteFilledBandSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .currentCalculation
    .adiabaticCurrentFormulaCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom currentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInfiniteSetup, .calculateAdiabaticCurrents,
        .retainPrintedCurrentFormula, .deriveCurrentResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateInfiniteSetup
        .infiniteSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateAdiabaticCurrents
        .currentCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainPrintedCurrentFormula
        [.infiniteSetup, .currentCalculation] .currentFormula
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.infiniteSetup, .currentCalculation]
          premises .infiniteSetup .infiniteFilledBandSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.infiniteSetup, .currentCalculation]
          premises .currentCalculation .adiabaticCurrentFormulaCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .currentFormula
          .printedFilledBandCurrentFormulaTwoSeven (by rfl)
          (context.framework
            |>.adiabatic_current_calculation_retains_printed_equation_two_seven
              setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveCurrentResult
        [.infiniteSetup, .currentCalculation, .currentFormula]
          .currentResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.infiniteSetup, .currentCalculation, .currentFormula]
          premises .infiniteSetup .infiniteFilledBandSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.infiniteSetup, .currentCalculation, .currentFormula]
          premises .currentCalculation .adiabaticCurrentFormulaCalculation
            (by simp) (by rfl)
      have formulaFromPremises :=
        atomOfPremise context
          [.infiniteSetup, .currentCalculation, .currentFormula]
          premises .currentFormula
            .printedFilledBandCurrentFormulaTwoSeven
              (by simp) (by rfl)
      exact
        atomClaim context .currentResult .adiabaticCurrentFormulaResult
          (by rfl)
          (context.framework
            |>.periodic_potential_setup_establishes_adiabatic_current_formulas
              setupFromPremises calculationFromPremises
                formulaFromPremises)
  exact certifyIndependentRoute context .adiabaticCurrentFormulas currentRoute
    (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem finite_torus_transfer_route_is_semantically_realized
    (context : SemanticContext T)
    (counterexampleCalculation :
      context.framework.movingWeakPotentialCounterexampleCalculatedAt
        context.framework.selectedPotential context.framework.finiteTorusSystem
          context.framework.finiteTorusRegime)
    (calculation : context.framework.FiniteTorusNonquantizationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteTorusTransfer := by
  have exampleClaim := atomClaim context .torusExample
    .finiteTorusWeakPotentialExample (by rfl) counterexampleCalculation
  have calculationClaim := atomClaim context .torusCalculation
    .finiteTorusNonquantizationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom torusRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTorusExample, .calculateTorusTransfer, .deriveTorusResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTorusExample
        .torusExample
        (by decide) exampleClaim
    · exact certifyPremiseFreeStep context .calculateTorusTransfer
        .torusCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveTorusResult
        [.torusExample, .torusCalculation] .torusResult
          (by decide)
      intro premises
      have exampleFromPremises :=
        atomOfPremise context [.torusExample, .torusCalculation]
          premises .torusExample .finiteTorusWeakPotentialExample
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.torusExample, .torusCalculation]
          premises .torusCalculation .finiteTorusNonquantizationCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .torusResult .finiteTorusNonquantizationResult
          (by rfl)
          (context.framework
            |>.explicit_torus_example_excludes_general_finite_torus_quantization
              exampleFromPremises calculationFromPremises)
  exact certifyIndependentRoute context .finiteTorusTransfer torusRoute
    (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem infinite_filled_band_quantization_route_is_semantically_realized
    (context : SemanticContext T)
    (currentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adiabaticCurrentFormulas)
    (following : context.framework.BandGapAdiabaticFollowingCalculation)
    (transport : context.framework.FilledBandIntegratedTransportCalculation)
    (index : context.framework.ChernIntegerIndexCalculation)
    (correspondence : context.framework.ParticleIndexCorrespondenceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteFilledBandQuantization := by
  have followingClaim := atomClaim context .followingCalculation
    .bandGapAdiabaticFollowingCalculation (by rfl) following
  have transportClaim := atomClaim context .transportCalculation
    .filledBandIntegratedTransportCalculation (by rfl) transport
  have indexClaim := atomClaim context .indexCalculation
    .chernIntegerIndexCalculation (by rfl) index
  have correspondenceClaim := atomClaim context .correspondenceCalculation
    .particleIndexCorrespondenceCalculation (by rfl) correspondence
  have stepsSound :
      argument.StepsSound context.interpretAtom infiniteRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateBandFollowing, .calculateFilledBandTransport,
        .calculateChernIndex, .calculateParticleCorrespondence,
        .deriveQuantizedTransport]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateBandFollowing
        .followingCalculation (by decide) followingClaim
    · exact certifyPremiseFreeStep context .calculateFilledBandTransport
        .transportCalculation
          (by decide) transportClaim
    · exact certifyPremiseFreeStep context .calculateChernIndex
        .indexCalculation
          (by decide) indexClaim
    · exact certifyPremiseFreeStep context
        .calculateParticleCorrespondence
          .correspondenceCalculation (by decide) correspondenceClaim
    · apply certifyPremiseAwareStep context .deriveQuantizedTransport
        [.infiniteSetup, .followingCalculation, .transportCalculation,
          .indexCalculation, .correspondenceCalculation]
          .quantizedTransport (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.infiniteSetup, .followingCalculation, .transportCalculation,
            .indexCalculation, .correspondenceCalculation]
          premises .infiniteSetup .infiniteFilledBandSetup
            (by simp) (by rfl)
      have followingFromPremises :=
        atomOfPremise context
          [.infiniteSetup, .followingCalculation, .transportCalculation,
            .indexCalculation, .correspondenceCalculation]
          premises .followingCalculation
            .bandGapAdiabaticFollowingCalculation
              (by simp) (by rfl)
      have transportFromPremises :=
        atomOfPremise context
          [.infiniteSetup, .followingCalculation, .transportCalculation,
            .indexCalculation, .correspondenceCalculation]
          premises .transportCalculation
            .filledBandIntegratedTransportCalculation
              (by simp) (by rfl)
      have indexFromPremises :=
        atomOfPremise context
          [.infiniteSetup, .followingCalculation, .transportCalculation,
            .indexCalculation, .correspondenceCalculation]
          premises .indexCalculation .chernIntegerIndexCalculation
            (by simp) (by rfl)
      have correspondenceFromPremises :=
        atomOfPremise context
          [.infiniteSetup, .followingCalculation, .transportCalculation,
            .indexCalculation, .correspondenceCalculation]
          premises .correspondenceCalculation
            .particleIndexCorrespondenceCalculation
              (by simp) (by rfl)
      exact
        atomClaim context .quantizedTransport .quantizedParticleTransport
          (by rfl)
          (context.framework
            |>.infinite_filled_band_cycle_establishes_quantized_particle_transport
              setupFromPremises followingFromPremises
                transportFromPremises indexFromPremises
                  correspondenceFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds infiniteRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.adiabaticCurrentFormulas]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact currentCertificate
  exact certifyDependentRoute context .infiniteFilledBandQuantization
    infiniteRoute (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem topological_readings_route_is_semantically_realized
    (context : SemanticContext T)
    (infiniteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .infiniteFilledBandQuantization)
    (currentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adiabaticCurrentFormulas)
    (substitution : context.framework.blochDerivativeSubstitutionCalculatedAt
      context.framework.periodicPotentialFamily
        context.framework.filledBandSector
          context.framework.infinitePeriodicRegime)
    (integral : context.framework.TransportIntegralCalculation)
    (calculation :
      context.framework.TopologicalIndexInterpretationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .topologicalReadings := by
  have substitutionClaim := atomClaim context .blochSubstitution
    .blochSubstitutionCalculation (by rfl) substitution
  have integralClaim := atomClaim context .transportIntegral
    .transportIntegralCalculation (by rfl) integral
  have calculationClaim := atomClaim context .topologyCalculation
    .topologicalIndexInterpretationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom topologyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBlochSubstitution, .stateTransportIntegral,
        .retainPrintedTransportFormula, .supplyTopologicalIndexCalculation,
        .calculateBlochChernReading,
        .calculateNodeFluxReading,
        .deriveTopologyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateBlochSubstitution
        .blochSubstitution (by decide) substitutionClaim
    · exact certifyPremiseFreeStep context .stateTransportIntegral
        .transportIntegral (by decide) integralClaim
    · apply certifyPremiseAwareStep context .retainPrintedTransportFormula
        [.transportIntegral] .transportFormula (by decide)
      intro premises
      have integralFromPremises :=
        atomOfPremise context [.transportIntegral]
          premises .transportIntegral .transportIntegralCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .transportFormula
          .printedFilledBandTransportFormulaFourFive (by rfl)
          (context.framework
            |>.transport_integral_calculation_retains_printed_equation_four_five
              integralFromPremises)
    · exact certifyPremiseFreeStep context
        .supplyTopologicalIndexCalculation .topologyCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .calculateBlochChernReading
        [.quantizedTransport, .blochSubstitution,
          .transportIntegral, .topologyCalculation]
        .chernCalculation (by decide)
      intro premises
      have transportFromPremises :=
        atomOfPremise context
          [.quantizedTransport, .blochSubstitution,
            .transportIntegral, .topologyCalculation]
          premises .quantizedTransport .quantizedParticleTransport
            (by simp) (by rfl)
      have substitutionFromPremises :=
        atomOfPremise context
          [.quantizedTransport, .blochSubstitution,
            .transportIntegral, .topologyCalculation]
          premises .blochSubstitution .blochSubstitutionCalculation
            (by simp) (by rfl)
      have integralFromPremises :=
        atomOfPremise context
          [.quantizedTransport, .blochSubstitution,
            .transportIntegral, .topologyCalculation]
          premises .transportIntegral .transportIntegralCalculation
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.quantizedTransport, .blochSubstitution,
            .transportIntegral, .topologyCalculation]
          premises .topologyCalculation
            .topologicalIndexInterpretationCalculation
              (by simp) (by rfl)
      have result :=
        context.framework
          |>.quantized_transport_and_section_iv_calculations_establish_topological_readings
            transportFromPremises substitutionFromPremises
              integralFromPremises calculationFromPremises
      exact
        atomClaim context .chernCalculation .blochAndChernCalculation
          (by rfl)
          ⟨substitutionFromPremises, integralFromPremises.1, result.1⟩
    · apply certifyPremiseAwareStep context .calculateNodeFluxReading
        [.quantizedTransport, .blochSubstitution,
          .transportIntegral, .topologyCalculation]
        .nodeCalculation (by decide)
      intro premises
      have transportFromPremises :=
        atomOfPremise context
          [.quantizedTransport, .blochSubstitution,
            .transportIntegral, .topologyCalculation]
          premises .quantizedTransport .quantizedParticleTransport
            (by simp) (by rfl)
      have substitutionFromPremises :=
        atomOfPremise context
          [.quantizedTransport, .blochSubstitution,
            .transportIntegral, .topologyCalculation]
          premises .blochSubstitution .blochSubstitutionCalculation
            (by simp) (by rfl)
      have integralFromPremises :=
        atomOfPremise context
          [.quantizedTransport, .blochSubstitution,
            .transportIntegral, .topologyCalculation]
          premises .transportIntegral .transportIntegralCalculation
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.quantizedTransport, .blochSubstitution,
            .transportIntegral, .topologyCalculation]
          premises .topologyCalculation
            .topologicalIndexInterpretationCalculation
              (by simp) (by rfl)
      have result :=
        context.framework
          |>.quantized_transport_and_section_iv_calculations_establish_topological_readings
            transportFromPremises substitutionFromPremises
              integralFromPremises calculationFromPremises
      exact
        atomClaim context .nodeCalculation
          .singularityAndNodeFluxCalculation (by rfl)
          ⟨result.2.1, result.2.2.1, result.2.2.2.1⟩
    · apply certifyPremiseAwareStep context .deriveTopologyResult
        [.chernCalculation, .nodeCalculation, .transportFormula]
          .topologyResult
          (by decide)
      intro premises
      have chernFromPremises :=
        atomOfPremise context
          [.chernCalculation, .nodeCalculation, .transportFormula]
          premises .chernCalculation .blochAndChernCalculation
            (by simp) (by rfl)
      have nodeFromPremises :=
        atomOfPremise context
          [.chernCalculation, .nodeCalculation, .transportFormula]
          premises .nodeCalculation .singularityAndNodeFluxCalculation
            (by simp) (by rfl)
      have formulaFromPremises :=
        atomOfPremise context
          [.chernCalculation, .nodeCalculation, .transportFormula]
          premises .transportFormula
            .printedFilledBandTransportFormulaFourFive
              (by simp) (by rfl)
      exact
        atomClaim context .topologyResult .topologicalInterpretation
          (by rfl)
          ⟨chernFromPremises.2.2, nodeFromPremises.1,
            nodeFromPremises.2.1, nodeFromPremises.2.2,
            formulaFromPremises⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds topologyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.infiniteFilledBandQuantization, .adiabaticCurrentFormulas]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact infiniteCertificate
    · exact currentCertificate
  exact certifyDependentRoute context .topologicalReadings topologyRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem competing_period_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.CompetingPeriodSetup)
    (phaseCalculation : context.framework.PhaseShiftIntegerCalculation)
    (translationCalculation :
      context.framework.CommensurateTranslationCalculation)
    (gapAssessment : context.framework.GapClosureQualificationAssessment)
    (halfAssessment :
      context.framework.SingleCrossingHalfIntegerAssessment)
    (expectationAssessment :
      context.framework.IncommensurateContinuityExpectationAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .competingPeriods := by
  have setupClaim := atomClaim context .competingSetup .competingPeriodSetup
    (by rfl) setup
  have phaseClaim := atomClaim context .phaseInteger
    .phaseShiftIntegerCalculation (by rfl) phaseCalculation
  have translationClaim := atomClaim context .translationRelation
    .commensurateTranslationCalculation (by rfl) translationCalculation
  have closureClaim := atomClaim context .gapClosure .gapClosureQualification
    (by rfl) gapAssessment
  have halfClaim := atomClaim context .halfInteger
    .singleCrossingHalfIntegerQualification (by rfl) halfAssessment
  have expectationClaim := atomClaim context .incommensurateExpectation
    .incommensurateContinuityExpectation (by rfl)
      expectationAssessment
  have stepsSound :
      argument.StepsSound context.interpretAtom competingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCompetingSetup, .calculatePhaseInteger,
        .calculateTranslationRelation, .retainGapClosureQualification,
        .retainHalfIntegerQualification, .stateIncommensurateExpectation,
        .deriveCompetingResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCompetingSetup
        .competingSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculatePhaseInteger
        .phaseInteger (by decide) phaseClaim
    · exact certifyPremiseFreeStep context .calculateTranslationRelation
        .translationRelation
          (by decide) translationClaim
    · exact certifyPremiseFreeStep context .retainGapClosureQualification
        .gapClosure (by decide) closureClaim
    · exact certifyPremiseFreeStep context .retainHalfIntegerQualification
        .halfInteger
          (by decide) halfClaim
    · exact certifyPremiseFreeStep context .stateIncommensurateExpectation
        .incommensurateExpectation
          (by decide) expectationClaim
    · apply certifyPremiseAwareStep context .deriveCompetingResult
        [.competingSetup, .phaseInteger, .translationRelation,
          .gapClosure, .halfInteger, .incommensurateExpectation]
          .competingResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.competingSetup, .phaseInteger, .translationRelation,
            .gapClosure, .halfInteger, .incommensurateExpectation]
          premises .competingSetup .competingPeriodSetup
            (by simp) (by rfl)
      have phaseFromPremises :=
        atomOfPremise context
          [.competingSetup, .phaseInteger, .translationRelation,
            .gapClosure, .halfInteger, .incommensurateExpectation]
          premises .phaseInteger .phaseShiftIntegerCalculation
            (by simp) (by rfl)
      have translationFromPremises :=
        atomOfPremise context
          [.competingSetup, .phaseInteger, .translationRelation,
            .gapClosure, .halfInteger, .incommensurateExpectation]
          premises .translationRelation
            .commensurateTranslationCalculation (by simp) (by rfl)
      have closureFromPremises :=
        atomOfPremise context
          [.competingSetup, .phaseInteger, .translationRelation,
            .gapClosure, .halfInteger, .incommensurateExpectation]
          premises .gapClosure .gapClosureQualification
            (by simp) (by rfl)
      have halfFromPremises :=
        atomOfPremise context
          [.competingSetup, .phaseInteger, .translationRelation,
            .gapClosure, .halfInteger, .incommensurateExpectation]
          premises .halfInteger .singleCrossingHalfIntegerQualification
            (by simp) (by rfl)
      have expectationFromPremises :=
        atomOfPremise context
          [.competingSetup, .phaseInteger, .translationRelation,
            .gapClosure, .halfInteger, .incommensurateExpectation]
          premises .incommensurateExpectation
            .incommensurateContinuityExpectation (by simp) (by rfl)
      exact
        atomClaim context .competingResult .competingPeriodClassification
          (by rfl)
          (context.framework
            |>.competing_period_inputs_establish_gap_classification
              setupFromPremises phaseFromPremises translationFromPremises
                closureFromPremises halfFromPremises
                  expectationFromPremises)
  exact certifyIndependentRoute context .competingPeriods competingRoute
    (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem soliton_charge_route_is_semantically_realized
    (context : SemanticContext T)
    (infiniteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .infiniteFilledBandQuantization)
    (currentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adiabaticCurrentFormulas)
    (typeA : context.framework.TypeASolitonScope)
    (typeB : context.framework.TypeBSolitonSetup)
    (translationCalculation :
      context.framework.SolitonTranslationCalculation)
    (prangeCalculation :
      context.framework.PrangeChargeCalculationContract) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .solitonCharges := by
  have typeAClaim := atomClaim context .typeAScope .typeASolitonScope
    (by rfl) typeA
  have typeBClaim := atomClaim context .typeBSetup .typeBSolitonSetup
    (by rfl) typeB
  have translationsClaim := atomClaim context .solitonTranslations
    .solitonTranslationCalculations
      (by rfl) translationCalculation
  have prangeClaim := atomClaim context .prangeCalculation
    .prangeChargeCalculation (by rfl) prangeCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom solitonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTypeAScope, .stateTypeBSetup, .calculateSolitonTranslations,
        .calculatePrangeRelation, .deriveSolitonResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTypeAScope
        .typeAScope
        (by decide) typeAClaim
    · exact certifyPremiseFreeStep context .stateTypeBSetup
        .typeBSetup
        (by decide) typeBClaim
    · exact certifyPremiseFreeStep context .calculateSolitonTranslations
        .solitonTranslations
          (by decide) translationsClaim
    · exact certifyPremiseFreeStep context .calculatePrangeRelation
        .prangeCalculation
          (by decide) prangeClaim
    · apply certifyPremiseAwareStep context .deriveSolitonResult
        [.quantizedTransport, .typeAScope, .typeBSetup,
          .solitonTranslations, .prangeCalculation]
          .solitonResult (by decide)
      intro premises
      have transportFromPremises :=
        atomOfPremise context
          [.quantizedTransport, .typeAScope, .typeBSetup,
            .solitonTranslations, .prangeCalculation]
          premises .quantizedTransport .quantizedParticleTransport
            (by simp) (by rfl)
      have typeAFromPremises :=
        atomOfPremise context
          [.quantizedTransport, .typeAScope, .typeBSetup,
            .solitonTranslations, .prangeCalculation]
          premises .typeAScope .typeASolitonScope
            (by simp) (by rfl)
      have typeBFromPremises :=
        atomOfPremise context
          [.quantizedTransport, .typeAScope, .typeBSetup,
            .solitonTranslations, .prangeCalculation]
          premises .typeBSetup .typeBSolitonSetup
            (by simp) (by rfl)
      have translationsFromPremises :=
        atomOfPremise context
          [.quantizedTransport, .typeAScope, .typeBSetup,
            .solitonTranslations, .prangeCalculation]
          premises .solitonTranslations .solitonTranslationCalculations
            (by simp) (by rfl)
      have prangeFromPremises :=
        atomOfPremise context
          [.quantizedTransport, .typeAScope, .typeBSetup,
            .solitonTranslations, .prangeCalculation]
          premises .prangeCalculation .prangeChargeCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .solitonResult .solitonChargeResult
          (by rfl)
          (context.framework
            |>.transport_and_soliton_inputs_establish_charge_calculation
              transportFromPremises typeAFromPremises
                typeBFromPremises translationsFromPremises
                  prangeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds solitonRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.infiniteFilledBandQuantization, .adiabaticCurrentFormulas]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact infiniteCertificate
    · exact currentCertificate
  exact certifyDependentRoute context .solitonCharges solitonRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (currentCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .adiabaticCurrentFormulas)
    (torusCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteTorusTransfer)
    (infiniteCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteFilledBandQuantization)
    (topologyCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .topologicalReadings)
    (competingCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .competingPeriods)
    (solitonCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .solitonCharges) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.deriveCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .deriveCompleteResult
      [.currentResult, .torusResult, .quantizedTransport,
        .topologyResult, .competingResult, .solitonResult]
        .completeResult (by decide)
    intro premises
    have currentsFromPremises :=
      atomOfPremise context
        [.currentResult, .torusResult, .quantizedTransport,
          .topologyResult, .competingResult, .solitonResult]
        premises .currentResult .adiabaticCurrentFormulaResult
          (by simp) (by rfl)
    have torusFromPremises :=
      atomOfPremise context
        [.currentResult, .torusResult, .quantizedTransport,
          .topologyResult, .competingResult, .solitonResult]
        premises .torusResult .finiteTorusNonquantizationResult
          (by simp) (by rfl)
    have transportFromPremises :=
      atomOfPremise context
        [.currentResult, .torusResult, .quantizedTransport,
          .topologyResult, .competingResult, .solitonResult]
        premises .quantizedTransport .quantizedParticleTransport
          (by simp) (by rfl)
    have topologyFromPremises :=
      atomOfPremise context
        [.currentResult, .torusResult, .quantizedTransport,
          .topologyResult, .competingResult, .solitonResult]
        premises .topologyResult .topologicalInterpretation
          (by simp) (by rfl)
    have competingFromPremises :=
      atomOfPremise context
        [.currentResult, .torusResult, .quantizedTransport,
          .topologyResult, .competingResult, .solitonResult]
        premises .competingResult .competingPeriodClassification
          (by simp) (by rfl)
    have solitonFromPremises :=
      atomOfPremise context
        [.currentResult, .torusResult, .quantizedTransport,
          .topologyResult, .competingResult, .solitonResult]
        premises .solitonResult .solitonChargeResult
          (by simp) (by rfl)
    exact
      atomClaim context .completeResult .completePaperResult
        (by rfl)
        (context.framework
          |>.independent_routes_establish_complete_thouless_result
            currentsFromPremises torusFromPremises
              transportFromPremises topologyFromPremises
                competingFromPremises solitonFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.adiabaticCurrentFormulas, .finiteTorusTransfer,
        .infiniteFilledBandQuantization, .topologicalReadings,
        .competingPeriods, .solitonCharges]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact currentCertificate
    · exact torusCertificate
    · exact infiniteCertificate
    · exact topologyCertificate
    · exact competingCertificate
    · exact solitonCertificate
  exact certifyDependentRoute context .completePaper completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (current : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .adiabaticCurrentFormulas)
    (torus : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteTorusTransfer)
    (infinite : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteFilledBandQuantization)
    (topology : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .topologicalReadings)
    (competing : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .competingPeriods)
    (soliton : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .solitonCharges)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.ThoulessTransport1983
