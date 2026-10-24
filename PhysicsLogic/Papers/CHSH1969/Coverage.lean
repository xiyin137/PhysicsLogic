import PhysicsLogic.Papers.CHSH1969
import PhysicsLogic.Papers.CHSH1969.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for CHSH 1969

Every source-map atom is interpreted by the paper-local experimental
framework. The dependent route certificates recover the local inequalities,
quantum violation, and apparatus criterion from predecessor certificates.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CHSH1969

open PhysicsLogic.Logic

universe uSetting uHiddenState uModel uExperiment uPartition

structure SemanticContext
    (Setting : Type uSetting)
    (HiddenState : Type uHiddenState)
    (Model : Type uModel)
    (Experiment : Type uExperiment)
    (Partition : Type uPartition) where
  framework :
    ExperimentalFramework
      Setting HiddenState Model Experiment Partition
  model : Model
  a : Setting
  b : Setting
  c : Setting
  bPrime : Setting
  delta : Real
  alpha : Real
  beta : Real
  gamma : Real
  cascade : Cascade

namespace SemanticContext

variable
  {Setting : Type uSetting}
  {HiddenState : Type uHiddenState}
  {Model : Type uModel}
  {Experiment : Type uExperiment}
  {Partition : Type uPartition}

def interpretAtom
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition) :
    Atom → Prop
  | .generalizedSetup =>
      context.framework.GeneralizedBellSetup
        context.model context.framework.proposedExperiment
  | .imperfectReferenceCorrelation =>
      context.framework.ImperfectReferenceCorrelation
        context.model context.bPrime context.b context.delta
  | .generalizedBellCalculation =>
      context.framework.GeneralizedBellCalculation
        context.model context.framework.proposedExperiment
          context.a context.b context.c context.bPrime context.delta
  | .generalizedBellInequalityEq1a =>
      context.framework.SatisfiesGeneralizedBellInequality
        context.model context.a context.b context.c context.bPrime
  | .differenceCorrelationRepresentation =>
      context.framework.DifferenceCorrelationRepresentation
        context.model context.a context.b context.c context.bPrime
          context.alpha context.beta context.gamma
  | .differenceBellInequalityEq1b =>
      context.framework.SatisfiesDifferenceBellInequality
        context.model context.alpha context.beta context.gamma

  | .detectorAndFluxBridge =>
      context.framework.DetectorAndFluxBridge
          context.framework.proposedExperiment ∧
        context.framework.DetectorAndFluxBridge
          context.framework.kocherCommins
  | .positiveNoPolarizerRate =>
      0 < context.framework.noPolarizerRate
          context.framework.proposedExperiment ∧
        0 < context.framework.noPolarizerRate
          context.framework.kocherCommins
  | .countingRateTranslationCalculation =>
      context.framework.CountingRateTranslationCalculation
          context.model context.framework.proposedExperiment ∧
        context.framework.CountingRateTranslationCalculation
          context.model context.framework.kocherCommins
  | .correlationRateIdentity =>
      context.framework.CorrelationRateIdentity
          context.model context.framework.proposedExperiment ∧
        context.framework.CorrelationRateIdentity
          context.model context.framework.kocherCommins
  | .selectedSinglePolarizerRates =>
      context.framework.SelectedSinglePolarizerRates
          context.model context.framework.proposedExperiment
            context.a context.b context.c context.bPrime ∧
        context.framework.SelectedSinglePolarizerRates
          context.model context.framework.kocherCommins
            context.a context.b context.c context.bPrime
  | .countingRateInequalityEq2a =>
      context.framework.SatisfiesCountingRateInequality
          context.framework.proposedExperiment
            context.a context.b context.c context.bPrime ∧
        context.framework.SatisfiesCountingRateInequality
          context.framework.kocherCommins
            context.a context.b context.c context.bPrime
  | .differenceRateRepresentation =>
      context.framework.DifferenceRateRepresentation
          context.framework.proposedExperiment
            context.a context.b context.c context.bPrime
              context.alpha context.beta context.gamma ∧
        context.framework.DifferenceRateRepresentation
          context.framework.kocherCommins
            context.a context.b context.c context.bPrime
              context.alpha context.beta context.gamma
  | .countingRateInequalityEq2b =>
      context.framework.SatisfiesDifferenceCountingRateInequality
          context.framework.proposedExperiment
            context.alpha context.beta context.gamma ∧
        context.framework.SatisfiesDifferenceCountingRateInequality
          context.framework.kocherCommins
            context.alpha context.beta context.gamma

  | .controlledCalibrationDistributionDiffers =>
      ¬context.framework.controlledCalibrationHasPairHiddenDistribution
        context.framework.proposedExperiment
  | .detectorCaveatCalculation =>
      context.framework.DetectorCaveatCalculation
        context.framework.proposedExperiment
  | .detectorBridgeNotIndependentlyEstablished =>
      ¬context.framework.detectorBridgeIndependentlyEstablished
        context.framework.proposedExperiment
  | .pathologicalDetectorResponseRequired =>
      context.framework.pathologicalDetectorResponseRequired
        context.framework.proposedExperiment

  | .wuShaknovSetup =>
      context.framework.WuShaknovSetup
  | .wuShaknovPartitionCalculation =>
      context.framework.WuShaknovPartitionCalculation
  | .noWuShaknovPartitionViolates =>
      ∀ partition,
        context.framework.partitionDefinesBinaryDecision
            context.framework.wuShaknov partition →
          ¬context.framework.partitionViolatesCountingInequality
            context.framework.wuShaknov partition
  | .wuShaknovDataInsufficient =>
      ¬context.framework.dataSufficientToTestInequality
        context.framework.wuShaknov

  | .kocherComminsSetup =>
      context.framework.KocherComminsSetup
  | .kocherComminsAssessmentCalculation =>
      context.framework.KocherComminsAssessmentCalculation
        context.alpha context.beta context.gamma
  | .kocherComminsInequalityApplicable =>
      context.framework.countingInequalityApplicable
        context.framework.kocherCommins
  | .kocherComminsDataInsufficient =>
      ¬context.framework.dataSufficientToTestInequality
        context.framework.kocherCommins

  | .cascadeAvailable =>
      context.framework.electricDipoleCascadeAvailable
        context.framework.proposedExperiment context.cascade
  | .quantumCountingRateFormula =>
      context.framework.quantumCountingRateFormula
        context.framework.proposedExperiment context.cascade
  | .equationThreeQuantumRateFormula =>
      context.framework.EquationThreeQuantumCountingRateFormulaAt
        context.framework.proposedExperiment context.cascade
  | .selectedAnglesOptimal =>
      context.framework.selectedAnglesArePaperOptimum context.cascade
  | .quantumRateCalculation =>
      context.framework.QuantumRateCalculation context.cascade
  | .selectedAnglesUseTwoOrientations =>
      context.framework.selectedAnglesUseOnlyTwoRelativeOrientations
        context.cascade
  | .quantumRatesViolateEq2b =>
      context.framework.quantumRatesViolateCountingInequality
        context.framework.proposedExperiment context.cascade

  | .negligibleMinimumTransmission =>
      context.framework.negligibleMinimumTransmission
        context.framework.proposedExperiment
  | .equalMaximumEfficiencies =>
      context.framework.equalMaximumPolarizerEfficiencies
        context.framework.proposedExperiment
  | .paperDesignCriterionEq4 =>
      context.framework.SatisfiesPaperDesignCriterion
        context.framework.proposedExperiment context.cascade
  | .apparatusDesignCalculation =>
      context.framework.ApparatusDesignCalculation context.cascade
  | .apparatusCriterionSatisfied =>
      context.framework.apparatusCriterionSatisfied
        context.framework.proposedExperiment context.cascade
  | .uncoatedCalciteFeasible =>
      context.framework.feasibleWithUncoatedCalcite
        context.framework.proposedExperiment
  | .coatingImprovesAcceptanceAndRate =>
      context.framework.coatingPermitsLargerAcceptanceAndRate
        context.framework.proposedExperiment

  | .decisiveExperimentCalculation =>
      context.framework.DecisiveExperimentCalculation
        context.cascade context.alpha context.beta context.gamma
  | .experimentDiscriminatesPredictions =>
      context.framework.experimentDiscriminatesPredictions
        context.framework.proposedExperiment context.cascade

def interpretFormula
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition) :
    List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises →
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyRoute
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound :
      argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputsAvailable :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio
        outputsAvailable

theorem generalized_bell_route_is_semantically_realized
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (setup :
      context.framework.GeneralizedBellSetup
        context.model context.framework.proposedExperiment)
    (reference :
      context.framework.ImperfectReferenceCorrelation
        context.model context.bPrime context.b context.delta)
    (calculation :
      context.framework.GeneralizedBellCalculation
        context.model context.framework.proposedExperiment
          context.a context.b context.c context.bPrime context.delta)
    (difference :
      context.framework.DifferenceCorrelationRepresentation
        context.model context.a context.b context.c context.bPrime
          context.alpha context.beta context.gamma) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalizedBell := by
  have setupClaim :=
    atomClaim context .setup .generalizedSetup (by rfl) setup
  have referenceClaim :=
    atomClaim context .imperfectReference .imperfectReferenceCorrelation
      (by rfl) reference
  have calculationClaim :=
    atomClaim context .generalizedCalculation .generalizedBellCalculation
      (by rfl) calculation
  have differenceClaim :=
    atomClaim context .differenceCorrelation
      .differenceCorrelationRepresentation (by rfl) difference
  have stepsSound :
      argument.StepsSound context.interpretAtom
        generalizedBellRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGeneralizedSetup, .stateImperfectReference,
        .stateGeneralizedCalculation, .deriveEquation1a,
        .stateDifferenceCorrelation, .deriveEquation1b]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGeneralizedSetup .setup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateImperfectReference
        .imperfectReference (by decide) referenceClaim
    · exact certifyPremiseFreeStep context .stateGeneralizedCalculation
        .generalizedCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEquation1a
        [.setup, .imperfectReference, .generalizedCalculation]
        .equation1a (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.setup, .imperfectReference, .generalizedCalculation]
          premises .setup .generalizedSetup (by simp) (by rfl)
      have referenceFromPremises := atomOfPremise context
        [.setup, .imperfectReference, .generalizedCalculation]
          premises .imperfectReference .imperfectReferenceCorrelation
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.setup, .imperfectReference, .generalizedCalculation]
          premises .generalizedCalculation .generalizedBellCalculation
            (by simp) (by rfl)
      exact atomClaim context .equation1a
        .generalizedBellInequalityEq1a (by rfl)
        (context.framework
          |>.local_hidden_variables_with_imperfect_correlation_obey_equation_1a
            context.model context.framework.proposedExperiment
              context.a context.b context.c context.bPrime context.delta
                setupFromPremises referenceFromPremises
                  calculationFromPremises)
    · exact certifyPremiseFreeStep context .stateDifferenceCorrelation
        .differenceCorrelation (by decide) differenceClaim
    · apply certifyPremiseAwareStep context .deriveEquation1b
        [.equation1a, .differenceCorrelation] .equation1b (by decide)
      intro premises
      have equation1aFromPremises := atomOfPremise context
        [.equation1a, .differenceCorrelation]
          premises .equation1a .generalizedBellInequalityEq1a
            (by simp) (by rfl)
      have differenceFromPremises := atomOfPremise context
        [.equation1a, .differenceCorrelation]
          premises .differenceCorrelation .differenceCorrelationRepresentation
            (by simp) (by rfl)
      exact atomClaim context .equation1b
        .differenceBellInequalityEq1b (by rfl)
        (context.framework
          |>.difference_dependence_specializes_equation_1a_to_equation_1b
            context.model context.a context.b context.c context.bPrime
              context.alpha context.beta context.gamma
                equation1aFromPremises differenceFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds generalizedBellRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .generalizedBell generalizedBellRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem counting_rate_translation_route_is_semantically_realized
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (generalizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedBell)
    (proposedBridge :
      context.framework.DetectorAndFluxBridge
        context.framework.proposedExperiment)
    (kocherBridge :
      context.framework.DetectorAndFluxBridge
        context.framework.kocherCommins)
    (proposedPositive :
      0 < context.framework.noPolarizerRate
        context.framework.proposedExperiment)
    (kocherPositive :
      0 < context.framework.noPolarizerRate
        context.framework.kocherCommins)
    (proposedCalculation :
      context.framework.CountingRateTranslationCalculation
        context.model context.framework.proposedExperiment)
    (kocherCalculation :
      context.framework.CountingRateTranslationCalculation
        context.model context.framework.kocherCommins)
    (proposedSingles :
      context.framework.SelectedSinglePolarizerRates
        context.model context.framework.proposedExperiment
          context.a context.b context.c context.bPrime)
    (kocherSingles :
      context.framework.SelectedSinglePolarizerRates
        context.model context.framework.kocherCommins
          context.a context.b context.c context.bPrime)
    (proposedDifference :
      context.framework.DifferenceRateRepresentation
        context.framework.proposedExperiment
          context.a context.b context.c context.bPrime
            context.alpha context.beta context.gamma)
    (kocherDifference :
      context.framework.DifferenceRateRepresentation
        context.framework.kocherCommins
          context.a context.b context.c context.bPrime
            context.alpha context.beta context.gamma) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .countingRateTranslation := by
  have bridgeClaim :=
    atomClaim context .detectorBridge .detectorAndFluxBridge
      (by rfl) ⟨proposedBridge, kocherBridge⟩
  have positiveClaim :=
    atomClaim context .positiveReferenceRate .positiveNoPolarizerRate
      (by rfl) ⟨proposedPositive, kocherPositive⟩
  have calculationClaim :=
    atomClaim context .countingCalculation
      .countingRateTranslationCalculation
      (by rfl) ⟨proposedCalculation, kocherCalculation⟩
  have singlesClaim :=
    atomClaim context .selectedSingleRates .selectedSinglePolarizerRates
      (by rfl) ⟨proposedSingles, kocherSingles⟩
  have differenceClaim :=
    atomClaim context .differenceRates .differenceRateRepresentation
      (by rfl) ⟨proposedDifference, kocherDifference⟩
  have stepsSound :
      argument.StepsSound context.interpretAtom
        countingRateTranslationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDetectorBridge, .statePositiveReferenceRate,
        .stateCountingCalculation, .deriveRateIdentity,
        .stateSelectedSingleRates, .deriveEquation2a, .stateDifferenceRates, .deriveEquation2b]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDetectorBridge
        .detectorBridge
        (by decide) bridgeClaim
    · exact certifyPremiseFreeStep context .statePositiveReferenceRate
        .positiveReferenceRate (by decide) positiveClaim
    · exact certifyPremiseFreeStep context .stateCountingCalculation
        .countingCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveRateIdentity
        [.detectorBridge, .positiveReferenceRate,
          .countingCalculation] .rateIdentity (by decide)
      intro premises
      have bridgesFromPremises := atomOfPremise context
        [.detectorBridge, .positiveReferenceRate,
          .countingCalculation]
          premises .detectorBridge .detectorAndFluxBridge
            (by simp) (by rfl)
      have positiveFromPremises := atomOfPremise context
        [.detectorBridge, .positiveReferenceRate,
          .countingCalculation]
          premises .positiveReferenceRate .positiveNoPolarizerRate
            (by simp) (by rfl)
      have calculationsFromPremises := atomOfPremise context
        [.detectorBridge, .positiveReferenceRate,
          .countingCalculation]
          premises .countingCalculation .countingRateTranslationCalculation
            (by simp) (by rfl)
      have proposedResult :=
        context.framework
          |>.detector_bookkeeping_supplies_the_rate_identity
            context.model context.framework.proposedExperiment
                bridgesFromPremises.1
                  positiveFromPremises.1 calculationsFromPremises.1
      have kocherResult :=
        context.framework
          |>.detector_bookkeeping_supplies_the_rate_identity
            context.model context.framework.kocherCommins
                bridgesFromPremises.2
                  positiveFromPremises.2 calculationsFromPremises.2
      exact atomClaim context .rateIdentity .correlationRateIdentity
        (by rfl) ⟨proposedResult, kocherResult⟩
    · exact certifyPremiseFreeStep context .stateSelectedSingleRates
        .selectedSingleRates (by decide) singlesClaim
    · apply certifyPremiseAwareStep context .deriveEquation2a
        [.equation1a, .detectorBridge, .positiveReferenceRate,
          .countingCalculation, .selectedSingleRates] .equation2a (by decide)
      intro premises
      have equation1aFromPremises := atomOfPremise context
        [.equation1a, .detectorBridge, .positiveReferenceRate,
          .countingCalculation, .selectedSingleRates]
          premises .equation1a .generalizedBellInequalityEq1a
            (by simp) (by rfl)
      have bridgesFromPremises := atomOfPremise context
        [.equation1a, .detectorBridge, .positiveReferenceRate,
          .countingCalculation, .selectedSingleRates]
          premises .detectorBridge .detectorAndFluxBridge
            (by simp) (by rfl)
      have positiveFromPremises := atomOfPremise context
        [.equation1a, .detectorBridge, .positiveReferenceRate,
          .countingCalculation, .selectedSingleRates]
          premises .positiveReferenceRate .positiveNoPolarizerRate
            (by simp) (by rfl)
      have calculationsFromPremises := atomOfPremise context
        [.equation1a, .detectorBridge, .positiveReferenceRate,
          .countingCalculation, .selectedSingleRates]
          premises .countingCalculation .countingRateTranslationCalculation
            (by simp) (by rfl)
      have singlesFromPremises := atomOfPremise context
        [.equation1a, .detectorBridge, .positiveReferenceRate,
          .countingCalculation, .selectedSingleRates]
          premises .selectedSingleRates .selectedSinglePolarizerRates
            (by simp) (by rfl)
      have proposedResult :=
        context.framework
          |>.detector_and_flux_assumptions_translate_1a_to_counting_rates
            context.model context.framework.proposedExperiment
              context.a context.b context.c context.bPrime
                equation1aFromPremises bridgesFromPremises.1
                  positiveFromPremises.1 calculationsFromPremises.1 singlesFromPremises.1
      have kocherResult :=
        context.framework
          |>.detector_and_flux_assumptions_translate_1a_to_counting_rates
            context.model context.framework.kocherCommins
              context.a context.b context.c context.bPrime
                equation1aFromPremises bridgesFromPremises.2
                  positiveFromPremises.2 calculationsFromPremises.2 singlesFromPremises.2
      exact atomClaim context .equation2a .countingRateInequalityEq2a
        (by rfl) ⟨proposedResult.2, kocherResult.2⟩
    · exact certifyPremiseFreeStep context .stateDifferenceRates
        .differenceRates
        (by decide) differenceClaim
    · apply certifyPremiseAwareStep context .deriveEquation2b
        [.equation2a, .differenceRates] .equation2b (by decide)
      intro premises
      have equation2aFromPremises := atomOfPremise context
        [.equation2a, .differenceRates]
          premises .equation2a .countingRateInequalityEq2a
            (by simp) (by rfl)
      have differencesFromPremises := atomOfPremise context
        [.equation2a, .differenceRates]
          premises .differenceRates .differenceRateRepresentation
            (by simp) (by rfl)
      have proposedEquation2b :=
        context.framework
          |>.difference_dependence_specializes_equation_2a_to_equation_2b
            context.framework.proposedExperiment
              context.a context.b context.c context.bPrime
                context.alpha context.beta context.gamma
                  equation2aFromPremises.1 differencesFromPremises.1
      have kocherEquation2b :=
        context.framework
          |>.difference_dependence_specializes_equation_2a_to_equation_2b
            context.framework.kocherCommins
              context.a context.b context.c context.bPrime
                context.alpha context.beta context.gamma
                  equation2aFromPremises.2 differencesFromPremises.2
      exact atomClaim context .equation2b .countingRateInequalityEq2b
        (by rfl) ⟨proposedEquation2b, kocherEquation2b⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          countingRateTranslationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.generalizedBell]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact generalizedCertificate
  exact certifyRoute context .countingRateTranslation
    countingRateTranslationRoute (by rfl)
      dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem detector_caveat_route_is_semantically_realized
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (generalizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedBell)
    (countingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .countingRateTranslation)
    (differentDistribution :
      ¬context.framework.controlledCalibrationHasPairHiddenDistribution
        context.framework.proposedExperiment)
    (calculation :
      context.framework.DetectorCaveatCalculation
        context.framework.proposedExperiment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .detectorCaveat := by
  have distributionClaim :=
    atomClaim context .calibrationDistribution
      .controlledCalibrationDistributionDiffers
      (by rfl) differentDistribution
  have calculationClaim :=
    atomClaim context .caveatCalculation .detectorCaveatCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        detectorCaveatRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCalibrationDistribution, .stateCaveatCalculation,
        .deriveBridgeNotEstablished, .derivePathologicalDetector]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCalibrationDistribution
        .calibrationDistribution (by decide) distributionClaim
    · exact certifyPremiseFreeStep context .stateCaveatCalculation
        .caveatCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveBridgeNotEstablished
        [.detectorBridge, .calibrationDistribution, .caveatCalculation]
        .bridgeNotEstablished (by decide)
      intro premises
      have bridgesFromPremises := atomOfPremise context
        [.detectorBridge, .calibrationDistribution, .caveatCalculation]
          premises .detectorBridge .detectorAndFluxBridge
            (by simp) (by rfl)
      have distributionFromPremises := atomOfPremise context
        [.detectorBridge, .calibrationDistribution, .caveatCalculation]
          premises .calibrationDistribution
            .controlledCalibrationDistributionDiffers
              (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.detectorBridge, .calibrationDistribution, .caveatCalculation]
          premises .caveatCalculation .detectorCaveatCalculation
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.controlled_calibration_does_not_close_the_detector_caveat
            context.framework.proposedExperiment bridgesFromPremises.1
              distributionFromPremises calculationFromPremises
      exact atomClaim context .bridgeNotEstablished
        .detectorBridgeNotIndependentlyEstablished (by rfl) result.1
    · apply certifyPremiseAwareStep context .derivePathologicalDetector
        [.detectorBridge, .calibrationDistribution, .caveatCalculation]
        .pathologicalDetector (by decide)
      intro premises
      have bridgesFromPremises := atomOfPremise context
        [.detectorBridge, .calibrationDistribution, .caveatCalculation]
          premises .detectorBridge .detectorAndFluxBridge
            (by simp) (by rfl)
      have distributionFromPremises := atomOfPremise context
        [.detectorBridge, .calibrationDistribution, .caveatCalculation]
          premises .calibrationDistribution
            .controlledCalibrationDistributionDiffers
              (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.detectorBridge, .calibrationDistribution, .caveatCalculation]
          premises .caveatCalculation .detectorCaveatCalculation
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.controlled_calibration_does_not_close_the_detector_caveat
            context.framework.proposedExperiment bridgesFromPremises.1
              distributionFromPremises calculationFromPremises
      exact atomClaim context .pathologicalDetector
        .pathologicalDetectorResponseRequired (by rfl) result.2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds detectorCaveatRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.countingRateTranslation, .generalizedBell]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact countingCertificate
    · exact generalizedCertificate
  exact certifyRoute context .detectorCaveat
    detectorCaveatRoute (by rfl)
      dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem wu_shaknov_assessment_route_is_semantically_realized
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (setup : context.framework.WuShaknovSetup)
    (calculation : context.framework.WuShaknovPartitionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .wuShaknovAssessment := by
  have setupClaim :=
    atomClaim context .wsSetup .wuShaknovSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .wsCalculation .wuShaknovPartitionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        wuShaknovAssessmentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateWsSetup, .stateWsCalculation,
        .deriveWsNoPartitionViolation, .deriveWsInsufficient]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateWsSetup .wsSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateWsCalculation
        .wsCalculation
        (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveWsNoPartitionViolation
        [.wsSetup, .wsCalculation] .wsNoPartitionViolation
        (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.wsSetup, .wsCalculation]
          premises .wsSetup .wuShaknovSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.wsSetup, .wsCalculation]
          premises .wsCalculation .wuShaknovPartitionCalculation
            (by simp) (by rfl)
      exact atomClaim context .wsNoPartitionViolation
        .noWuShaknovPartitionViolates (by rfl)
        (context.framework
          |>.wu_shaknov_partitioning_cannot_violate_equation_2
            setupFromPremises calculationFromPremises).1
    · apply certifyPremiseAwareStep context .deriveWsInsufficient
        [.wsSetup, .wsCalculation] .wsInsufficient
        (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.wsSetup, .wsCalculation]
          premises .wsSetup .wuShaknovSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.wsSetup, .wsCalculation]
          premises .wsCalculation .wuShaknovPartitionCalculation
            (by simp) (by rfl)
      exact atomClaim context .wsInsufficient
        .wuShaknovDataInsufficient (by rfl)
        (context.framework
          |>.wu_shaknov_partitioning_cannot_violate_equation_2
            setupFromPremises calculationFromPremises).2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds wuShaknovAssessmentRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .wuShaknovAssessment
    wuShaknovAssessmentRoute (by rfl)
      dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem kocher_commins_assessment_route_is_semantically_realized
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (generalizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedBell)
    (countingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .countingRateTranslation)
    (setup : context.framework.KocherComminsSetup)
    (calculation :
      context.framework.KocherComminsAssessmentCalculation
        context.alpha context.beta context.gamma) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .kocherComminsAssessment := by
  have setupClaim :=
    atomClaim context .kcSetup .kocherComminsSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .kcCalculation .kocherComminsAssessmentCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        kocherComminsAssessmentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateKcSetup, .stateKcCalculation,
        .deriveKcApplicable, .deriveKcInsufficient]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateKcSetup .kcSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateKcCalculation
        .kcCalculation
        (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveKcApplicable
        [.equation2b, .kcSetup, .kcCalculation] .kcApplicable
        (by decide)
      intro premises
      have boundsFromPremises := atomOfPremise context
        [.equation2b, .kcSetup, .kcCalculation]
          premises .equation2b .countingRateInequalityEq2b
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.equation2b, .kcSetup, .kcCalculation]
          premises .kcSetup .kocherComminsSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.equation2b, .kcSetup, .kcCalculation]
          premises .kcCalculation .kocherComminsAssessmentCalculation
            (by simp) (by rfl)
      exact atomClaim context .kcApplicable
        .kocherComminsInequalityApplicable (by rfl)
        (context.framework
          |>.kocher_commins_is_applicable_but_its_data_are_insufficient
            context.alpha context.beta context.gamma
              boundsFromPremises.2 setupFromPremises
                calculationFromPremises).1
    · apply certifyPremiseAwareStep context .deriveKcInsufficient
        [.equation2b, .kcSetup, .kcCalculation] .kcInsufficient
        (by decide)
      intro premises
      have boundsFromPremises := atomOfPremise context
        [.equation2b, .kcSetup, .kcCalculation]
          premises .equation2b .countingRateInequalityEq2b
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.equation2b, .kcSetup, .kcCalculation]
          premises .kcSetup .kocherComminsSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.equation2b, .kcSetup, .kcCalculation]
          premises .kcCalculation .kocherComminsAssessmentCalculation
            (by simp) (by rfl)
      exact atomClaim context .kcInsufficient
        .kocherComminsDataInsufficient (by rfl)
        (context.framework
          |>.kocher_commins_is_applicable_but_its_data_are_insufficient
            context.alpha context.beta context.gamma
              boundsFromPremises.2 setupFromPremises
                calculationFromPremises).2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          kocherComminsAssessmentRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.countingRateTranslation, .generalizedBell]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact countingCertificate
    · exact generalizedCertificate
  exact certifyRoute context .kocherComminsAssessment
    kocherComminsAssessmentRoute (by rfl)
      dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem quantum_rate_prediction_route_is_semantically_realized
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (cascadeAvailable :
      context.framework.electricDipoleCascadeAvailable
        context.framework.proposedExperiment context.cascade)
    (formula :
      context.framework.quantumCountingRateFormula
        context.framework.proposedExperiment context.cascade)
    (angles :
      context.framework.selectedAnglesArePaperOptimum context.cascade)
    (calculation :
      context.framework.QuantumRateCalculation context.cascade) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantumRatePrediction := by
  have cascadeClaim :=
    atomClaim context .cascade .cascadeAvailable
      (by rfl) cascadeAvailable
  have formulaClaim :=
    atomClaim context .quantumFormula .quantumCountingRateFormula
      (by rfl) formula
  have anglesClaim :=
    atomClaim context .optimalAngles .selectedAnglesOptimal
      (by rfl) angles
  have calculationClaim :=
    atomClaim context .quantumCalculation .quantumRateCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        quantumRatePredictionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCascade, .stateQuantumFormula, .stateOptimalAngles,
        .stateQuantumCalculation, .deriveEquationThreeQuantumRateFormula,
        .deriveTwoOrientations,
        .deriveQuantumViolation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCascade .cascade
        (by decide) cascadeClaim
    · exact certifyPremiseFreeStep context .stateQuantumFormula
        .quantumFormula
        (by decide) formulaClaim
    · exact certifyPremiseFreeStep context .stateOptimalAngles
        .optimalAngles
        (by decide) anglesClaim
    · exact certifyPremiseFreeStep context .stateQuantumCalculation
        .quantumCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveEquationThreeQuantumRateFormula
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
        .equationThreeFormula (by decide)
      intro premises
      have cascadeFromPremises := atomOfPremise context
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
          premises .cascade .cascadeAvailable (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
          premises .quantumFormula .quantumCountingRateFormula
            (by simp) (by rfl)
      have anglesFromPremises := atomOfPremise context
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
          premises .optimalAngles .selectedAnglesOptimal
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
          premises .quantumCalculation .quantumRateCalculation
            (by simp) (by rfl)
      exact atomClaim context .equationThreeFormula
        .equationThreeQuantumRateFormula (by rfl)
        (context.framework
          |>.quantum_rate_calculation_retains_equation_three_formula
            context.cascade cascadeFromPremises formulaFromPremises
              anglesFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveTwoOrientations
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
        .twoOrientations (by decide)
      intro premises
      have cascadeFromPremises := atomOfPremise context
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
          premises .cascade .cascadeAvailable (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
          premises .quantumFormula .quantumCountingRateFormula
            (by simp) (by rfl)
      have anglesFromPremises := atomOfPremise context
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
          premises .optimalAngles .selectedAnglesOptimal
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
          premises .quantumCalculation .quantumRateCalculation
            (by simp) (by rfl)
      exact atomClaim context .twoOrientations
        .selectedAnglesUseTwoOrientations (by rfl)
        (context.framework
          |>.quantum_rate_formula_at_selected_angles_violates_equation_2b
            context.cascade cascadeFromPremises formulaFromPremises
              anglesFromPremises calculationFromPremises).1
    · apply certifyPremiseAwareStep context .deriveQuantumViolation
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
        .quantumViolation (by decide)
      intro premises
      have cascadeFromPremises := atomOfPremise context
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
          premises .cascade .cascadeAvailable (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
          premises .quantumFormula .quantumCountingRateFormula
            (by simp) (by rfl)
      have anglesFromPremises := atomOfPremise context
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
          premises .optimalAngles .selectedAnglesOptimal
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
          premises .quantumCalculation .quantumRateCalculation
            (by simp) (by rfl)
      exact atomClaim context .quantumViolation
        .quantumRatesViolateEq2b (by rfl)
        (context.framework
          |>.quantum_rate_formula_at_selected_angles_violates_equation_2b
            context.cascade cascadeFromPremises formulaFromPremises
              anglesFromPremises calculationFromPremises).2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quantumRatePredictionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .quantumRatePrediction
    quantumRatePredictionRoute (by rfl)
      dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem apparatus_design_route_is_semantically_realized
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (quantumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quantumRatePrediction)
    (minimumTransmission :
      context.framework.negligibleMinimumTransmission
        context.framework.proposedExperiment)
    (equalEfficiencies :
      context.framework.equalMaximumPolarizerEfficiencies
        context.framework.proposedExperiment)
    (criterion :
      context.framework.SatisfiesPaperDesignCriterion
        context.framework.proposedExperiment context.cascade)
    (calculation :
      context.framework.ApparatusDesignCalculation context.cascade) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .apparatusDesign := by
  have minimumClaim :=
    atomClaim context .minimumTransmission .negligibleMinimumTransmission
      (by rfl) minimumTransmission
  have efficiencyClaim :=
    atomClaim context .equalEfficiencies .equalMaximumEfficiencies
      (by rfl) equalEfficiencies
  have criterionClaim :=
    atomClaim context .designCriterion .paperDesignCriterionEq4
      (by rfl) criterion
  have calculationClaim :=
    atomClaim context .apparatusCalculation .apparatusDesignCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        apparatusDesignRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMinimumTransmission, .stateEqualEfficiencies,
        .stateDesignCriterion, .stateApparatusCalculation,
        .deriveCriterionSatisfied, .deriveCalciteFeasible,
        .deriveCoatingImprovement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMinimumTransmission
        .minimumTransmission (by decide) minimumClaim
    · exact certifyPremiseFreeStep context .stateEqualEfficiencies
        .equalEfficiencies (by decide) efficiencyClaim
    · exact certifyPremiseFreeStep context .stateDesignCriterion
        .designCriterion
        (by decide) criterionClaim
    · exact certifyPremiseFreeStep context .stateApparatusCalculation
        .apparatusCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveCriterionSatisfied
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
        .criterionSatisfied (by decide)
      intro premises
      have formulaFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .quantumFormula .quantumCountingRateFormula
            (by simp) (by rfl)
      have sourceFormulaFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
        premises .equationThreeFormula .equationThreeQuantumRateFormula
          (by simp) (by rfl)
      have anglesFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .optimalAngles .selectedAnglesOptimal
            (by simp) (by rfl)
      have minimumFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .minimumTransmission .negligibleMinimumTransmission
            (by simp) (by rfl)
      have efficienciesFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .equalEfficiencies .equalMaximumEfficiencies
            (by simp) (by rfl)
      have criterionFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .designCriterion .paperDesignCriterionEq4
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .apparatusCalculation .apparatusDesignCalculation
            (by simp) (by rfl)
      exact atomClaim context .criterionSatisfied
        .apparatusCriterionSatisfied (by rfl)
        (context.framework
          |>.equation_4_supplies_the_decisive_apparatus_requirement
            context.cascade formulaFromPremises sourceFormulaFromPremises
              anglesFromPremises minimumFromPremises efficienciesFromPremises
                criterionFromPremises calculationFromPremises).1
    · apply certifyPremiseAwareStep context .deriveCalciteFeasible
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
        .calciteFeasible (by decide)
      intro premises
      have formulaFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .quantumFormula .quantumCountingRateFormula
            (by simp) (by rfl)
      have sourceFormulaFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
        premises .equationThreeFormula .equationThreeQuantumRateFormula
          (by simp) (by rfl)
      have anglesFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .optimalAngles .selectedAnglesOptimal
            (by simp) (by rfl)
      have minimumFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .minimumTransmission .negligibleMinimumTransmission
            (by simp) (by rfl)
      have efficienciesFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .equalEfficiencies .equalMaximumEfficiencies
            (by simp) (by rfl)
      have criterionFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .designCriterion .paperDesignCriterionEq4
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .apparatusCalculation .apparatusDesignCalculation
            (by simp) (by rfl)
      exact atomClaim context .calciteFeasible .uncoatedCalciteFeasible
        (by rfl)
        (context.framework
          |>.equation_4_supplies_the_decisive_apparatus_requirement
            context.cascade formulaFromPremises sourceFormulaFromPremises
              anglesFromPremises minimumFromPremises efficienciesFromPremises
                criterionFromPremises calculationFromPremises).2.1
    · apply certifyPremiseAwareStep context .deriveCoatingImprovement
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
        .coatingImprovement (by decide)
      intro premises
      have formulaFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .quantumFormula .quantumCountingRateFormula
            (by simp) (by rfl)
      have sourceFormulaFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
        premises .equationThreeFormula .equationThreeQuantumRateFormula
          (by simp) (by rfl)
      have anglesFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .optimalAngles .selectedAnglesOptimal
            (by simp) (by rfl)
      have minimumFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .minimumTransmission .negligibleMinimumTransmission
            (by simp) (by rfl)
      have efficienciesFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .equalEfficiencies .equalMaximumEfficiencies
            (by simp) (by rfl)
      have criterionFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .designCriterion .paperDesignCriterionEq4
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
          premises .apparatusCalculation .apparatusDesignCalculation
            (by simp) (by rfl)
      exact atomClaim context .coatingImprovement
        .coatingImprovesAcceptanceAndRate (by rfl)
        (context.framework
          |>.equation_4_supplies_the_decisive_apparatus_requirement
            context.cascade formulaFromPremises sourceFormulaFromPremises
              anglesFromPremises minimumFromPremises efficienciesFromPremises
                criterionFromPremises calculationFromPremises).2.2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds apparatusDesignRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.quantumRatePrediction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact quantumCertificate
  exact certifyRoute context .apparatusDesign
    apparatusDesignRoute (by rfl)
      dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem decisive_experiment_route_is_semantically_realized
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (generalizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedBell)
    (countingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .countingRateTranslation)
    (quantumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quantumRatePrediction)
    (apparatusCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .apparatusDesign)
    (calculation :
      context.framework.DecisiveExperimentCalculation
        context.cascade context.alpha context.beta context.gamma) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .decisiveExperiment := by
  have calculationClaim :=
    atomClaim context .decisiveCalculation
      .decisiveExperimentCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        decisiveExperimentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDecisiveCalculation, .deriveDiscrimination]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateDecisiveCalculation
        .decisiveCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveDiscrimination
        [.detectorBridge, .equation2b, .quantumViolation,
          .criterionSatisfied, .decisiveCalculation]
        .discrimination (by decide)
      intro premises
      have bridgesFromPremises := atomOfPremise context
        [.detectorBridge, .equation2b, .quantumViolation,
          .criterionSatisfied, .decisiveCalculation]
          premises .detectorBridge .detectorAndFluxBridge
            (by simp) (by rfl)
      have boundsFromPremises := atomOfPremise context
        [.detectorBridge, .equation2b, .quantumViolation,
          .criterionSatisfied, .decisiveCalculation]
          premises .equation2b .countingRateInequalityEq2b
            (by simp) (by rfl)
      have violationFromPremises := atomOfPremise context
        [.detectorBridge, .equation2b, .quantumViolation,
          .criterionSatisfied, .decisiveCalculation]
          premises .quantumViolation .quantumRatesViolateEq2b
            (by simp) (by rfl)
      have criterionFromPremises := atomOfPremise context
        [.detectorBridge, .equation2b, .quantumViolation,
          .criterionSatisfied, .decisiveCalculation]
          premises .criterionSatisfied .apparatusCriterionSatisfied
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.detectorBridge, .equation2b, .quantumViolation,
          .criterionSatisfied, .decisiveCalculation]
          premises .decisiveCalculation .decisiveExperimentCalculation
            (by simp) (by rfl)
      exact atomClaim context .discrimination
        .experimentDiscriminatesPredictions (by rfl)
        (context.framework
          |>.proposed_experiment_is_decisive_conditional_on_detector_bridge
            context.cascade context.alpha context.beta context.gamma
              bridgesFromPremises.1 boundsFromPremises.1
                violationFromPremises criterionFromPremises
                  calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds decisiveExperimentRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.countingRateTranslation, .quantumRatePrediction,
          .apparatusDesign, .generalizedBell]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact countingCertificate
    · exact quantumCertificate
    · exact apparatusCertificate
    · exact generalizedCertificate
  exact certifyRoute context .decisiveExperiment
    decisiveExperimentRoute (by rfl)
      dependencies stepsSound (by rfl) (by rfl) (by rfl)

/-- Raw paper-local inputs construct every CHSH 1969 route in order. -/
theorem all_routes_are_semantically_realizable
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (generalizedSetup :
      context.framework.GeneralizedBellSetup
        context.model context.framework.proposedExperiment)
    (imperfectReference :
      context.framework.ImperfectReferenceCorrelation
        context.model context.bPrime context.b context.delta)
    (generalizedCalculation :
      context.framework.GeneralizedBellCalculation
        context.model context.framework.proposedExperiment
          context.a context.b context.c context.bPrime context.delta)
    (differenceCorrelation :
      context.framework.DifferenceCorrelationRepresentation
        context.model context.a context.b context.c context.bPrime
          context.alpha context.beta context.gamma)
    (proposedBridge :
      context.framework.DetectorAndFluxBridge
        context.framework.proposedExperiment)
    (kocherBridge :
      context.framework.DetectorAndFluxBridge
        context.framework.kocherCommins)
    (proposedPositive :
      0 < context.framework.noPolarizerRate
        context.framework.proposedExperiment)
    (kocherPositive :
      0 < context.framework.noPolarizerRate
        context.framework.kocherCommins)
    (proposedCountingCalculation :
      context.framework.CountingRateTranslationCalculation
        context.model context.framework.proposedExperiment)
    (kocherCountingCalculation :
      context.framework.CountingRateTranslationCalculation
        context.model context.framework.kocherCommins)
    (proposedSingles :
      context.framework.SelectedSinglePolarizerRates
        context.model context.framework.proposedExperiment
          context.a context.b context.c context.bPrime)
    (kocherSingles :
      context.framework.SelectedSinglePolarizerRates
        context.model context.framework.kocherCommins
          context.a context.b context.c context.bPrime)
    (proposedDifference :
      context.framework.DifferenceRateRepresentation
        context.framework.proposedExperiment
          context.a context.b context.c context.bPrime
            context.alpha context.beta context.gamma)
    (kocherDifference :
      context.framework.DifferenceRateRepresentation
        context.framework.kocherCommins
          context.a context.b context.c context.bPrime
            context.alpha context.beta context.gamma)
    (differentDistribution :
      ¬context.framework.controlledCalibrationHasPairHiddenDistribution
        context.framework.proposedExperiment)
    (detectorCaveatCalculation :
      context.framework.DetectorCaveatCalculation
        context.framework.proposedExperiment)
    (wuShaknovSetup : context.framework.WuShaknovSetup)
    (wuShaknovCalculation :
      context.framework.WuShaknovPartitionCalculation)
    (kocherComminsSetup : context.framework.KocherComminsSetup)
    (kocherComminsCalculation :
      context.framework.KocherComminsAssessmentCalculation
        context.alpha context.beta context.gamma)
    (cascadeAvailable :
      context.framework.electricDipoleCascadeAvailable
        context.framework.proposedExperiment context.cascade)
    (quantumFormula :
      context.framework.quantumCountingRateFormula
        context.framework.proposedExperiment context.cascade)
    (optimalAngles :
      context.framework.selectedAnglesArePaperOptimum context.cascade)
    (quantumCalculation :
      context.framework.QuantumRateCalculation context.cascade)
    (minimumTransmission :
      context.framework.negligibleMinimumTransmission
        context.framework.proposedExperiment)
    (equalEfficiencies :
      context.framework.equalMaximumPolarizerEfficiencies
        context.framework.proposedExperiment)
    (designCriterion :
      context.framework.SatisfiesPaperDesignCriterion
        context.framework.proposedExperiment context.cascade)
    (apparatusCalculation :
      context.framework.ApparatusDesignCalculation context.cascade)
    (decisiveCalculation :
      context.framework.DecisiveExperimentCalculation
        context.cascade context.alpha context.beta context.gamma) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have generalizedCertificate :=
    generalized_bell_route_is_semantically_realized context
      generalizedSetup imperfectReference generalizedCalculation
        differenceCorrelation
  have countingCertificate :=
    counting_rate_translation_route_is_semantically_realized context
      generalizedCertificate proposedBridge kocherBridge proposedPositive
        kocherPositive proposedCountingCalculation kocherCountingCalculation
          proposedSingles kocherSingles proposedDifference kocherDifference
  have caveatCertificate :=
    detector_caveat_route_is_semantically_realized context
      generalizedCertificate countingCertificate differentDistribution
        detectorCaveatCalculation
  have wuShaknovCertificate :=
    wu_shaknov_assessment_route_is_semantically_realized context
      wuShaknovSetup wuShaknovCalculation
  have kocherComminsCertificate :=
    kocher_commins_assessment_route_is_semantically_realized context
      generalizedCertificate countingCertificate kocherComminsSetup
        kocherComminsCalculation
  have quantumCertificate :=
    quantum_rate_prediction_route_is_semantically_realized context
      cascadeAvailable quantumFormula optimalAngles quantumCalculation
  have apparatusCertificate :=
    apparatus_design_route_is_semantically_realized context quantumCertificate
      minimumTransmission equalEfficiencies designCriterion apparatusCalculation
  have decisiveCertificate :=
    decisive_experiment_route_is_semantically_realized context
      generalizedCertificate countingCertificate quantumCertificate
        apparatusCertificate decisiveCalculation
  intro routeId _
  cases routeId <;> assumption

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context :
      SemanticContext
        Setting HiddenState Model Experiment Partition)
    (generalizedSetup :
      context.framework.GeneralizedBellSetup
        context.model context.framework.proposedExperiment)
    (imperfectReference :
      context.framework.ImperfectReferenceCorrelation
        context.model context.bPrime context.b context.delta)
    (generalizedCalculation :
      context.framework.GeneralizedBellCalculation
        context.model context.framework.proposedExperiment
          context.a context.b context.c context.bPrime context.delta)
    (differenceCorrelation :
      context.framework.DifferenceCorrelationRepresentation
        context.model context.a context.b context.c context.bPrime
          context.alpha context.beta context.gamma)
    (proposedBridge :
      context.framework.DetectorAndFluxBridge
        context.framework.proposedExperiment)
    (kocherBridge :
      context.framework.DetectorAndFluxBridge
        context.framework.kocherCommins)
    (proposedPositive :
      0 < context.framework.noPolarizerRate
        context.framework.proposedExperiment)
    (kocherPositive :
      0 < context.framework.noPolarizerRate
        context.framework.kocherCommins)
    (proposedCountingCalculation :
      context.framework.CountingRateTranslationCalculation
        context.model context.framework.proposedExperiment)
    (kocherCountingCalculation :
      context.framework.CountingRateTranslationCalculation
        context.model context.framework.kocherCommins)
    (proposedSingles :
      context.framework.SelectedSinglePolarizerRates
        context.model context.framework.proposedExperiment
          context.a context.b context.c context.bPrime)
    (kocherSingles :
      context.framework.SelectedSinglePolarizerRates
        context.model context.framework.kocherCommins
          context.a context.b context.c context.bPrime)
    (proposedDifference :
      context.framework.DifferenceRateRepresentation
        context.framework.proposedExperiment
          context.a context.b context.c context.bPrime
            context.alpha context.beta context.gamma)
    (kocherDifference :
      context.framework.DifferenceRateRepresentation
        context.framework.kocherCommins
          context.a context.b context.c context.bPrime
            context.alpha context.beta context.gamma)
    (differentDistribution :
      ¬context.framework.controlledCalibrationHasPairHiddenDistribution
        context.framework.proposedExperiment)
    (detectorCaveatCalculation :
      context.framework.DetectorCaveatCalculation
        context.framework.proposedExperiment)
    (wuShaknovSetup : context.framework.WuShaknovSetup)
    (wuShaknovCalculation :
      context.framework.WuShaknovPartitionCalculation)
    (kocherComminsSetup : context.framework.KocherComminsSetup)
    (kocherComminsCalculation :
      context.framework.KocherComminsAssessmentCalculation
        context.alpha context.beta context.gamma)
    (cascadeAvailable :
      context.framework.electricDipoleCascadeAvailable
        context.framework.proposedExperiment context.cascade)
    (quantumFormula :
      context.framework.quantumCountingRateFormula
        context.framework.proposedExperiment context.cascade)
    (optimalAngles :
      context.framework.selectedAnglesArePaperOptimum context.cascade)
    (quantumCalculation :
      context.framework.QuantumRateCalculation context.cascade)
    (minimumTransmission :
      context.framework.negligibleMinimumTransmission
        context.framework.proposedExperiment)
    (equalEfficiencies :
      context.framework.equalMaximumPolarizerEfficiencies
        context.framework.proposedExperiment)
    (designCriterion :
      context.framework.SatisfiesPaperDesignCriterion
        context.framework.proposedExperiment context.cascade)
    (apparatusCalculation :
      context.framework.ApparatusDesignCalculation context.cascade)
    (decisiveCalculation :
      context.framework.DecisiveExperimentCalculation
        context.cascade context.alpha context.beta context.gamma) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context generalizedSetup
      imperfectReference generalizedCalculation differenceCorrelation
        proposedBridge kocherBridge proposedPositive kocherPositive
          proposedCountingCalculation kocherCountingCalculation
            proposedSingles kocherSingles proposedDifference kocherDifference differentDistribution
              detectorCaveatCalculation wuShaknovSetup wuShaknovCalculation
                kocherComminsSetup kocherComminsCalculation cascadeAvailable
                  quantumFormula optimalAngles quantumCalculation
                    minimumTransmission equalEfficiencies designCriterion
                      apparatusCalculation decisiveCalculation
  intro routeId
  exact routesCertified routeId (by cases routeId <;> native_decide)

end SemanticContext

end PhysicsLogic.Papers.CHSH1969
