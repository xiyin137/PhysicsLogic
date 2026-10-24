import PhysicsLogic.Papers.EpelbaumGloeckleMeissner1999
import PhysicsLogic.Papers.EpelbaumGloeckleMeissner1999.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Epelbaum-Gloeckle-Meissner 1999

Every source-map atom is interpreted by the paper-local chiral two-nucleon
semantics. Route certificates keep imported potential construction,
regularization, dynamical iteration, calibration, prediction, bound-state
assessment, and the incomplete Delta extension logically distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EpelbaumGloeckleMeissner1999

open PhysicsLogic.Logic

universe u

structure SemanticContext (Value : Type u) where
  framework : ChiralTwoNucleonFramework Value

namespace SemanticContext

variable {Value : Type u}

open ChiralTwoNucleonFramework

def interpretAtom (context : SemanticContext Value) : Atom → Prop
  | .potentialInputSetup =>
      context.framework.PotentialInputSetup
  | .finitePotentialCalculation =>
      context.framework.FiniteOrderPotentialCalculation
  | .finitePotentialResult =>
      context.framework.FiniteOrderPotentialResult
  | .regulatorSetup =>
      context.framework.RegulatorSetup
  | .regulatorCalculation =>
      context.framework.RegulatorCalculation
  | .regulatorFormulaPackage =>
      context.framework.SelectedRegulatorFormulaPackageAt
  | .regulatedPotentialResult =>
      context.framework.RegulatedPotentialResult
  | .iterationSetup =>
      context.framework.IteratedDynamicsSetup
  | .lippmannSchwingerCalculation =>
      context.framework.LippmannSchwingerCalculation
  | .lippmannSchwingerFormulaPackage =>
      context.framework.SelectedLippmannSchwingerFormulaPackageAt
  | .iteratedDynamicsResult =>
      context.framework.IteratedDynamicsResult
  | .calibrationSetup =>
      context.framework.LowPartialWaveCalibrationSetup
  | .lowWaveFitCalculation =>
      context.framework.LowPartialWaveFitCalculation
  | .nineContactsFixed =>
      context.framework.numberOfContactParameters = 9 ∧
        context.framework.SelectedProjectedContactFormulaAt
  | .lowWaveAgreement =>
      context.framework.calibrationAgreementAt
          .lowPartialWaveFit
          (context.framework.potentialAt .nextToNextToLeading)
          .lowEnergyCalibration ∧
        context.framework.fitImprovesFromToAt
          (context.framework.potentialAt .nextToLeading)
          (context.framework.potentialAt .nextToNextToLeading)
          .lowEnergyCalibration
  | .calibrationResult =>
      context.framework.LowPartialWaveCalibrationResult
  | .predictionSetup =>
      context.framework.UncalibratedPredictionSetup
  | .targetExcludedFromFit =>
      context.framework.targetExcludedFromCalibration
        .lowPartialWaveFit SelectedUncalibratedTarget
  | .targetParameterFree =>
      ¬context.framework.targetRequiresAdditionalContactThrough
        SelectedUncalibratedTarget .nextToNextToLeading
  | .partialWaveCalculation =>
      context.framework.UncalibratedPartialWaveCalculation
  | .partialWaveAgreement =>
      context.framework.targetAgreesWithComparisonAt
        SelectedUncalibratedTarget
        (context.framework.reportedValue SelectedUncalibratedTarget)
        .elasticPrediction
  | .predictionResult =>
      context.framework.UncalibratedPredictionResult
  | .deuteronCalculation =>
      context.framework.DeuteronCalculation
  | .bindingEnergyNotFitted =>
      ¬context.framework.deuteronBindingUsedInCalibration
        .lowPartialWaveFit
  | .dStateProbabilityNotObservable =>
      ¬context.framework.dStateProbabilityObservable ()
  | .spuriousStatesOutsideRegime =>
      context.framework.spuriousDeepStatesAppearFor
          (context.framework.potentialAt .nextToNextToLeading) ∧
        ¬context.framework.spuriousDeepStatesInsideRegime
          (context.framework.potentialAt .nextToNextToLeading)
          .elasticPrediction ∧
        ¬context.framework.spuriousDeepStatesAffectLowEnergyObservables
          (context.framework.potentialAt .nextToNextToLeading)
  | .deuteronResult =>
      context.framework.DeuteronResult
  | .selectedNnloPotential =>
      context.framework.potentialAt .nextToNextToLeading =
        .nextToNextToLeading
  | .deltaCalculation =>
      context.framework.DeltaExtensionCalculation
  | .deltaExtensionIncomplete =>
      ¬context.framework.deltaExtensionCompleteAt
        .nextToNextToLeadingWithDelta .nextToNextToLeading
  | .deltaQuantitativeConclusionOpen =>
      ¬context.framework.deltaQuantitativeConclusionEstablished ()
  | .deltaResult =>
      context.framework.DeltaExtensionResult
  | .higherOrderRepairExpectation =>
      context.framework.higherOrderContactsExpectedToRepair .threeDOne
  | .completeScopedResult =>
      context.framework.CompleteScopedResult

def interpretFormula
    (context : SemanticContext Value) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext Value) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext Value) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext Value)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext Value)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext Value)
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

private theorem certifyRoute
    (context : SemanticContext Value)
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

theorem finite_potential_route_is_semantically_realized
    (context : SemanticContext Value)
    (setup : context.framework.PotentialInputSetup)
    (calculation : context.framework.FiniteOrderPotentialCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finitePotential := by
  have setupClaim :=
    atomClaim context .potentialSetup .potentialInputSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .potentialCalculation .finitePotentialCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        finitePotentialRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePotentialSetup, .supplyPotentialCalculation,
        .derivePotentialResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePotentialSetup
        .potentialSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyPotentialCalculation
        .potentialCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePotentialResult
          [.potentialSetup, .potentialCalculation] .potentialResult
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.potentialSetup, .potentialCalculation]
          premises .potentialSetup .potentialInputSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.potentialSetup, .potentialCalculation]
          premises .potentialCalculation .finitePotentialCalculation
            (by simp) (by rfl)
      exact atomClaim context .potentialResult .finitePotentialResult
        (by rfl)
          (context.framework
            |>.imported_potential_and_renormalization_establish_finite_order_potential
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finitePotentialRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .finitePotential finitePotentialRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem regulated_potential_route_is_semantically_realized
    (context : SemanticContext Value)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds regulatedPotentialRoute))
    (sharp : context.framework.regulatorCompatibleWithSymmetries .sharp)
    (exponential :
      context.framework.regulatorCompatibleWithSymmetries .exponential)
    (regulatorCalculation : context.framework.RegulatorCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regulatedPotential := by
  have calculationClaim :=
    atomClaim context .regulatorCalculation .regulatorCalculation
      (by rfl) regulatorCalculation
  apply certifyRoute context .regulatedPotential
    regulatedPotentialRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateRegulatorSetup, .supplyRegulatorCalculation,
        .retainRegulatorFormula,
        .deriveRegulatorResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateRegulatorSetup
          [.potentialResult] .regulatorSetup
          (by decide) (by decide)
      intro premises
      have finiteFromPremises :=
        atomOfPremise context [.potentialResult] premises
          .potentialResult .finitePotentialResult
            (by simp) (by rfl)
      exact atomClaim context .regulatorSetup .regulatorSetup
        (by rfl) ⟨finiteFromPremises, sharp, exponential⟩
    · exact certifyPremiseFreeStep context .supplyRegulatorCalculation
        .regulatorCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainRegulatorFormula
          [.regulatorSetup, .regulatorCalculation] .regulatorFormula
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.regulatorSetup, .regulatorCalculation]
          premises .regulatorSetup .regulatorSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.regulatorSetup, .regulatorCalculation]
          premises .regulatorCalculation .regulatorCalculation
            (by simp) (by rfl)
      rcases setupFromPremises with ⟨finite, sharpFromSetup, exponentialFromSetup⟩
      exact atomClaim context .regulatorFormula .regulatorFormulaPackage
        (by rfl)
          (context.framework
            |>.regulator_calculation_retains_printed_formula_package
              finite sharpFromSetup exponentialFromSetup
                calculationFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveRegulatorResult
          [.regulatorSetup, .regulatorCalculation, .regulatorFormula]
          .regulatorResult
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.regulatorSetup, .regulatorCalculation, .regulatorFormula]
          premises .regulatorSetup .regulatorSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.regulatorSetup, .regulatorCalculation, .regulatorFormula]
          premises .regulatorCalculation .regulatorCalculation
            (by simp) (by rfl)
      have formulaFromPremises :=
        atomOfPremise context
          [.regulatorSetup, .regulatorCalculation, .regulatorFormula]
          premises .regulatorFormula .regulatorFormulaPackage
            (by simp) (by rfl)
      rcases setupFromPremises with ⟨finite, sharpFromSetup, exponentialFromSetup⟩
      exact atomClaim context .regulatorResult .regulatedPotentialResult
        (by rfl)
          (context.framework
            |>.admissible_regulators_establish_scoped_regularized_potential
              finite sharpFromSetup exponentialFromSetup
                calculationFromPremises formulaFromPremises)
  · rfl
  · rfl
  · rfl

theorem iterated_dynamics_route_is_semantically_realized
    (context : SemanticContext Value)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds iteratedDynamicsRoute))
    (dynamicsCalculation :
      context.framework.LippmannSchwingerCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .iteratedDynamics := by
  have calculationClaim :=
    atomClaim context .iterationCalculation .lippmannSchwingerCalculation
      (by rfl) dynamicsCalculation
  apply certifyRoute context .iteratedDynamics
    iteratedDynamicsRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateIterationSetup, .supplyIterationCalculation,
        .retainLippmannSchwingerFormula,
        .deriveDynamicsResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateIterationSetup
          [.potentialResult, .regulatorResult] .iterationSetup
          (by decide) (by decide)
      intro premises
      have finiteFromPremises :=
        atomOfPremise context [.potentialResult, .regulatorResult]
          premises .potentialResult .finitePotentialResult
            (by simp) (by rfl)
      have regulatedFromPremises :=
        atomOfPremise context [.potentialResult, .regulatorResult]
          premises .regulatorResult .regulatedPotentialResult
            (by simp) (by rfl)
      exact atomClaim context .iterationSetup .iterationSetup
        (by rfl) ⟨finiteFromPremises, regulatedFromPremises⟩
    · exact certifyPremiseFreeStep context .supplyIterationCalculation
        .iterationCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainLippmannSchwingerFormula
          [.iterationSetup, .iterationCalculation]
          .lippmannSchwingerFormula
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.iterationSetup, .iterationCalculation]
          premises .iterationSetup .iterationSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.iterationSetup, .iterationCalculation]
          premises .iterationCalculation .lippmannSchwingerCalculation
            (by simp) (by rfl)
      rcases setupFromPremises with ⟨finite, regulated⟩
      exact atomClaim context .lippmannSchwingerFormula
        .lippmannSchwingerFormulaPackage (by rfl)
          (context.framework
            |>.lippmann_Schwinger_calculation_retains_printed_formula_package
              finite regulated calculationFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveDynamicsResult
          [.iterationSetup, .iterationCalculation,
            .lippmannSchwingerFormula] .dynamicsResult
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.iterationSetup, .iterationCalculation,
            .lippmannSchwingerFormula]
          premises .iterationSetup .iterationSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.iterationSetup, .iterationCalculation,
            .lippmannSchwingerFormula]
          premises .iterationCalculation .lippmannSchwingerCalculation
            (by simp) (by rfl)
      have formulaFromPremises :=
        atomOfPremise context
          [.iterationSetup, .iterationCalculation,
            .lippmannSchwingerFormula]
          premises .lippmannSchwingerFormula
            .lippmannSchwingerFormulaPackage
            (by simp) (by rfl)
      rcases setupFromPremises with ⟨finite, regulated⟩
      exact atomClaim context .dynamicsResult .iteratedDynamicsResult
        (by rfl)
          (context.framework
            |>.regulated_potential_and_ls_calculation_establish_iterated_dynamics
              finite regulated calculationFromPremises formulaFromPremises)
  · rfl
  · rfl
  · rfl

theorem low_wave_calibration_route_is_semantically_realized
    (context : SemanticContext Value)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds calibrationRoute))
    (fitCalculation : context.framework.LowPartialWaveFitCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowWaveCalibration := by
  have calculationClaim :=
    atomClaim context .fitCalculation .lowWaveFitCalculation
      (by rfl) fitCalculation
  apply certifyRoute context .lowWaveCalibration
    calibrationRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateCalibrationSetup, .supplyFitCalculation,
        .deriveContactsFixed, .deriveFitAgreement,
        .deriveCalibrationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateCalibrationSetup
          [.dynamicsResult] .calibrationSetup
          (by decide) (by decide)
      intro premises
      have dynamicsFromPremises :=
        atomOfPremise context [.dynamicsResult] premises
          .dynamicsResult .iteratedDynamicsResult
            (by simp) (by rfl)
      exact atomClaim context .calibrationSetup .calibrationSetup
        (by rfl) dynamicsFromPremises
    · exact certifyPremiseFreeStep context .supplyFitCalculation
        .fitCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveContactsFixed
          [.calibrationSetup, .fitCalculation] .contactsFixed
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.calibrationSetup, .fitCalculation]
          premises .calibrationSetup .calibrationSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.calibrationSetup, .fitCalculation]
          premises .fitCalculation .lowWaveFitCalculation
            (by simp) (by rfl)
      exact atomClaim context .contactsFixed .nineContactsFixed
        (by rfl) (calculationFromPremises setupFromPremises).1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveFitAgreement
          [.calibrationSetup, .fitCalculation] .fitAgreement
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.calibrationSetup, .fitCalculation]
          premises .calibrationSetup .calibrationSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.calibrationSetup, .fitCalculation]
          premises .fitCalculation .lowWaveFitCalculation
            (by simp) (by rfl)
      have resultFromContract :=
        calculationFromPremises setupFromPremises
      exact atomClaim context .fitAgreement .lowWaveAgreement
        (by rfl)
          ⟨resultFromContract.2.2.2.2.2.2.2.2.2.1,
            resultFromContract.2.2.2.2.2.2.2.2.2.2⟩
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCalibrationResult
          [.calibrationSetup, .fitCalculation, .contactsFixed,
            .fitAgreement] .calibrationResult
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.calibrationSetup, .fitCalculation, .contactsFixed,
            .fitAgreement]
          premises .calibrationSetup .calibrationSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.calibrationSetup, .fitCalculation, .contactsFixed,
            .fitAgreement]
          premises .fitCalculation .lowWaveFitCalculation
            (by simp) (by rfl)
      have contactsFromPremises :=
        atomOfPremise context
          [.calibrationSetup, .fitCalculation, .contactsFixed,
            .fitAgreement]
          premises .contactsFixed .nineContactsFixed
            (by simp) (by rfl)
      have agreementFromPremises :=
        atomOfPremise context
          [.calibrationSetup, .fitCalculation, .contactsFixed,
            .fitAgreement]
          premises .fitAgreement .lowWaveAgreement
            (by simp) (by rfl)
      have resultFromContract :=
        calculationFromPremises setupFromPremises
      have agreementFromContract :
          context.interpretAtom .lowWaveAgreement :=
        ⟨resultFromContract.2.2.2.2.2.2.2.2.2.1,
          resultFromContract.2.2.2.2.2.2.2.2.2.2⟩
      have sameContacts :
          resultFromContract.1 = contactsFromPremises :=
        Subsingleton.elim _ _
      have sameAgreement :
          agreementFromContract = agreementFromPremises :=
        Subsingleton.elim _ _
      cases sameContacts
      cases sameAgreement
      exact atomClaim context .calibrationResult .calibrationResult
        (by rfl) resultFromContract
  · rfl
  · rfl
  · rfl

theorem uncalibrated_prediction_route_is_semantically_realized
    (context : SemanticContext Value)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds predictionRoute))
    (excluded :
      context.framework.targetExcludedFromCalibration
        .lowPartialWaveFit SelectedUncalibratedTarget)
    (parameterFree :
      ¬context.framework.targetRequiresAdditionalContactThrough
        SelectedUncalibratedTarget .nextToNextToLeading)
    (predictionCalculation :
      context.framework.UncalibratedPartialWaveCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .uncalibratedPrediction := by
  have excludedClaim :=
    atomClaim context .targetExcluded .targetExcludedFromFit
      (by rfl) excluded
  have parameterClaim :=
    atomClaim context .targetParameterFree .targetParameterFree
      (by rfl) parameterFree
  have calculationClaim :=
    atomClaim context .predictionCalculation .partialWaveCalculation
      (by rfl) predictionCalculation
  apply certifyRoute context .uncalibratedPrediction
    predictionRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.statePredictionSetup, .retainTargetExcluded,
        .retainTargetParameterFree, .supplyPredictionCalculation,
        .deriveTargetAgreement, .derivePredictionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .statePredictionSetup
          [.dynamicsResult, .calibrationResult] .predictionSetup
          (by decide) (by decide)
      intro premises
      have dynamicsFromPremises :=
        atomOfPremise context [.dynamicsResult, .calibrationResult]
          premises .dynamicsResult .iteratedDynamicsResult
            (by simp) (by rfl)
      have calibrationFromPremises :=
        atomOfPremise context [.dynamicsResult, .calibrationResult]
          premises .calibrationResult .calibrationResult
            (by simp) (by rfl)
      exact atomClaim context .predictionSetup .predictionSetup
        (by rfl) ⟨dynamicsFromPremises, calibrationFromPremises⟩
    · exact certifyPremiseFreeStep context .retainTargetExcluded
        .targetExcluded (by decide) excludedClaim
    · exact certifyPremiseFreeStep context .retainTargetParameterFree
        .targetParameterFree (by decide) parameterClaim
    · exact certifyPremiseFreeStep context .supplyPredictionCalculation
        .predictionCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveTargetAgreement
          [.predictionSetup, .targetExcluded, .targetParameterFree,
            .predictionCalculation] .targetAgreement
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.predictionSetup, .targetExcluded, .targetParameterFree,
            .predictionCalculation]
          premises .predictionSetup .predictionSetup
            (by simp) (by rfl)
      have excludedFromPremises :=
        atomOfPremise context
          [.predictionSetup, .targetExcluded, .targetParameterFree,
            .predictionCalculation]
          premises .targetExcluded .targetExcludedFromFit
            (by simp) (by rfl)
      have parameterFromPremises :=
        atomOfPremise context
          [.predictionSetup, .targetExcluded, .targetParameterFree,
            .predictionCalculation]
          premises .targetParameterFree .targetParameterFree
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.predictionSetup, .targetExcluded, .targetParameterFree,
            .predictionCalculation]
          premises .predictionCalculation .partialWaveCalculation
            (by simp) (by rfl)
      exact atomClaim context .targetAgreement .partialWaveAgreement
        (by rfl)
          (calculationFromPremises setupFromPremises
            excludedFromPremises parameterFromPremises).2.1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePredictionResult
          [.predictionSetup, .targetExcluded, .targetParameterFree,
            .predictionCalculation, .targetAgreement]
          .predictionResult (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.predictionSetup, .targetExcluded, .targetParameterFree,
            .predictionCalculation, .targetAgreement]
          premises .predictionSetup .predictionSetup
            (by simp) (by rfl)
      have excludedFromPremises :=
        atomOfPremise context
          [.predictionSetup, .targetExcluded, .targetParameterFree,
            .predictionCalculation, .targetAgreement]
          premises .targetExcluded .targetExcludedFromFit
            (by simp) (by rfl)
      have parameterFromPremises :=
        atomOfPremise context
          [.predictionSetup, .targetExcluded, .targetParameterFree,
            .predictionCalculation, .targetAgreement]
          premises .targetParameterFree .targetParameterFree
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.predictionSetup, .targetExcluded, .targetParameterFree,
            .predictionCalculation, .targetAgreement]
          premises .predictionCalculation .partialWaveCalculation
            (by simp) (by rfl)
      have agreementFromPremises :=
        atomOfPremise context
          [.predictionSetup, .targetExcluded, .targetParameterFree,
            .predictionCalculation, .targetAgreement]
          premises .targetAgreement .partialWaveAgreement
            (by simp) (by rfl)
      have resultFromContract :=
        context.framework
          |>.excluded_target_and_partial_wave_calculation_establish_prediction
            setupFromPremises.1 setupFromPremises.2
              excludedFromPremises parameterFromPremises
                calculationFromPremises
      have sameAgreement :
          resultFromContract.2.2.2.2.1 = agreementFromPremises :=
        Subsingleton.elim _ _
      cases sameAgreement
      exact atomClaim context .predictionResult .predictionResult
        (by rfl) resultFromContract
  · rfl
  · rfl
  · rfl

theorem deuteron_assessment_route_is_semantically_realized
    (context : SemanticContext Value)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds deuteronRoute))
    (deuteronCalculation : context.framework.DeuteronCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .deuteronAssessment := by
  have calculationClaim :=
    atomClaim context .deuteronCalculation .deuteronCalculation
      (by rfl) deuteronCalculation
  apply certifyRoute context .deuteronAssessment
    deuteronRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.supplyDeuteronCalculation, .retainBindingNotFitted,
        .retainDStateNotObservable, .retainSpuriousOutside,
        .deriveDeuteronResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyDeuteronCalculation
        .deuteronCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainBindingNotFitted
          [.dynamicsResult, .calibrationResult, .deuteronCalculation]
          .bindingNotFitted (by decide) (by decide)
      intro premises
      have dynamicsFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .calibrationResult, .deuteronCalculation]
          premises .dynamicsResult .iteratedDynamicsResult
            (by simp) (by rfl)
      have calibrationFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .calibrationResult, .deuteronCalculation]
          premises .calibrationResult .calibrationResult
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .calibrationResult, .deuteronCalculation]
          premises .deuteronCalculation .deuteronCalculation
            (by simp) (by rfl)
      exact atomClaim context .bindingNotFitted
        .bindingEnergyNotFitted (by rfl)
          (calculationFromPremises dynamicsFromPremises
            calibrationFromPremises).1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainDStateNotObservable
          [.dynamicsResult, .calibrationResult, .deuteronCalculation]
          .dStateNotObservable (by decide) (by decide)
      intro premises
      have dynamicsFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .calibrationResult, .deuteronCalculation]
          premises .dynamicsResult .iteratedDynamicsResult
            (by simp) (by rfl)
      have calibrationFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .calibrationResult, .deuteronCalculation]
          premises .calibrationResult .calibrationResult
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .calibrationResult, .deuteronCalculation]
          premises .deuteronCalculation .deuteronCalculation
            (by simp) (by rfl)
      exact atomClaim context .dStateNotObservable
        .dStateProbabilityNotObservable (by rfl)
          (calculationFromPremises dynamicsFromPremises
            calibrationFromPremises).2.2.2.1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainSpuriousOutside
          [.dynamicsResult, .calibrationResult, .deuteronCalculation]
          .spuriousOutside (by decide) (by decide)
      intro premises
      have dynamicsFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .calibrationResult, .deuteronCalculation]
          premises .dynamicsResult .iteratedDynamicsResult
            (by simp) (by rfl)
      have calibrationFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .calibrationResult, .deuteronCalculation]
          premises .calibrationResult .calibrationResult
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .calibrationResult, .deuteronCalculation]
          premises .deuteronCalculation .deuteronCalculation
            (by simp) (by rfl)
      have resultFromContract :=
        calculationFromPremises dynamicsFromPremises
          calibrationFromPremises
      exact atomClaim context .spuriousOutside
        .spuriousStatesOutsideRegime (by rfl)
          ⟨resultFromContract.2.2.2.2.1,
            resultFromContract.2.2.2.2.2.1,
            resultFromContract.2.2.2.2.2.2.1⟩
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveDeuteronResult
          [.dynamicsResult, .calibrationResult, .deuteronCalculation,
            .bindingNotFitted, .dStateNotObservable, .spuriousOutside]
          .deuteronResult (by decide) (by decide)
      intro premises
      have dynamicsFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .calibrationResult, .deuteronCalculation,
            .bindingNotFitted, .dStateNotObservable, .spuriousOutside]
          premises .dynamicsResult .iteratedDynamicsResult
            (by simp) (by rfl)
      have calibrationFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .calibrationResult, .deuteronCalculation,
            .bindingNotFitted, .dStateNotObservable, .spuriousOutside]
          premises .calibrationResult .calibrationResult
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .calibrationResult, .deuteronCalculation,
            .bindingNotFitted, .dStateNotObservable, .spuriousOutside]
          premises .deuteronCalculation .deuteronCalculation
            (by simp) (by rfl)
      have bindingFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .calibrationResult, .deuteronCalculation,
            .bindingNotFitted, .dStateNotObservable, .spuriousOutside]
          premises .bindingNotFitted .bindingEnergyNotFitted
            (by simp) (by rfl)
      have dStateFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .calibrationResult, .deuteronCalculation,
            .bindingNotFitted, .dStateNotObservable, .spuriousOutside]
          premises .dStateNotObservable .dStateProbabilityNotObservable
            (by simp) (by rfl)
      have spuriousFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .calibrationResult, .deuteronCalculation,
            .bindingNotFitted, .dStateNotObservable, .spuriousOutside]
          premises .spuriousOutside .spuriousStatesOutsideRegime
            (by simp) (by rfl)
      have resultFromContract :=
        context.framework
          |>.iterated_calibrated_potential_yields_scoped_deuteron_result
            dynamicsFromPremises calibrationFromPremises
              calculationFromPremises
      have spuriousFromContract :
          context.interpretAtom .spuriousStatesOutsideRegime :=
        ⟨resultFromContract.2.2.2.2.1,
          resultFromContract.2.2.2.2.2.1,
          resultFromContract.2.2.2.2.2.2.1⟩
      have sameBinding :
          resultFromContract.1 = bindingFromPremises :=
        Subsingleton.elim _ _
      have sameDState :
          resultFromContract.2.2.2.1 = dStateFromPremises :=
        Subsingleton.elim _ _
      have sameSpurious :
          spuriousFromContract = spuriousFromPremises :=
        Subsingleton.elim _ _
      cases sameBinding
      cases sameDState
      cases sameSpurious
      exact atomClaim context .deuteronResult .deuteronResult
        (by rfl) resultFromContract
  · rfl
  · rfl
  · rfl

theorem delta_assessment_route_is_semantically_realized
    (context : SemanticContext Value)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds deltaRoute))
    (selected :
      context.framework.potentialAt .nextToNextToLeading =
        .nextToNextToLeading)
    (deltaCalculation : context.framework.DeltaExtensionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .deltaAssessment := by
  have selectedClaim :=
    atomClaim context .selectedNnloPotential .selectedNnloPotential
      (by rfl) selected
  have calculationClaim :=
    atomClaim context .deltaCalculation .deltaCalculation
      (by rfl) deltaCalculation
  apply certifyRoute context .deltaAssessment
    deltaRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateSelectedNnloPotential, .supplyDeltaCalculation,
        .retainDeltaIncomplete,
        .retainDeltaOpen, .deriveDeltaResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSelectedNnloPotential
        .selectedNnloPotential (by decide) selectedClaim
    · exact certifyPremiseFreeStep context .supplyDeltaCalculation
        .deltaCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainDeltaIncomplete
          [.dynamicsResult, .selectedNnloPotential, .deltaCalculation]
          .deltaIncomplete (by decide) (by decide)
      intro premises
      have dynamicsFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .selectedNnloPotential, .deltaCalculation]
          premises .dynamicsResult .iteratedDynamicsResult
            (by simp) (by rfl)
      have selectedFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .selectedNnloPotential, .deltaCalculation]
          premises .selectedNnloPotential .selectedNnloPotential
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .selectedNnloPotential, .deltaCalculation]
          premises .deltaCalculation .deltaCalculation
            (by simp) (by rfl)
      exact atomClaim context .deltaIncomplete .deltaExtensionIncomplete
        (by rfl)
          (calculationFromPremises dynamicsFromPremises
            selectedFromPremises).1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainDeltaOpen
          [.dynamicsResult, .selectedNnloPotential, .deltaCalculation]
          .deltaOpen (by decide) (by decide)
      intro premises
      have dynamicsFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .selectedNnloPotential, .deltaCalculation]
          premises .dynamicsResult .iteratedDynamicsResult
            (by simp) (by rfl)
      have selectedFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .selectedNnloPotential, .deltaCalculation]
          premises .selectedNnloPotential .selectedNnloPotential
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .selectedNnloPotential, .deltaCalculation]
          premises .deltaCalculation .deltaCalculation
            (by simp) (by rfl)
      exact atomClaim context .deltaOpen .deltaQuantitativeConclusionOpen
        (by rfl)
          (calculationFromPremises dynamicsFromPremises
            selectedFromPremises).2.2
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveDeltaResult
          [.dynamicsResult, .selectedNnloPotential, .deltaCalculation,
            .deltaIncomplete, .deltaOpen]
          .deltaResult (by decide) (by decide)
      intro premises
      have dynamicsFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .selectedNnloPotential, .deltaCalculation,
            .deltaIncomplete, .deltaOpen]
          premises .dynamicsResult .iteratedDynamicsResult
            (by simp) (by rfl)
      have selectedFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .selectedNnloPotential, .deltaCalculation,
            .deltaIncomplete, .deltaOpen]
          premises .selectedNnloPotential .selectedNnloPotential
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .selectedNnloPotential, .deltaCalculation,
            .deltaIncomplete, .deltaOpen]
          premises .deltaCalculation .deltaCalculation
            (by simp) (by rfl)
      have incompleteFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .selectedNnloPotential, .deltaCalculation,
            .deltaIncomplete, .deltaOpen]
          premises .deltaIncomplete .deltaExtensionIncomplete
            (by simp) (by rfl)
      have openFromPremises :=
        atomOfPremise context
          [.dynamicsResult, .selectedNnloPotential, .deltaCalculation,
            .deltaIncomplete, .deltaOpen]
          premises .deltaOpen .deltaQuantitativeConclusionOpen
            (by simp) (by rfl)
      have resultFromContract :=
        context.framework
          |>.incomplete_delta_extension_retains_qualified_status
            dynamicsFromPremises selectedFromPremises
              calculationFromPremises
      have sameIncomplete :
          resultFromContract.1 = incompleteFromPremises :=
        Subsingleton.elim _ _
      have sameOpen :
          resultFromContract.2.2 = openFromPremises :=
        Subsingleton.elim _ _
      cases sameIncomplete
      cases sameOpen
      exact atomClaim context .deltaResult .deltaResult
        (by rfl) resultFromContract
  · rfl
  · rfl
  · rfl

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext Value)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute))
    (higherOrderRepair :
      context.framework.higherOrderContactsExpectedToRepair .threeDOne) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have expectationClaim :=
    atomClaim context .higherOrderExpectation
      .higherOrderRepairExpectation (by rfl) higherOrderRepair
  apply certifyRoute context .completeScopedResult
    completeRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.retainHigherOrderExpectation, .assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .retainHigherOrderExpectation
        .higherOrderExpectation (by decide) expectationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .assembleCompleteResult
          [.potentialResult, .regulatorResult, .dynamicsResult,
            .calibrationResult, .predictionResult, .deuteronResult,
            .deltaResult, .higherOrderExpectation]
          .completeResult (by decide) (by decide)
      intro premises
      have finiteFromPremises :=
        atomOfPremise context
          [.potentialResult, .regulatorResult, .dynamicsResult,
            .calibrationResult, .predictionResult, .deuteronResult,
            .deltaResult, .higherOrderExpectation]
          premises .potentialResult .finitePotentialResult
            (by simp) (by rfl)
      have regulatedFromPremises :=
        atomOfPremise context
          [.potentialResult, .regulatorResult, .dynamicsResult,
            .calibrationResult, .predictionResult, .deuteronResult,
            .deltaResult, .higherOrderExpectation]
          premises .regulatorResult .regulatedPotentialResult
            (by simp) (by rfl)
      have dynamicsFromPremises :=
        atomOfPremise context
          [.potentialResult, .regulatorResult, .dynamicsResult,
            .calibrationResult, .predictionResult, .deuteronResult,
            .deltaResult, .higherOrderExpectation]
          premises .dynamicsResult .iteratedDynamicsResult
            (by simp) (by rfl)
      have calibrationFromPremises :=
        atomOfPremise context
          [.potentialResult, .regulatorResult, .dynamicsResult,
            .calibrationResult, .predictionResult, .deuteronResult,
            .deltaResult, .higherOrderExpectation]
          premises .calibrationResult .calibrationResult
            (by simp) (by rfl)
      have predictionFromPremises :=
        atomOfPremise context
          [.potentialResult, .regulatorResult, .dynamicsResult,
            .calibrationResult, .predictionResult, .deuteronResult,
            .deltaResult, .higherOrderExpectation]
          premises .predictionResult .predictionResult
            (by simp) (by rfl)
      have deuteronFromPremises :=
        atomOfPremise context
          [.potentialResult, .regulatorResult, .dynamicsResult,
            .calibrationResult, .predictionResult, .deuteronResult,
            .deltaResult, .higherOrderExpectation]
          premises .deuteronResult .deuteronResult
            (by simp) (by rfl)
      have deltaFromPremises :=
        atomOfPremise context
          [.potentialResult, .regulatorResult, .dynamicsResult,
            .calibrationResult, .predictionResult, .deuteronResult,
            .deltaResult, .higherOrderExpectation]
          premises .deltaResult .deltaResult
            (by simp) (by rfl)
      have expectationFromPremises :=
        atomOfPremise context
          [.potentialResult, .regulatorResult, .dynamicsResult,
            .calibrationResult, .predictionResult, .deuteronResult,
            .deltaResult, .higherOrderExpectation]
          premises .higherOrderExpectation .higherOrderRepairExpectation
            (by simp) (by rfl)
      exact atomClaim context .completeResult .completeScopedResult
        (by rfl)
          (context.framework
            |>.established_route_outputs_assemble_complete_scoped_result
              finiteFromPremises regulatedFromPremises
                dynamicsFromPremises calibrationFromPremises
                  predictionFromPremises deuteronFromPremises
                    deltaFromPremises expectationFromPremises)
  · rfl
  · rfl
  · rfl

theorem all_routes_are_semantically_realizable
    (context : SemanticContext Value)
    (setup : context.framework.PotentialInputSetup)
    (potentialCalculation :
      context.framework.FiniteOrderPotentialCalculation)
    (sharp : context.framework.regulatorCompatibleWithSymmetries .sharp)
    (exponential :
      context.framework.regulatorCompatibleWithSymmetries .exponential)
    (regulatorCalculation : context.framework.RegulatorCalculation)
    (dynamicsCalculation :
      context.framework.LippmannSchwingerCalculation)
    (fitCalculation : context.framework.LowPartialWaveFitCalculation)
    (excluded :
      context.framework.targetExcludedFromCalibration
        .lowPartialWaveFit SelectedUncalibratedTarget)
    (parameterFree :
      ¬context.framework.targetRequiresAdditionalContactThrough
        SelectedUncalibratedTarget .nextToNextToLeading)
    (predictionCalculation :
      context.framework.UncalibratedPartialWaveCalculation)
    (deuteronCalculation : context.framework.DeuteronCalculation)
    (selected :
      context.framework.potentialAt .nextToNextToLeading =
        .nextToNextToLeading)
    (deltaCalculation : context.framework.DeltaExtensionCalculation)
    (higherOrderRepair :
      context.framework.higherOrderContactsExpectedToRepair .threeDOne) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have finiteCertificate :=
    finite_potential_route_is_semantically_realized
      context setup potentialCalculation
  have regulatedDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds regulatedPotentialRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.finitePotential]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact finiteCertificate
  have regulatedCertificate :=
    regulated_potential_route_is_semantically_realized
      context regulatedDependencies sharp exponential regulatorCalculation
  have dynamicsDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds iteratedDynamicsRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.finitePotential, .regulatedPotential]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact finiteCertificate
    · exact regulatedCertificate
  have dynamicsCertificate :=
    iterated_dynamics_route_is_semantically_realized
      context dynamicsDependencies dynamicsCalculation
  have calibrationDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds calibrationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.iteratedDynamics, .finitePotential, .regulatedPotential]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact dynamicsCertificate
    · exact finiteCertificate
    · exact regulatedCertificate
  have calibrationCertificate :=
    low_wave_calibration_route_is_semantically_realized
      context calibrationDependencies fitCalculation
  have predictionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds predictionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.iteratedDynamics, .lowWaveCalibration, .finitePotential,
          .regulatedPotential]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact dynamicsCertificate
    · exact calibrationCertificate
    · exact finiteCertificate
    · exact regulatedCertificate
  have predictionCertificate :=
    uncalibrated_prediction_route_is_semantically_realized
      context predictionDependencies excluded parameterFree
        predictionCalculation
  have deuteronDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds deuteronRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.iteratedDynamics, .lowWaveCalibration, .finitePotential,
          .regulatedPotential]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact dynamicsCertificate
    · exact calibrationCertificate
    · exact finiteCertificate
    · exact regulatedCertificate
  have deuteronCertificate :=
    deuteron_assessment_route_is_semantically_realized
      context deuteronDependencies deuteronCalculation
  have deltaDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds deltaRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.iteratedDynamics, .finitePotential, .regulatedPotential]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact dynamicsCertificate
    · exact finiteCertificate
    · exact regulatedCertificate
  have deltaCertificate :=
    delta_assessment_route_is_semantically_realized
      context deltaDependencies selected deltaCalculation
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.finitePotential, .regulatedPotential, .iteratedDynamics,
          .lowWaveCalibration, .uncalibratedPrediction,
          .deuteronAssessment, .deltaAssessment]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact finiteCertificate
    · exact regulatedCertificate
    · exact dynamicsCertificate
    · exact calibrationCertificate
    · exact predictionCertificate
    · exact deuteronCertificate
    · exact deltaCertificate
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized
      context completeDependencies higherOrderRepair
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.finitePotential, .regulatedPotential, .iteratedDynamics,
      .lowWaveCalibration, .uncalibratedPrediction,
      .deuteronAssessment, .deltaAssessment, .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact finiteCertificate
  · exact regulatedCertificate
  · exact dynamicsCertificate
  · exact calibrationCertificate
  · exact predictionCertificate
  · exact deuteronCertificate
  · exact deltaCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext Value)
    (setup : context.framework.PotentialInputSetup)
    (potentialCalculation :
      context.framework.FiniteOrderPotentialCalculation)
    (sharp : context.framework.regulatorCompatibleWithSymmetries .sharp)
    (exponential :
      context.framework.regulatorCompatibleWithSymmetries .exponential)
    (regulatorCalculation : context.framework.RegulatorCalculation)
    (dynamicsCalculation :
      context.framework.LippmannSchwingerCalculation)
    (fitCalculation : context.framework.LowPartialWaveFitCalculation)
    (excluded :
      context.framework.targetExcludedFromCalibration
        .lowPartialWaveFit SelectedUncalibratedTarget)
    (parameterFree :
      ¬context.framework.targetRequiresAdditionalContactThrough
        SelectedUncalibratedTarget .nextToNextToLeading)
    (predictionCalculation :
      context.framework.UncalibratedPartialWaveCalculation)
    (deuteronCalculation : context.framework.DeuteronCalculation)
    (selected :
      context.framework.potentialAt .nextToNextToLeading =
        .nextToNextToLeading)
    (deltaCalculation : context.framework.DeltaExtensionCalculation)
    (higherOrderRepair :
      context.framework.higherOrderContactsExpectedToRepair .threeDOne) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context setup potentialCalculation
    sharp exponential regulatorCalculation dynamicsCalculation
      fitCalculation excluded parameterFree predictionCalculation
        deuteronCalculation selected deltaCalculation higherOrderRepair

end SemanticContext

end PhysicsLogic.Papers.EpelbaumGloeckleMeissner1999
