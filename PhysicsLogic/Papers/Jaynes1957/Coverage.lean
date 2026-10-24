import PhysicsLogic.Logic.Semantics
import PhysicsLogic.Papers.Jaynes1957
import PhysicsLogic.Papers.Jaynes1957.SourceMap

/-!
# Jaynes 1957 Semantic Coverage

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every declared route is certified against a substantive theorem
in `PhysicsLogic.Papers.Jaynes1957`.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace PhysicsLogic.Papers.Jaynes1957

open PhysicsLogic.Logic

structure SemanticContext (T : Jaynes1957Types) where
  framework : JaynesFramework T

namespace SemanticContext

variable {T : Jaynes1957Types}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .maximumEntropySetup => context.framework.MaximumEntropySetup
  | .maximumEntropyConstraintFormula =>
      context.framework.EquationsTwoOneAndTwoConstraintFormulaAt
  | .shannonUniquenessCalculation =>
      context.framework.ShannonUniquenessCalculation
  | .shannonEntropyFormula =>
      context.framework.EquationTwoThreeShannonEntropyFormulaAt
  | .constrainedOptimizationCalculation =>
      context.framework.ConstrainedMaximumEntropyCalculation
  | .maximumEntropyResult =>
      context.framework.MaximumEntropyInferenceResult
  | .canonicalSetup => context.framework.CanonicalInferenceSetup
  | .canonicalCalculation => context.framework.CanonicalPartitionCalculation
  | .canonicalFormula =>
      context.framework.EquationsTwoFourSixAndSevenCanonicalFormulaAt
  | .canonicalScope => context.framework.CanonicalInferenceScope
  | .canonicalResult => context.framework.CanonicalInferenceResult
  | .macroscopicSetup => context.framework.MacroscopicPredictionSetup
  | .broadDistributionAssessment =>
      context.framework.BroadDistributionAssessment
  | .macroscopicUniformityBridge =>
      context.framework.MacroscopicUniformityBridge
  | .sharpFailureAssessment =>
      context.framework.SharpPredictionFailureAssessment
  | .macroscopicResult => context.framework.MacroscopicPredictionResult
  | .conjugacySetup => context.framework.GeneralizedConjugacySetup
  | .conjugacyCalculation =>
      context.framework.GeneralizedConjugacyCalculation
  | .thermometerSetup => context.framework.ThermometerSetup
  | .thermometerFactorization =>
      context.framework.ThermometerFactorizationCalculation
  | .entropyDictionary =>
      context.framework.ThermodynamicEntropyDictionaryCalculation
  | .thermodynamicResult =>
      context.framework.ThermodynamicDictionaryResult
  | .polarizationSetup => context.framework.RotationalPolarizationSetup
  | .polarizationCalculation =>
      context.framework.RotationalPolarizationCalculation
  | .polarizationMechanismScope =>
      ¬context.framework.microscopicPolarizationMechanismSpecified
        context.framework.selectedSystem
  | .polarizationResult => context.framework.RotationalPolarizationResult
  | .densityMatrixSetup =>
      context.framework.DensityMatrixRepresentationSetup
  | .densityPredictionCalculation =>
      context.framework.DensityMatrixPredictionCalculation
  | .candidateArrayProbabilityCalculation =>
      context.framework.CandidateArrayProbabilityCalculation
  | .orthogonalEntropyCalculation =>
      context.framework.OrthogonalArrayEntropyCalculation
  | .densityMatrixResult =>
      context.framework.DensityMatrixRepresentationResult
  | .complementaritySetup =>
      context.framework.StatisticalComplementaritySetup
  | .complementarityArgument =>
      context.framework.StatisticalComplementarityArgument
  | .complementarityResult =>
      context.framework.StatisticalComplementarityResult
  | .quantumMaximumEntropySetup =>
      context.framework.QuantumMaximumEntropySetup
  | .quantumMaximumEntropyCalculation =>
      context.framework.QuantumMaximumEntropyCalculation
  | .quantumMaximumEntropyResult =>
      context.framework.QuantumMaximumEntropyResult
  | .unitarySetup => context.framework.UnitaryEvolutionSetup
  | .unitaryEntropyCalculation => context.framework.UnitaryEntropyCalculation
  | .informationDiscardingSetup =>
      context.framework.InformationDiscardingSetup
  | .subjectiveHCalculation =>
      context.framework.SubjectiveHTheoremCalculation
  | .informationLossInterpretation =>
      context.framework.InformationLossInterpretation
  | .informationLossResult => context.framework.InformationLossResult
  | .informationGameSetup => context.framework.InformationGameSetup
  | .informationTransferOrder =>
      context.framework.entropyOrderFollowsInformationTransfer
        context.framework.initialTime context.framework.transferTime
  | .informationGameResult => context.framework.InformationGameResult
  | .stepRelaxationSetup => context.framework.StepRelaxationSetup
  | .stepRelaxationCalculation => context.framework.StepRelaxationCalculation
  | .stepThermalScope => context.framework.StepRelaxationThermalScope
  | .stepRelaxationResult => context.framework.StepRelaxationResult
  | .exactHistoryDependence => context.framework.ExactHistoryDependence
  | .stochasticMarkovSetup => context.framework.StochasticMarkovSetup
  | .markovCalculation => context.framework.MarkovApproximationCalculation
  | .markovResult => context.framework.MarkovApproximationResult
  | .dephasingSetup => context.framework.ExactDephasingSetup
  | .exactDephasingCalculation =>
      context.framework.ExactDephasingCalculation
  | .resetComparison => context.framework.CorrelationResetComparison
  | .dephasingResult => context.framework.ExactDephasingResult
  | .perturbativeRateSetup => context.framework.PerturbativeRateSetup
  | .semiclassicalRateCalculation =>
      context.framework.SemiclassicalRateCalculation
  | .quantumBathSetup => context.framework.QuantumBathApproximationSetup
  | .quantumBathCalculation =>
      context.framework.QuantumBathApproximationCalculation
  | .quantumBathScope => context.framework.QuantumBathScopeAssessment
  | .perturbativeRateResult => context.framework.PerturbativeRateResult
  | .reducedPredictionSetup => context.framework.ReducedPredictionSetup
  | .reducedMeanCalculation => context.framework.ReducedMeanCalculation
  | .reducedReliabilityScope => context.framework.ReducedReliabilityScope
  | .reducedPredictionResult => context.framework.ReducedPredictionResult
  | .completeResult => context.framework.CompleteJaynesResult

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

theorem maximum_entropy_inference_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MaximumEntropySetup)
    (constraintFormula :
      context.framework.EquationsTwoOneAndTwoConstraintFormulaAt)
    (uniqueness : context.framework.ShannonUniquenessCalculation)
    (optimization : context.framework.ConstrainedMaximumEntropyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .maximumEntropyInference := by
  have setupClaim :=
    atomClaim context .maxSetup .maximumEntropySetup (by rfl) setup
  have constraintFormulaClaim :=
    atomClaim context .maxConstraintFormula
      .maximumEntropyConstraintFormula (by rfl) constraintFormula
  have uniquenessClaim :=
    atomClaim context .shannonCalculation .shannonUniquenessCalculation
      (by rfl) uniqueness
  have optimizationClaim :=
    atomClaim context .optimizationCalculation
      .constrainedOptimizationCalculation (by rfl) optimization
  have stepsSound :
      argument.StepsSound context.interpretAtom maximumEntropyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMaximumEntropySetup, .stateMaximumEntropyConstraintFormula,
        .supplyShannonCalculation, .deriveShannonEntropyFormula,
        .supplyOptimizationCalculation, .deriveMaximumEntropyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMaximumEntropySetup
        .maxSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .stateMaximumEntropyConstraintFormula .maxConstraintFormula
        (by decide) constraintFormulaClaim
    · exact certifyPremiseFreeStep context .supplyShannonCalculation
        .shannonCalculation (by decide) uniquenessClaim
    · apply certifyPremiseAwareStep context .deriveShannonEntropyFormula
        [.maxSetup, .shannonCalculation] .shannonEntropyFormula (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.maxSetup, .shannonCalculation]
          premises .maxSetup .maximumEntropySetup (by simp) (by rfl)
      have uniquenessFromPremises :=
        atomOfPremise context [.maxSetup, .shannonCalculation]
          premises .shannonCalculation .shannonUniquenessCalculation
            (by simp) (by rfl)
      exact atomClaim context .shannonEntropyFormula .shannonEntropyFormula
        (by rfl)
          (context.framework
            |>.shannon_uniqueness_retains_equation_two_three
              setupFromPremises uniquenessFromPremises)
    · exact certifyPremiseFreeStep context .supplyOptimizationCalculation
        .optimizationCalculation (by decide) optimizationClaim
    · apply certifyPremiseAwareStep context .deriveMaximumEntropyResult
        [.maxSetup, .maxConstraintFormula, .shannonCalculation,
          .shannonEntropyFormula, .optimizationCalculation]
        .maxResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.maxSetup, .maxConstraintFormula, .shannonCalculation,
            .shannonEntropyFormula, .optimizationCalculation]
          premises .maxSetup .maximumEntropySetup (by simp) (by rfl)
      have constraintFormulaFromPremises :=
        atomOfPremise context
          [.maxSetup, .maxConstraintFormula, .shannonCalculation,
            .shannonEntropyFormula, .optimizationCalculation]
          premises .maxConstraintFormula .maximumEntropyConstraintFormula
            (by simp) (by rfl)
      have uniquenessFromPremises :=
        atomOfPremise context
          [.maxSetup, .maxConstraintFormula, .shannonCalculation,
            .shannonEntropyFormula, .optimizationCalculation]
          premises .shannonCalculation .shannonUniquenessCalculation
            (by simp) (by rfl)
      have shannonFormulaFromPremises :=
        atomOfPremise context
          [.maxSetup, .maxConstraintFormula, .shannonCalculation,
            .shannonEntropyFormula, .optimizationCalculation]
          premises .shannonEntropyFormula .shannonEntropyFormula
            (by simp) (by rfl)
      have optimizationFromPremises :=
        atomOfPremise context
          [.maxSetup, .maxConstraintFormula, .shannonCalculation,
            .shannonEntropyFormula, .optimizationCalculation]
          premises .optimizationCalculation
            .constrainedOptimizationCalculation (by simp) (by rfl)
      exact atomClaim context .maxResult .maximumEntropyResult
        (by rfl)
          (context.framework
            |>.shannon_consistency_and_constrained_optimization_establish_maximum_entropy_inference
              setupFromPremises constraintFormulaFromPremises
                shannonFormulaFromPremises uniquenessFromPremises
                  optimizationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds maximumEntropyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .maximumEntropyInference maximumEntropyRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem canonical_inference_route_is_semantically_realized
    (context : SemanticContext T)
    (maximumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maximumEntropyInference)
    (energyLevels :
      context.framework.energyLevelsEnumerated
        context.framework.selectedSystem)
    (energyEnumeration :
      context.framework.energyStateEnumerationAt
        context.framework.enumeratedEnergyStates
        context.framework.selectedSystem)
    (meanEnergy :
      context.framework.meanEnergyConstrained
        context.framework.selectedInformation context.framework.selectedEnergy)
    (calculation : context.framework.CanonicalPartitionCalculation)
    (scope : context.framework.CanonicalInferenceScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalInference := by
  have calculationClaim :=
    atomClaim context .canonicalCalculation .canonicalCalculation
      (by rfl) calculation
  have scopeClaim :=
    atomClaim context .canonicalScope .canonicalScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom canonicalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCanonicalSetup, .supplyCanonicalCalculation,
        .deriveCanonicalFormula, .retainCanonicalScope, .deriveCanonicalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateCanonicalSetup
        [.maxResult] .canonicalSetup (by decide)
      intro premises
      have maximumFromPremises :=
        atomOfPremise context [.maxResult] premises .maxResult
          .maximumEntropyResult (by simp) (by rfl)
      exact atomClaim context .canonicalSetup .canonicalSetup (by rfl)
        ⟨maximumFromPremises, energyLevels, energyEnumeration, meanEnergy⟩
    · exact certifyPremiseFreeStep context .supplyCanonicalCalculation
        .canonicalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveCanonicalFormula
        [.canonicalSetup, .canonicalCalculation]
        .canonicalFormula (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.canonicalSetup, .canonicalCalculation]
          premises .canonicalSetup .canonicalSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.canonicalSetup, .canonicalCalculation]
          premises .canonicalCalculation .canonicalCalculation
            (by simp) (by rfl)
      exact atomClaim context .canonicalFormula .canonicalFormula
        (by rfl)
          (context.framework
            |>.canonical_calculation_retains_equations_two_four_six_and_seven
              setupFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .retainCanonicalScope
        .canonicalScope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .deriveCanonicalResult
        [.canonicalSetup, .canonicalCalculation, .canonicalFormula,
          .canonicalScope]
        .canonicalResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.canonicalSetup, .canonicalCalculation, .canonicalFormula,
            .canonicalScope]
          premises .canonicalSetup .canonicalSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.canonicalSetup, .canonicalCalculation, .canonicalFormula,
            .canonicalScope]
          premises .canonicalCalculation .canonicalCalculation
            (by simp) (by rfl)
      have formulaFromPremises :=
        atomOfPremise context
          [.canonicalSetup, .canonicalCalculation, .canonicalFormula,
            .canonicalScope]
          premises .canonicalFormula .canonicalFormula
            (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context
          [.canonicalSetup, .canonicalCalculation, .canonicalFormula,
            .canonicalScope]
          premises .canonicalScope .canonicalScope (by simp) (by rfl)
      exact atomClaim context .canonicalResult .canonicalResult
        (by rfl)
          (context.framework
            |>.energy_enumeration_and_maximum_entropy_yield_scoped_canonical_inference
              setupFromPremises calculationFromPremises scopeFromPremises
                formulaFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds canonicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.maximumEntropyInference]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact maximumCertificate
  exact
    certifyRoute context .canonicalInference canonicalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem macroscopic_prediction_route_is_semantically_realized
    (context : SemanticContext T)
    (maximumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maximumEntropyInference)
    (prediction :
      context.framework.predictsFrom context.framework.selectedAssignment
        context.framework.selectedObservable context.framework.selectedPrediction)
    (sharp :
      context.framework.distributionSharpFor
        context.framework.selectedAssignment context.framework.selectedObservable)
    (broad : context.framework.BroadDistributionAssessment)
    (uniformity : context.framework.MacroscopicUniformityBridge)
    (failure : context.framework.SharpPredictionFailureAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .macroscopicPrediction := by
  have broadClaim :=
    atomClaim context .broadAssessment .broadDistributionAssessment
      (by rfl) broad
  have uniformityClaim :=
    atomClaim context .uniformityBridge .macroscopicUniformityBridge
      (by rfl) uniformity
  have failureClaim :=
    atomClaim context .failureAssessment .sharpFailureAssessment
      (by rfl) failure
  have stepsSound :
      argument.StepsSound context.interpretAtom macroscopicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMacroscopicSetup, .assessBroadDistribution,
        .supplyUniformityBridge, .assessSharpFailure,
        .deriveMacroscopicResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateMacroscopicSetup
        [.maxResult] .macroSetup (by decide)
      intro premises
      have maximumFromPremises :=
        atomOfPremise context [.maxResult] premises .maxResult
          .maximumEntropyResult (by simp) (by rfl)
      exact atomClaim context .macroSetup .macroscopicSetup (by rfl)
        ⟨maximumFromPremises, prediction, sharp⟩
    · exact certifyPremiseFreeStep context .assessBroadDistribution
        .broadAssessment (by decide) broadClaim
    · exact certifyPremiseFreeStep context .supplyUniformityBridge
        .uniformityBridge (by decide) uniformityClaim
    · exact certifyPremiseFreeStep context .assessSharpFailure
        .failureAssessment (by decide) failureClaim
    · apply certifyPremiseAwareStep context .deriveMacroscopicResult
        [.macroSetup, .broadAssessment, .uniformityBridge, .failureAssessment]
        .macroResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.macroSetup, .broadAssessment, .uniformityBridge,
            .failureAssessment]
          premises .macroSetup .macroscopicSetup (by simp) (by rfl)
      have broadFromPremises :=
        atomOfPremise context
          [.macroSetup, .broadAssessment, .uniformityBridge,
            .failureAssessment]
          premises .broadAssessment .broadDistributionAssessment
            (by simp) (by rfl)
      have uniformityFromPremises :=
        atomOfPremise context
          [.macroSetup, .broadAssessment, .uniformityBridge,
            .failureAssessment]
          premises .uniformityBridge .macroscopicUniformityBridge
            (by simp) (by rfl)
      have failureFromPremises :=
        atomOfPremise context
          [.macroSetup, .broadAssessment, .uniformityBridge,
            .failureAssessment]
          premises .failureAssessment .sharpFailureAssessment
            (by simp) (by rfl)
      exact atomClaim context .macroResult .macroscopicResult
        (by rfl)
          (context.framework
            |>.sharp_prediction_requires_uniformity_and_failure_diagnoses_physical_enumeration
              setupFromPremises broadFromPremises uniformityFromPremises
                failureFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds macroscopicRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.maximumEntropyInference]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact maximumCertificate
  exact
    certifyRoute context .macroscopicPrediction macroscopicRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem thermodynamic_dictionary_route_is_semantically_realized
    (context : SemanticContext T)
    (maximumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maximumEntropyInference)
    (canonicalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalInference)
    (constraintKnown :
      context.framework.constraintKnown context.framework.selectedInformation
        context.framework.selectedConstraint)
    (quantityIsEnergy :
      context.framework.selectedQuantityIsEnergy
        context.framework.selectedQuantity context.framework.selectedEnergy)
    (bath : context.framework.heatBathConditions context.framework.selectedBath)
    (contact :
      context.framework.thermalContact context.framework.selectedSystem
        context.framework.selectedBath)
    (weak :
      context.framework.weakInteraction context.framework.selectedSystem
        context.framework.selectedBath)
    (energyOnly :
      context.framework.onlyEnergyTransferred context.framework.selectedSystem
        context.framework.selectedBath)
    (calibrated :
      context.framework.thermometerCalibrated context.framework.selectedBath
        context.framework.selectedTemperature)
    (conjugacy : context.framework.GeneralizedConjugacyCalculation)
    (factorization : context.framework.ThermometerFactorizationCalculation)
    (dictionary : context.framework.ThermodynamicEntropyDictionaryCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermodynamicDictionary := by
  have conjugacyClaim :=
    atomClaim context .conjugacyCalculation .conjugacyCalculation
      (by rfl) conjugacy
  have factorizationClaim :=
    atomClaim context .factorizationCalculation .thermometerFactorization
      (by rfl) factorization
  have dictionaryClaim :=
    atomClaim context .entropyDictionary .entropyDictionary
      (by rfl) dictionary
  have stepsSound :
      argument.StepsSound context.interpretAtom thermodynamicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateConjugacySetup, .supplyConjugacyCalculation,
        .stateThermometerSetup, .supplyFactorizationCalculation,
        .supplyEntropyDictionary, .deriveThermodynamicResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateConjugacySetup
        [.maxResult] .conjugacySetup (by decide)
      intro premises
      have maximumFromPremises :=
        atomOfPremise context [.maxResult] premises .maxResult
          .maximumEntropyResult (by simp) (by rfl)
      exact atomClaim context .conjugacySetup .conjugacySetup
        (by rfl) ⟨maximumFromPremises, constraintKnown⟩
    · exact certifyPremiseFreeStep context .supplyConjugacyCalculation
        .conjugacyCalculation (by decide) conjugacyClaim
    · apply certifyPremiseAwareStep context .stateThermometerSetup
        [.canonicalResult] .thermometerSetup (by decide)
      intro premises
      have canonicalFromPremises :=
        atomOfPremise context [.canonicalResult] premises .canonicalResult
          .canonicalResult (by simp) (by rfl)
      exact atomClaim context .thermometerSetup .thermometerSetup
        (by rfl)
          ⟨canonicalFromPremises, quantityIsEnergy, bath, contact, weak,
            energyOnly, calibrated⟩
    · exact certifyPremiseFreeStep context .supplyFactorizationCalculation
        .factorizationCalculation (by decide) factorizationClaim
    · exact certifyPremiseFreeStep context .supplyEntropyDictionary
        .entropyDictionary (by decide) dictionaryClaim
    · apply certifyPremiseAwareStep context .deriveThermodynamicResult
        [.conjugacySetup, .conjugacyCalculation, .thermometerSetup,
          .factorizationCalculation, .entropyDictionary]
        .thermodynamicResult (by decide)
      intro premises
      have conjugacySetupFromPremises :=
        atomOfPremise context
          [.conjugacySetup, .conjugacyCalculation, .thermometerSetup,
            .factorizationCalculation, .entropyDictionary]
          premises .conjugacySetup .conjugacySetup (by simp) (by rfl)
      have conjugacyFromPremises :=
        atomOfPremise context
          [.conjugacySetup, .conjugacyCalculation, .thermometerSetup,
            .factorizationCalculation, .entropyDictionary]
          premises .conjugacyCalculation .conjugacyCalculation
            (by simp) (by rfl)
      have thermometerSetupFromPremises :=
        atomOfPremise context
          [.conjugacySetup, .conjugacyCalculation, .thermometerSetup,
            .factorizationCalculation, .entropyDictionary]
          premises .thermometerSetup .thermometerSetup
            (by simp) (by rfl)
      have factorizationFromPremises :=
        atomOfPremise context
          [.conjugacySetup, .conjugacyCalculation, .thermometerSetup,
            .factorizationCalculation, .entropyDictionary]
          premises .factorizationCalculation .thermometerFactorization
            (by simp) (by rfl)
      have dictionaryFromPremises :=
        atomOfPremise context
          [.conjugacySetup, .conjugacyCalculation, .thermometerSetup,
            .factorizationCalculation, .entropyDictionary]
          premises .entropyDictionary .entropyDictionary
            (by simp) (by rfl)
      exact atomClaim context .thermodynamicResult .thermodynamicResult
        (by rfl)
          (context.framework
            |>.heat_bath_factorization_supplies_the_thermodynamic_dictionary
              conjugacySetupFromPremises conjugacyFromPremises
                thermometerSetupFromPremises factorizationFromPremises
                  dictionaryFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermodynamicRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.maximumEntropyInference, .canonicalInference]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact maximumCertificate
    · exact canonicalCertificate
  exact
    certifyRoute context .thermodynamicDictionary thermodynamicRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem rotational_polarization_route_is_semantically_realized
    (context : SemanticContext T)
    (maximumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maximumEntropyInference)
    (canonicalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalInference)
    (thermodynamicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thermodynamicDictionary)
    (exchange :
      context.framework.angularMomentumExchangeOnly
        context.framework.selectedSystem context.framework.selectedBath)
    (rotation :
      context.framework.bathRotatesAt context.framework.selectedBath
        context.framework.selectedAngularVelocity)
    (calculation : context.framework.RotationalPolarizationCalculation)
    (scope :
      ¬context.framework.microscopicPolarizationMechanismSpecified
        context.framework.selectedSystem) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rotationalPolarization := by
  have calculationClaim :=
    atomClaim context .polarizationCalculation .polarizationCalculation
      (by rfl) calculation
  have scopeClaim :=
    atomClaim context .polarizationScope .polarizationMechanismScope
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom polarizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePolarizationSetup, .supplyPolarizationCalculation,
        .retainPolarizationScope, .derivePolarizationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .statePolarizationSetup
        [.thermodynamicResult] .polarizationSetup (by decide)
      intro premises
      have thermodynamicFromPremises :=
        atomOfPremise context [.thermodynamicResult] premises
          .thermodynamicResult .thermodynamicResult (by simp) (by rfl)
      exact atomClaim context .polarizationSetup .polarizationSetup
        (by rfl) ⟨thermodynamicFromPremises, exchange, rotation⟩
    · exact certifyPremiseFreeStep context .supplyPolarizationCalculation
        .polarizationCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .retainPolarizationScope
        .polarizationScope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .derivePolarizationResult
        [.polarizationSetup, .polarizationCalculation, .polarizationScope]
        .polarizationResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.polarizationSetup, .polarizationCalculation,
            .polarizationScope]
          premises .polarizationSetup .polarizationSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.polarizationSetup, .polarizationCalculation,
            .polarizationScope]
          premises .polarizationCalculation .polarizationCalculation
            (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context
          [.polarizationSetup, .polarizationCalculation,
            .polarizationScope]
          premises .polarizationScope .polarizationMechanismScope
            (by simp) (by rfl)
      exact atomClaim context .polarizationResult .polarizationResult
        (by rfl)
          (context.framework
            |>.angular_momentum_bath_calculation_yields_scoped_rotation_polarization
              setupFromPremises calculationFromPremises scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds polarizationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.thermodynamicDictionary, .maximumEntropyInference,
        .canonicalInference]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact thermodynamicCertificate
    · exact maximumCertificate
    · exact canonicalCertificate
  exact
    certifyRoute context .rotationalPolarization polarizationRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem density_matrix_representation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.DensityMatrixRepresentationSetup)
    (prediction : context.framework.DensityMatrixPredictionCalculation)
    (candidate : context.framework.CandidateArrayProbabilityCalculation)
    (entropy : context.framework.OrthogonalArrayEntropyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .densityMatrixRepresentation := by
  have setupClaim :=
    atomClaim context .densitySetup .densityMatrixSetup (by rfl) setup
  have predictionClaim :=
    atomClaim context .densityPrediction .densityPredictionCalculation
      (by rfl) prediction
  have candidateClaim :=
    atomClaim context .candidateArrayProbability
      .candidateArrayProbabilityCalculation (by rfl) candidate
  have entropyClaim :=
    atomClaim context .orthogonalEntropy .orthogonalEntropyCalculation
      (by rfl) entropy
  have stepsSound :
      argument.StepsSound context.interpretAtom densityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDensitySetup, .supplyDensityPrediction,
        .calculateCandidateArrayProbability, .supplyOrthogonalEntropy,
        .deriveDensityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDensitySetup
        .densitySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyDensityPrediction
        .densityPrediction (by decide) predictionClaim
    · exact certifyPremiseFreeStep context
        .calculateCandidateArrayProbability .candidateArrayProbability
          (by decide) candidateClaim
    · exact certifyPremiseFreeStep context .supplyOrthogonalEntropy
        .orthogonalEntropy (by decide) entropyClaim
    · apply certifyPremiseAwareStep context .deriveDensityResult
        [.densitySetup, .densityPrediction, .candidateArrayProbability,
          .orthogonalEntropy]
        .densityResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.densitySetup, .densityPrediction, .candidateArrayProbability,
            .orthogonalEntropy]
          premises .densitySetup .densityMatrixSetup (by simp) (by rfl)
      have predictionFromPremises :=
        atomOfPremise context
          [.densitySetup, .densityPrediction, .candidateArrayProbability,
            .orthogonalEntropy]
          premises .densityPrediction .densityPredictionCalculation
            (by simp) (by rfl)
      have candidateFromPremises :=
        atomOfPremise context
          [.densitySetup, .densityPrediction, .candidateArrayProbability,
            .orthogonalEntropy]
          premises .candidateArrayProbability
            .candidateArrayProbabilityCalculation (by simp) (by rfl)
      have entropyFromPremises :=
        atomOfPremise context
          [.densitySetup, .densityPrediction, .candidateArrayProbability,
            .orthogonalEntropy]
          premises .orthogonalEntropy .orthogonalEntropyCalculation
            (by simp) (by rfl)
      exact atomClaim context .densityResult .densityMatrixResult
        (by rfl)
          (context.framework
            |>.array_equivalence_and_entropy_minimization_establish_density_matrix_semantics
              setupFromPremises predictionFromPremises
                candidateFromPremises entropyFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds densityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .densityMatrixRepresentation densityRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem statistical_complementarity_route_is_semantically_realized
    (context : SemanticContext T)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityMatrixRepresentation)
    (sufficient :
      context.framework.densitySufficientFor context.framework.selectedDensity
        context.framework.singleSystemExperiment)
    (complete :
      context.framework.densityCompleteFor context.framework.completeDensity
        context.framework.selectedSystem)
    (paperArgument : context.framework.StatisticalComplementarityArgument) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .statisticalComplementarity := by
  have argumentClaim :=
    atomClaim context .complementarityArgument .complementarityArgument
      (by rfl) paperArgument
  have stepsSound :
      argument.StepsSound context.interpretAtom complementarityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateComplementaritySetup, .supplyComplementarityArgument,
        .deriveComplementarityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateComplementaritySetup
        [.densityResult] .complementaritySetup (by decide)
      intro premises
      have densityFromPremises :=
        atomOfPremise context [.densityResult] premises .densityResult
          .densityMatrixResult (by simp) (by rfl)
      exact atomClaim context .complementaritySetup .complementaritySetup
        (by rfl) ⟨densityFromPremises, sufficient, complete⟩
    · exact certifyPremiseFreeStep context .supplyComplementarityArgument
        .complementarityArgument (by decide) argumentClaim
    · apply certifyPremiseAwareStep context .deriveComplementarityResult
        [.complementaritySetup, .complementarityArgument]
        .complementarityResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.complementaritySetup, .complementarityArgument]
          premises .complementaritySetup .complementaritySetup
            (by simp) (by rfl)
      have argumentFromPremises :=
        atomOfPremise context
          [.complementaritySetup, .complementarityArgument]
          premises .complementarityArgument .complementarityArgument
            (by simp) (by rfl)
      exact atomClaim context .complementarityResult .complementarityResult
        (by rfl)
          (context.framework
            |>.restricted_verifiability_and_complete_prediction_are_statistically_complementary
              setupFromPremises argumentFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds complementarityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.densityMatrixRepresentation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact densityCertificate
  exact
    certifyRoute context .statisticalComplementarity complementarityRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem quantum_maximum_entropy_route_is_semantically_realized
    (context : SemanticContext T)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityMatrixRepresentation)
    (firstKnown :
      context.framework.operatorExpectationKnown
        context.framework.selectedInformation context.framework.selectedOperator)
    (secondKnown :
      context.framework.operatorExpectationKnown
        context.framework.selectedInformation context.framework.secondOperator)
    (noncommuting :
      context.framework.operatorsNeedNotCommute
        context.framework.selectedOperator context.framework.secondOperator)
    (calculation : context.framework.QuantumMaximumEntropyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantumMaximumEntropy := by
  have calculationClaim :=
    atomClaim context .quantumCalculation .quantumMaximumEntropyCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom quantumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateQuantumSetup, .supplyQuantumCalculation, .deriveQuantumResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateQuantumSetup
        [.densityResult] .quantumSetup (by decide)
      intro premises
      have densityFromPremises :=
        atomOfPremise context [.densityResult] premises .densityResult
          .densityMatrixResult (by simp) (by rfl)
      exact atomClaim context .quantumSetup .quantumMaximumEntropySetup
        (by rfl)
          ⟨densityFromPremises, firstKnown, secondKnown, noncommuting⟩
    · exact certifyPremiseFreeStep context .supplyQuantumCalculation
        .quantumCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveQuantumResult
        [.quantumSetup, .quantumCalculation]
        .quantumResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.quantumSetup, .quantumCalculation]
          premises .quantumSetup .quantumMaximumEntropySetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.quantumSetup, .quantumCalculation]
          premises .quantumCalculation .quantumMaximumEntropyCalculation
            (by simp) (by rfl)
      exact atomClaim context .quantumResult .quantumMaximumEntropyResult
        (by rfl)
          (context.framework
            |>.constrained_density_matrix_maximization_handles_noncommuting_information
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quantumRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.densityMatrixRepresentation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact densityCertificate
  exact
    certifyRoute context .quantumMaximumEntropy quantumRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem information_loss_route_is_semantically_realized
    (context : SemanticContext T)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityMatrixRepresentation)
    (unitary :
      context.framework.transformationUnitary
        context.framework.unitaryTransformation)
    (unitaryTransforms :
      context.framework.transforms context.framework.unitaryTransformation
        context.framework.selectedDensity
          context.framework.unitarilyEvolvedDensity)
    (removal :
      context.framework.removesCoherences context.framework.mixtureTransformation ∨
        context.framework.removesCorrelations
          context.framework.mixtureTransformation)
    (unknown :
      context.framework.unknownPerturbationMixture
        context.framework.mixtureTransformation
          context.framework.selectedPerturbation)
    (mixtureTransforms :
      context.framework.transforms context.framework.mixtureTransformation
        context.framework.selectedDensity context.framework.mixedDensity)
    (unitaryCalculation : context.framework.UnitaryEntropyCalculation)
    (hCalculation : context.framework.SubjectiveHTheoremCalculation)
    (interpretation : context.framework.InformationLossInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .informationLoss := by
  have unitaryCalculationClaim :=
    atomClaim context .unitaryCalculation .unitaryEntropyCalculation
      (by rfl) unitaryCalculation
  have hCalculationClaim :=
    atomClaim context .hCalculation .subjectiveHCalculation
      (by rfl) hCalculation
  have interpretationClaim :=
    atomClaim context .lossInterpretation .informationLossInterpretation
      (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom informationLossRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateUnitarySetup, .supplyUnitaryCalculation,
        .stateDiscardingSetup, .supplyHCalculation,
        .retainLossInterpretation, .deriveLossResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateUnitarySetup
        [.densityResult] .unitarySetup (by decide)
      intro premises
      have densityFromPremises :=
        atomOfPremise context [.densityResult] premises .densityResult
          .densityMatrixResult (by simp) (by rfl)
      exact atomClaim context .unitarySetup .unitarySetup (by rfl)
        ⟨densityFromPremises, unitary, unitaryTransforms⟩
    · exact certifyPremiseFreeStep context .supplyUnitaryCalculation
        .unitaryCalculation (by decide) unitaryCalculationClaim
    · apply certifyPremiseAwareStep context .stateDiscardingSetup
        [.densityResult] .discardingSetup (by decide)
      intro premises
      have densityFromPremises :=
        atomOfPremise context [.densityResult] premises .densityResult
          .densityMatrixResult (by simp) (by rfl)
      exact atomClaim context .discardingSetup .informationDiscardingSetup
        (by rfl)
          ⟨densityFromPremises, removal, unknown, mixtureTransforms⟩
    · exact certifyPremiseFreeStep context .supplyHCalculation
        .hCalculation (by decide) hCalculationClaim
    · exact certifyPremiseFreeStep context .retainLossInterpretation
        .lossInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context .deriveLossResult
        [.unitarySetup, .unitaryCalculation, .discardingSetup,
          .hCalculation, .lossInterpretation]
        .lossResult (by decide)
      intro premises
      have unitarySetupFromPremises :=
        atomOfPremise context
          [.unitarySetup, .unitaryCalculation, .discardingSetup,
            .hCalculation, .lossInterpretation]
          premises .unitarySetup .unitarySetup (by simp) (by rfl)
      have unitaryCalculationFromPremises :=
        atomOfPremise context
          [.unitarySetup, .unitaryCalculation, .discardingSetup,
            .hCalculation, .lossInterpretation]
          premises .unitaryCalculation .unitaryEntropyCalculation
            (by simp) (by rfl)
      have discardingSetupFromPremises :=
        atomOfPremise context
          [.unitarySetup, .unitaryCalculation, .discardingSetup,
            .hCalculation, .lossInterpretation]
          premises .discardingSetup .informationDiscardingSetup
            (by simp) (by rfl)
      have hCalculationFromPremises :=
        atomOfPremise context
          [.unitarySetup, .unitaryCalculation, .discardingSetup,
            .hCalculation, .lossInterpretation]
          premises .hCalculation .subjectiveHCalculation
            (by simp) (by rfl)
      have interpretationFromPremises :=
        atomOfPremise context
          [.unitarySetup, .unitaryCalculation, .discardingSetup,
            .hCalculation, .lossInterpretation]
          premises .lossInterpretation .informationLossInterpretation
            (by simp) (by rfl)
      exact atomClaim context .lossResult .informationLossResult
        (by rfl)
          (context.framework
            |>.unitary_preservation_and_unknown_perturbations_yield_subjective_H_scope
              unitarySetupFromPremises unitaryCalculationFromPremises
                discardingSetupFromPremises hCalculationFromPremises
                  interpretationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds informationLossRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.densityMatrixRepresentation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact densityCertificate
  exact
    certifyRoute context .informationLoss informationLossRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem information_game_route_is_semantically_realized
    (context : SemanticContext T)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityMatrixRepresentation)
    (lossCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationLoss)
    (witness :
      context.framework.temporalPrediction.InformationGameWitness
        context.framework.selectedDensity context.framework.transferTime)
    (transferOrder :
      context.framework.entropyOrderFollowsInformationTransfer
        context.framework.initialTime context.framework.transferTime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .informationGame := by
  have transferOrderClaim :=
    atomClaim context .transferOrder .informationTransferOrder
      (by rfl) transferOrder
  have stepsSound :
      argument.StepsSound context.interpretAtom informationGameRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGameSetup, .retainTransferOrder, .deriveGameResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateGameSetup
        [.lossResult] .gameSetup (by decide)
      intro premises
      have lossFromPremises :=
        atomOfPremise context [.lossResult] premises .lossResult
          .informationLossResult (by simp) (by rfl)
      exact atomClaim context .gameSetup .informationGameSetup
        (by rfl) ⟨lossFromPremises, witness⟩
    · exact certifyPremiseFreeStep context .retainTransferOrder
        .transferOrder (by decide) transferOrderClaim
    · apply certifyPremiseAwareStep context .deriveGameResult
        [.gameSetup, .transferOrder] .gameResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.gameSetup, .transferOrder]
          premises .gameSetup .informationGameSetup (by simp) (by rfl)
      have transferOrderFromPremises :=
        atomOfPremise context [.gameSetup, .transferOrder]
          premises .transferOrder .informationTransferOrder
            (by simp) (by rfl)
      exact atomClaim context .gameResult .informationGameResult
        (by rfl)
          (context.framework
            |>.lost_array_perturbation_correlations_make_density_matrix_temporally_incomplete
              setupFromPremises transferOrderFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds informationGameRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.informationLoss, .densityMatrixRepresentation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact lossCertificate
    · exact densityCertificate
  exact
    certifyRoute context .informationGame informationGameRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem step_relaxation_route_is_semantically_realized
    (context : SemanticContext T)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityMatrixRepresentation)
    (lossCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationLoss)
    (repeated :
      context.framework.repeatedMixing context.framework.selectedMixingMap)
    (calculation : context.framework.StepRelaxationCalculation)
    (scope : context.framework.StepRelaxationThermalScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stepRelaxation := by
  have calculationClaim :=
    atomClaim context .stepCalculation .stepRelaxationCalculation
      (by rfl) calculation
  have scopeClaim :=
    atomClaim context .stepScope .stepThermalScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom stepRelaxationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStepSetup, .supplyStepCalculation,
        .retainStepScope, .deriveStepResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateStepSetup
        [.lossResult] .stepSetup (by decide)
      intro premises
      have lossFromPremises :=
        atomOfPremise context [.lossResult] premises .lossResult
          .informationLossResult (by simp) (by rfl)
      exact atomClaim context .stepSetup .stepRelaxationSetup
        (by rfl) ⟨lossFromPremises, repeated⟩
    · exact certifyPremiseFreeStep context .supplyStepCalculation
        .stepCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .retainStepScope
        .stepScope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .deriveStepResult
        [.stepSetup, .stepCalculation, .stepScope]
        .stepResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.stepSetup, .stepCalculation, .stepScope]
          premises .stepSetup .stepRelaxationSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.stepSetup, .stepCalculation, .stepScope]
          premises .stepCalculation .stepRelaxationCalculation
            (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context [.stepSetup, .stepCalculation, .stepScope]
          premises .stepScope .stepThermalScope (by simp) (by rfl)
      exact atomClaim context .stepResult .stepRelaxationResult
        (by rfl)
          (context.framework
            |>.spectral_modes_determine_step_relaxation_without_finite_temperature_claim
              setupFromPremises calculationFromPremises scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stepRelaxationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.informationLoss, .densityMatrixRepresentation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact lossCertificate
    · exact densityCertificate
  exact
    certifyRoute context .stepRelaxation stepRelaxationRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem markov_approximation_route_is_semantically_realized
    (context : SemanticContext T)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityMatrixRepresentation)
    (lossCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationLoss)
    (gameCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationGame)
    (historyWitness :
      context.framework.temporalPrediction.HistoryDependenceWitness)
    (stationary :
      context.framework.stationaryStochasticPerturbation
        context.framework.selectedPerturbation)
    (weak :
      context.framework.weakPerturbation context.framework.selectedPerturbation)
    (short :
      context.framework.correlationTimeShortRelativeTo
        context.framework.selectedCorrelationTime
          context.framework.selectedTimeStep)
    (forgetting :
      context.framework.stepLongEnoughToForgetCorrelations
        context.framework.selectedTimeStep
          context.framework.selectedCorrelationTime)
    (perturbative :
      context.framework.stateChangesPerturbativelyOver
        context.framework.selectedTimeStep)
    (calculation : context.framework.MarkovApproximationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .markovApproximation := by
  have setup : context.framework.StochasticMarkovSetup :=
    ⟨stationary, weak, short, forgetting, perturbative⟩
  have setupClaim :=
    atomClaim context .markovSetup .stochasticMarkovSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .markovCalculation .markovCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom markovRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyHistoryDependence, .stateMarkovSetup,
        .supplyMarkovCalculation, .deriveMarkovResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .supplyHistoryDependence
        [.gameResult] .historyDependence (by decide)
      intro premises
      have gameFromPremises :=
        atomOfPremise context [.gameResult] premises .gameResult
          .informationGameResult (by simp) (by rfl)
      exact atomClaim context .historyDependence .exactHistoryDependence
        (by rfl) ⟨gameFromPremises, historyWitness⟩
    · exact certifyPremiseFreeStep context .stateMarkovSetup
        .markovSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyMarkovCalculation
        .markovCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMarkovResult
        [.historyDependence, .markovSetup, .markovCalculation]
        .markovResult (by decide)
      intro premises
      have historyFromPremises :=
        atomOfPremise context
          [.historyDependence, .markovSetup, .markovCalculation]
          premises .historyDependence .exactHistoryDependence
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.historyDependence, .markovSetup, .markovCalculation]
          premises .markovSetup .stochasticMarkovSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.historyDependence, .markovSetup, .markovCalculation]
          premises .markovCalculation .markovCalculation
            (by simp) (by rfl)
      exact atomClaim context .markovResult .markovResult
        (by rfl)
          (context.framework
            |>.history_dependence_and_time_scale_separation_yield_only_approximate_rate_dynamics
              historyFromPremises setupFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds markovRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.informationGame, .informationLoss, .densityMatrixRepresentation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact gameCertificate
    · exact lossCertificate
    · exact densityCertificate
  exact
    certifyRoute context .markovApproximation markovRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem exact_dephasing_route_is_semantically_realized
    (context : SemanticContext T)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityMatrixRepresentation)
    (lossCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationLoss)
    (gameCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationGame)
    (markovCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .markovApproximation)
    (stationary :
      context.framework.stationaryStochasticPerturbation
        context.framework.selectedPerturbation)
    (commutes :
      context.framework.perturbationCommutesWithUnperturbedHamiltonian
        context.framework.selectedPerturbation)
    (gaussian :
      context.framework.perturbationGaussian
        context.framework.selectedPerturbation)
    (calculation : context.framework.ExactDephasingCalculation)
    (comparison : context.framework.CorrelationResetComparison) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactDephasing := by
  have calculationClaim :=
    atomClaim context .dephasingCalculation .exactDephasingCalculation
      (by rfl) calculation
  have comparisonClaim :=
    atomClaim context .resetComparison .resetComparison
      (by rfl) comparison
  have stepsSound :
      argument.StepsSound context.interpretAtom dephasingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDephasingSetup, .supplyDephasingCalculation,
        .supplyResetComparison, .deriveDephasingResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateDephasingSetup
        [.markovResult] .dephasingSetup (by decide)
      intro premises
      have markovFromPremises :=
        atomOfPremise context [.markovResult] premises .markovResult
          .markovResult (by simp) (by rfl)
      exact atomClaim context .dephasingSetup .dephasingSetup
        (by rfl) ⟨markovFromPremises, stationary, commutes, gaussian⟩
    · exact certifyPremiseFreeStep context .supplyDephasingCalculation
        .dephasingCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyResetComparison
        .resetComparison (by decide) comparisonClaim
    · apply certifyPremiseAwareStep context .deriveDephasingResult
        [.dephasingSetup, .dephasingCalculation, .resetComparison]
        .dephasingResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.dephasingSetup, .dephasingCalculation, .resetComparison]
          premises .dephasingSetup .dephasingSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.dephasingSetup, .dephasingCalculation, .resetComparison]
          premises .dephasingCalculation .exactDephasingCalculation
            (by simp) (by rfl)
      have comparisonFromPremises :=
        atomOfPremise context
          [.dephasingSetup, .dephasingCalculation, .resetComparison]
          premises .resetComparison .resetComparison (by simp) (by rfl)
      exact atomClaim context .dephasingResult .dephasingResult
        (by rfl)
          (context.framework
            |>.commuting_gaussian_perturbation_exposes_correlation_reset_error
              setupFromPremises calculationFromPremises
                comparisonFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dephasingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.markovApproximation, .informationGame, .informationLoss,
        .densityMatrixRepresentation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact markovCertificate
    · exact gameCertificate
    · exact lossCertificate
    · exact densityCertificate
  exact
    certifyRoute context .exactDephasing dephasingRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem perturbative_rates_route_is_semantically_realized
    (context : SemanticContext T)
    (maximumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maximumEntropyInference)
    (canonicalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalInference)
    (thermodynamicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thermodynamicDictionary)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityMatrixRepresentation)
    (lossCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationLoss)
    (gameCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationGame)
    (markovCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .markovApproximation)
    (stochasticSetup : context.framework.StochasticMarkovSetup)
    (secondOrder :
      context.framework.secondOrderPerturbationValid
        context.framework.semiclassicalApproximation)
    (secular :
      context.framework.secularConditionsHold
        context.framework.semiclassicalApproximation)
    (semiclassicalCalculation :
      context.framework.SemiclassicalRateCalculation)
    (bath : context.framework.heatBathConditions context.framework.selectedBath)
    (quantumTreated :
      context.framework.quantumBathTreated context.framework.selectedBath)
    (quantumCalculation :
      context.framework.QuantumBathApproximationCalculation)
    (scope : context.framework.QuantumBathScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbativeRates := by
  have semiclassicalClaim :=
    atomClaim context .semiclassicalCalculation .semiclassicalRateCalculation
      (by rfl) semiclassicalCalculation
  have quantumClaim :=
    atomClaim context .quantumBathCalculation .quantumBathCalculation
      (by rfl) quantumCalculation
  have scopeClaim :=
    atomClaim context .quantumBathScope .quantumBathScope
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom rateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRateSetup, .supplySemiclassicalCalculation,
        .stateQuantumBathSetup, .supplyQuantumBathCalculation,
        .retainQuantumBathScope, .deriveRateResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateRateSetup
        [.markovResult] .rateSetup (by decide)
      intro premises
      have markovFromPremises :=
        atomOfPremise context [.markovResult] premises .markovResult
          .markovResult (by simp) (by rfl)
      exact atomClaim context .rateSetup .perturbativeRateSetup
        (by rfl)
          ⟨markovFromPremises, stochasticSetup, secondOrder, secular⟩
    · exact certifyPremiseFreeStep context
        .supplySemiclassicalCalculation .semiclassicalCalculation
          (by decide) semiclassicalClaim
    · apply certifyPremiseAwareStep context .stateQuantumBathSetup
        [.thermodynamicResult] .quantumBathSetup (by decide)
      intro premises
      have thermodynamicFromPremises :=
        atomOfPremise context [.thermodynamicResult] premises
          .thermodynamicResult .thermodynamicResult (by simp) (by rfl)
      exact atomClaim context .quantumBathSetup .quantumBathSetup
        (by rfl) ⟨thermodynamicFromPremises, bath, quantumTreated⟩
    · exact certifyPremiseFreeStep context .supplyQuantumBathCalculation
        .quantumBathCalculation (by decide) quantumClaim
    · exact certifyPremiseFreeStep context .retainQuantumBathScope
        .quantumBathScope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .deriveRateResult
        [.rateSetup, .semiclassicalCalculation, .quantumBathSetup,
          .quantumBathCalculation, .quantumBathScope]
        .rateResult (by decide)
      intro premises
      have rateSetupFromPremises :=
        atomOfPremise context
          [.rateSetup, .semiclassicalCalculation, .quantumBathSetup,
            .quantumBathCalculation, .quantumBathScope]
          premises .rateSetup .perturbativeRateSetup (by simp) (by rfl)
      have semiclassicalFromPremises :=
        atomOfPremise context
          [.rateSetup, .semiclassicalCalculation, .quantumBathSetup,
            .quantumBathCalculation, .quantumBathScope]
          premises .semiclassicalCalculation .semiclassicalRateCalculation
            (by simp) (by rfl)
      have quantumSetupFromPremises :=
        atomOfPremise context
          [.rateSetup, .semiclassicalCalculation, .quantumBathSetup,
            .quantumBathCalculation, .quantumBathScope]
          premises .quantumBathSetup .quantumBathSetup
            (by simp) (by rfl)
      have quantumFromPremises :=
        atomOfPremise context
          [.rateSetup, .semiclassicalCalculation, .quantumBathSetup,
            .quantumBathCalculation, .quantumBathScope]
          premises .quantumBathCalculation .quantumBathCalculation
            (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context
          [.rateSetup, .semiclassicalCalculation, .quantumBathSetup,
            .quantumBathCalculation, .quantumBathScope]
          premises .quantumBathScope .quantumBathScope
            (by simp) (by rfl)
      exact atomClaim context .rateResult .perturbativeRateResult
        (by rfl)
          (context.framework
            |>.perturbative_rates_separate_semiclassical_symmetry_from_quantum_bath_equilibrium
              rateSetupFromPremises semiclassicalFromPremises
                quantumSetupFromPremises quantumFromPremises
                  scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds rateRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.markovApproximation, .thermodynamicDictionary,
        .maximumEntropyInference, .canonicalInference, .informationGame,
        .informationLoss,
        .densityMatrixRepresentation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact markovCertificate
    · exact thermodynamicCertificate
    · exact maximumCertificate
    · exact canonicalCertificate
    · exact gameCertificate
    · exact lossCertificate
    · exact densityCertificate
  exact
    certifyRoute context .perturbativeRates rateRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem reduced_prediction_route_is_semantically_realized
    (context : SemanticContext T)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityMatrixRepresentation)
    (complementarityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .statisticalComplementarity)
    (projection :
      context.framework.projectsTo context.framework.completeDensity
        context.framework.selectedSubsystem context.framework.reducedDensity)
    (additive :
      context.framework.totalObservableAdditive
        context.framework.selectedOperator context.framework.selectedSubsystem)
    (sharp :
      context.framework.globalObservableDistributionSharp
        context.framework.completeDensity context.framework.selectedOperator)
    (calculation : context.framework.ReducedMeanCalculation)
    (scope : context.framework.ReducedReliabilityScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reducedPrediction := by
  have calculationClaim :=
    atomClaim context .reducedCalculation .reducedMeanCalculation
      (by rfl) calculation
  have scopeClaim :=
    atomClaim context .reducedScope .reducedReliabilityScope
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom reducedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateReducedSetup, .supplyReducedCalculation,
        .retainReducedScope, .deriveReducedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateReducedSetup
        [.complementarityResult] .reducedSetup (by decide)
      intro premises
      have complementarityFromPremises :=
        atomOfPremise context [.complementarityResult] premises
          .complementarityResult .complementarityResult (by simp) (by rfl)
      exact atomClaim context .reducedSetup .reducedPredictionSetup
        (by rfl)
          ⟨complementarityFromPremises, projection, additive, sharp⟩
    · exact certifyPremiseFreeStep context .supplyReducedCalculation
        .reducedCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .retainReducedScope
        .reducedScope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .deriveReducedResult
        [.reducedSetup, .reducedCalculation, .reducedScope]
        .reducedResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.reducedSetup, .reducedCalculation, .reducedScope]
          premises .reducedSetup .reducedPredictionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.reducedSetup, .reducedCalculation, .reducedScope]
          premises .reducedCalculation .reducedMeanCalculation
            (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context
          [.reducedSetup, .reducedCalculation, .reducedScope]
          premises .reducedScope .reducedReliabilityScope
            (by simp) (by rfl)
      exact atomClaim context .reducedResult .reducedPredictionResult
        (by rfl)
          (context.framework
            |>.subsystem_projection_preserves_additive_mean_but_not_reliability_information
              setupFromPremises calculationFromPremises scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds reducedRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.statisticalComplementarity, .densityMatrixRepresentation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact complementarityCertificate
    · exact densityCertificate
  exact
    certifyRoute context .reducedPrediction reducedRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (maximumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maximumEntropyInference)
    (canonicalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalInference)
    (macroscopicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .macroscopicPrediction)
    (thermodynamicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thermodynamicDictionary)
    (polarizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rotationalPolarization)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityMatrixRepresentation)
    (complementarityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .statisticalComplementarity)
    (quantumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quantumMaximumEntropy)
    (lossCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationLoss)
    (gameCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationGame)
    (stepCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stepRelaxation)
    (markovCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .markovApproximation)
    (dephasingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactDephasing)
    (rateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbativeRates)
    (reducedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .reducedPrediction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.maxResult, .canonicalResult, .macroResult, .thermodynamicResult,
        .polarizationResult, .densityResult, .complementarityResult,
        .quantumResult, .lossResult, .gameResult, .stepResult, .markovResult,
        .dephasingResult, .rateResult, .reducedResult]
      .completeResult (by decide)
    intro premises
    have maximumFromPremises :=
      atomOfPremise context
        [.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult]
        premises .maxResult .maximumEntropyResult (by simp) (by rfl)
    have canonicalFromPremises :=
      atomOfPremise context
        [.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult]
        premises .canonicalResult .canonicalResult (by simp) (by rfl)
    have macroscopicFromPremises :=
      atomOfPremise context
        [.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult]
        premises .macroResult .macroscopicResult (by simp) (by rfl)
    have thermodynamicFromPremises :=
      atomOfPremise context
        [.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult]
        premises .thermodynamicResult .thermodynamicResult
          (by simp) (by rfl)
    have polarizationFromPremises :=
      atomOfPremise context
        [.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult]
        premises .polarizationResult .polarizationResult
          (by simp) (by rfl)
    have densityFromPremises :=
      atomOfPremise context
        [.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult]
        premises .densityResult .densityMatrixResult (by simp) (by rfl)
    have complementarityFromPremises :=
      atomOfPremise context
        [.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult]
        premises .complementarityResult .complementarityResult
          (by simp) (by rfl)
    have quantumFromPremises :=
      atomOfPremise context
        [.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult]
        premises .quantumResult .quantumMaximumEntropyResult
          (by simp) (by rfl)
    have lossFromPremises :=
      atomOfPremise context
        [.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult]
        premises .lossResult .informationLossResult (by simp) (by rfl)
    have gameFromPremises :=
      atomOfPremise context
        [.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult]
        premises .gameResult .informationGameResult (by simp) (by rfl)
    have stepFromPremises :=
      atomOfPremise context
        [.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult]
        premises .stepResult .stepRelaxationResult (by simp) (by rfl)
    have markovFromPremises :=
      atomOfPremise context
        [.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult]
        premises .markovResult .markovResult (by simp) (by rfl)
    have dephasingFromPremises :=
      atomOfPremise context
        [.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult]
        premises .dephasingResult .dephasingResult (by simp) (by rfl)
    have ratesFromPremises :=
      atomOfPremise context
        [.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult]
        premises .rateResult .perturbativeRateResult (by simp) (by rfl)
    have reducedFromPremises :=
      atomOfPremise context
        [.maxResult, .canonicalResult, .macroResult,
          .thermodynamicResult, .polarizationResult, .densityResult,
          .complementarityResult, .quantumResult, .lossResult,
          .gameResult, .stepResult, .markovResult, .dephasingResult,
          .rateResult, .reducedResult]
        premises .reducedResult .reducedPredictionResult (by simp) (by rfl)
    exact atomClaim context .completeResult .completeResult (by rfl)
      (context.framework
        |>.independent_routes_establish_complete_jaynes_program
          maximumFromPremises canonicalFromPremises macroscopicFromPremises
            thermodynamicFromPremises polarizationFromPremises
              densityFromPremises complementarityFromPremises
                quantumFromPremises lossFromPremises gameFromPremises
                  stepFromPremises markovFromPremises dephasingFromPremises
                    ratesFromPremises reducedFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.maximumEntropyInference, .canonicalInference,
        .macroscopicPrediction, .thermodynamicDictionary,
        .rotationalPolarization, .densityMatrixRepresentation,
        .statisticalComplementarity, .quantumMaximumEntropy,
        .informationLoss, .informationGame, .stepRelaxation,
        .markovApproximation, .exactDephasing, .perturbativeRates,
        .reducedPrediction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact maximumCertificate
    · exact canonicalCertificate
    · exact macroscopicCertificate
    · exact thermodynamicCertificate
    · exact polarizationCertificate
    · exact densityCertificate
    · exact complementarityCertificate
    · exact quantumCertificate
    · exact lossCertificate
    · exact gameCertificate
    · exact stepCertificate
    · exact markovCertificate
    · exact dephasingCertificate
    · exact rateCertificate
    · exact reducedCertificate
  exact
    certifyRoute context .completeAssessment completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (maximumSetup : context.framework.MaximumEntropySetup)
    (maximumConstraintFormula :
      context.framework.EquationsTwoOneAndTwoConstraintFormulaAt)
    (shannon : context.framework.ShannonUniquenessCalculation)
    (optimization : context.framework.ConstrainedMaximumEntropyCalculation)
    (energyLevels :
      context.framework.energyLevelsEnumerated
        context.framework.selectedSystem)
    (energyEnumeration :
      context.framework.energyStateEnumerationAt
        context.framework.enumeratedEnergyStates
        context.framework.selectedSystem)
    (meanEnergy :
      context.framework.meanEnergyConstrained
        context.framework.selectedInformation context.framework.selectedEnergy)
    (canonicalCalculation : context.framework.CanonicalPartitionCalculation)
    (canonicalScope : context.framework.CanonicalInferenceScope)
    (prediction :
      context.framework.predictsFrom context.framework.selectedAssignment
        context.framework.selectedObservable context.framework.selectedPrediction)
    (sharp :
      context.framework.distributionSharpFor
        context.framework.selectedAssignment context.framework.selectedObservable)
    (broad : context.framework.BroadDistributionAssessment)
    (uniformity : context.framework.MacroscopicUniformityBridge)
    (failure : context.framework.SharpPredictionFailureAssessment)
    (constraintKnown :
      context.framework.constraintKnown context.framework.selectedInformation
        context.framework.selectedConstraint)
    (quantityIsEnergy :
      context.framework.selectedQuantityIsEnergy
        context.framework.selectedQuantity context.framework.selectedEnergy)
    (bath : context.framework.heatBathConditions context.framework.selectedBath)
    (contact :
      context.framework.thermalContact context.framework.selectedSystem
        context.framework.selectedBath)
    (weakContact :
      context.framework.weakInteraction context.framework.selectedSystem
        context.framework.selectedBath)
    (energyOnly :
      context.framework.onlyEnergyTransferred context.framework.selectedSystem
        context.framework.selectedBath)
    (calibrated :
      context.framework.thermometerCalibrated context.framework.selectedBath
        context.framework.selectedTemperature)
    (conjugacy : context.framework.GeneralizedConjugacyCalculation)
    (factorization : context.framework.ThermometerFactorizationCalculation)
    (dictionary : context.framework.ThermodynamicEntropyDictionaryCalculation)
    (exchange :
      context.framework.angularMomentumExchangeOnly
        context.framework.selectedSystem context.framework.selectedBath)
    (rotation :
      context.framework.bathRotatesAt context.framework.selectedBath
        context.framework.selectedAngularVelocity)
    (polarizationCalculation :
      context.framework.RotationalPolarizationCalculation)
    (polarizationScope :
      ¬context.framework.microscopicPolarizationMechanismSpecified
        context.framework.selectedSystem)
    (densitySetup : context.framework.DensityMatrixRepresentationSetup)
    (densityPrediction : context.framework.DensityMatrixPredictionCalculation)
    (candidate : context.framework.CandidateArrayProbabilityCalculation)
    (orthogonalEntropy : context.framework.OrthogonalArrayEntropyCalculation)
    (sufficient :
      context.framework.densitySufficientFor context.framework.selectedDensity
        context.framework.singleSystemExperiment)
    (completeDensity :
      context.framework.densityCompleteFor context.framework.completeDensity
        context.framework.selectedSystem)
    (complementarityArgument :
      context.framework.StatisticalComplementarityArgument)
    (firstKnown :
      context.framework.operatorExpectationKnown
        context.framework.selectedInformation context.framework.selectedOperator)
    (secondKnown :
      context.framework.operatorExpectationKnown
        context.framework.selectedInformation context.framework.secondOperator)
    (noncommuting :
      context.framework.operatorsNeedNotCommute
        context.framework.selectedOperator context.framework.secondOperator)
    (quantumCalculation :
      context.framework.QuantumMaximumEntropyCalculation)
    (unitary :
      context.framework.transformationUnitary
        context.framework.unitaryTransformation)
    (unitaryTransforms :
      context.framework.transforms context.framework.unitaryTransformation
        context.framework.selectedDensity
          context.framework.unitarilyEvolvedDensity)
    (removal :
      context.framework.removesCoherences context.framework.mixtureTransformation ∨
        context.framework.removesCorrelations
          context.framework.mixtureTransformation)
    (unknown :
      context.framework.unknownPerturbationMixture
        context.framework.mixtureTransformation
          context.framework.selectedPerturbation)
    (mixtureTransforms :
      context.framework.transforms context.framework.mixtureTransformation
        context.framework.selectedDensity context.framework.mixedDensity)
    (unitaryCalculation : context.framework.UnitaryEntropyCalculation)
    (hCalculation : context.framework.SubjectiveHTheoremCalculation)
    (lossInterpretation : context.framework.InformationLossInterpretation)
    (witness :
      context.framework.temporalPrediction.InformationGameWitness
        context.framework.selectedDensity context.framework.transferTime)
    (transferOrder :
      context.framework.entropyOrderFollowsInformationTransfer
        context.framework.initialTime context.framework.transferTime)
    (repeated :
      context.framework.repeatedMixing context.framework.selectedMixingMap)
    (stepCalculation : context.framework.StepRelaxationCalculation)
    (stepScope : context.framework.StepRelaxationThermalScope)
    (historyWitness :
      context.framework.temporalPrediction.HistoryDependenceWitness)
    (stationary :
      context.framework.stationaryStochasticPerturbation
        context.framework.selectedPerturbation)
    (weakPerturbation :
      context.framework.weakPerturbation context.framework.selectedPerturbation)
    (short :
      context.framework.correlationTimeShortRelativeTo
        context.framework.selectedCorrelationTime
          context.framework.selectedTimeStep)
    (forgetting :
      context.framework.stepLongEnoughToForgetCorrelations
        context.framework.selectedTimeStep
          context.framework.selectedCorrelationTime)
    (perturbative :
      context.framework.stateChangesPerturbativelyOver
        context.framework.selectedTimeStep)
    (markovCalculation : context.framework.MarkovApproximationCalculation)
    (commutes :
      context.framework.perturbationCommutesWithUnperturbedHamiltonian
        context.framework.selectedPerturbation)
    (gaussian :
      context.framework.perturbationGaussian
        context.framework.selectedPerturbation)
    (dephasingCalculation : context.framework.ExactDephasingCalculation)
    (resetComparison : context.framework.CorrelationResetComparison)
    (secondOrder :
      context.framework.secondOrderPerturbationValid
        context.framework.semiclassicalApproximation)
    (secular :
      context.framework.secularConditionsHold
        context.framework.semiclassicalApproximation)
    (semiclassicalCalculation :
      context.framework.SemiclassicalRateCalculation)
    (quantumTreated :
      context.framework.quantumBathTreated context.framework.selectedBath)
    (quantumBathCalculation :
      context.framework.QuantumBathApproximationCalculation)
    (quantumBathScope : context.framework.QuantumBathScopeAssessment)
    (projection :
      context.framework.projectsTo context.framework.completeDensity
        context.framework.selectedSubsystem context.framework.reducedDensity)
    (additive :
      context.framework.totalObservableAdditive
        context.framework.selectedOperator context.framework.selectedSubsystem)
    (globalSharp :
      context.framework.globalObservableDistributionSharp
        context.framework.completeDensity context.framework.selectedOperator)
    (reducedCalculation : context.framework.ReducedMeanCalculation)
    (reducedScope : context.framework.ReducedReliabilityScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have maximum :=
    maximum_entropy_inference_route_is_semantically_realized
      context maximumSetup maximumConstraintFormula shannon optimization
  have canonical :=
    canonical_inference_route_is_semantically_realized
      context maximum energyLevels energyEnumeration meanEnergy canonicalCalculation
        canonicalScope
  have macroscopic :=
    macroscopic_prediction_route_is_semantically_realized
      context maximum prediction sharp broad uniformity failure
  have thermodynamic :=
    thermodynamic_dictionary_route_is_semantically_realized
      context maximum canonical constraintKnown quantityIsEnergy bath contact
        weakContact energyOnly calibrated conjugacy factorization dictionary
  have polarization :=
    rotational_polarization_route_is_semantically_realized
      context maximum canonical thermodynamic exchange rotation
        polarizationCalculation polarizationScope
  have density :=
    density_matrix_representation_route_is_semantically_realized
      context densitySetup densityPrediction candidate orthogonalEntropy
  have complementarity :=
    statistical_complementarity_route_is_semantically_realized
      context density sufficient completeDensity complementarityArgument
  have quantum :=
    quantum_maximum_entropy_route_is_semantically_realized
      context density firstKnown secondKnown noncommuting quantumCalculation
  have loss :=
    information_loss_route_is_semantically_realized
      context density unitary unitaryTransforms removal unknown
        mixtureTransforms unitaryCalculation hCalculation lossInterpretation
  have game :=
    information_game_route_is_semantically_realized
      context density loss witness transferOrder
  have step :=
    step_relaxation_route_is_semantically_realized
      context density loss repeated stepCalculation stepScope
  have markov :=
    markov_approximation_route_is_semantically_realized
      context density loss game historyWitness stationary weakPerturbation
        short forgetting perturbative markovCalculation
  have dephasing :=
    exact_dephasing_route_is_semantically_realized
      context density loss game markov stationary commutes gaussian
        dephasingCalculation resetComparison
  have stochasticSetup : context.framework.StochasticMarkovSetup :=
    ⟨stationary, weakPerturbation, short, forgetting, perturbative⟩
  have rates :=
    perturbative_rates_route_is_semantically_realized
      context maximum canonical thermodynamic density loss game markov
        stochasticSetup secondOrder secular semiclassicalCalculation bath
          quantumTreated quantumBathCalculation quantumBathScope
  have reduced :=
    reduced_prediction_route_is_semantically_realized
      context density complementarity projection additive globalSharp
        reducedCalculation reducedScope
  have complete :=
    complete_assessment_route_is_semantically_realized
      context maximum canonical macroscopic thermodynamic polarization density
        complementarity quantum loss game step markov dephasing rates reduced
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.maximumEntropyInference, .canonicalInference, .macroscopicPrediction,
      .thermodynamicDictionary, .rotationalPolarization,
      .densityMatrixRepresentation, .statisticalComplementarity,
      .quantumMaximumEntropy, .informationLoss, .informationGame,
      .stepRelaxation, .markovApproximation, .exactDephasing,
      .perturbativeRates, .reducedPrediction, .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact maximum
  · exact canonical
  · exact macroscopic
  · exact thermodynamic
  · exact polarization
  · exact density
  · exact complementarity
  · exact quantum
  · exact loss
  · exact game
  · exact step
  · exact markov
  · exact dephasing
  · exact rates
  · exact reduced
  · exact complete

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Jaynes1957
