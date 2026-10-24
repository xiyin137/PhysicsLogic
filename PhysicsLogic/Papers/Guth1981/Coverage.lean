import PhysicsLogic.Papers.Guth1981
import PhysicsLogic.Papers.Guth1981.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Guth 1981

Every source-map atom is interpreted in paper-local cosmological semantics.
Each route is certified under explicit physical, mathematical, approximate,
and interpretive inputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Guth1981

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : CosmologyTypes) where
  framework : InflationFramework T
  initial : T.InitialCondition
  phase : T.Phase
  rate : T.Rate
  region : T.Region
  quantity : T.Quantity
  defect : T.Defect
  bubbleFamily : T.Bubble → Prop

namespace SemanticContext

variable {T : CosmologyTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .standardModelSetup =>
      context.framework.belowPlanckInitialConditions context.initial ∧
        context.framework.radiationDominated
          context.framework.standardModel context.initial ∧
        context.framework.adiabaticExpansion
          context.framework.standardModel context.initial ∧
        context.framework.robertsonWalkerDescription
          context.framework.standardModel context.initial ∧
        context.framework.homogeneousInitialState context.initial ∧
        context.framework.isotropicInitialState context.initial ∧
        context.framework.thermalInitialState context.initial
  | .standardProblemsCalculation =>
      context.framework.StandardProblemsCalculation context.initial
  | .standardFlatnessSourceFormula =>
      context.framework.StandardFlatnessSourceFormulaAt context.initial
  | .standardHorizonSourceFormula =>
      context.framework.StandardHorizonSourceFormulaAt context.initial
  | .disconnectedPrecursors =>
      context.framework.observedRegionHasManyCausallyDisconnectedPrecursors
          context.initial ∧
        context.framework.equalTemperatureAcrossDisconnectedPrecursors
          context.initial
  | .flatnessFineTuning =>
      context.framework.initialHubbleValueFineTuned context.initial ∧
        context.framework.conservedCurvatureParameterStartlinglySmall
          context.initial
  | .standardProblemTargetIdentification =>
      context.framework.StandardProblemTargetIdentification
        context.initial
  | .horizonAndFlatnessProblems =>
      context.framework.HorizonProblem context.initial ∧
        context.framework.FlatnessProblem context.initial ∧
        context.framework.targetObtains context.framework.standardModel
          context.initial context.framework.horizonTarget ∧
        context.framework.targetObtains context.framework.standardModel
          context.initial context.framework.flatnessTarget

  | .entropyIncreaseSetup =>
      context.framework.nonadiabaticEntropyProduction context.initial ∧
        context.framework.entropyAmplificationSufficientForFlatness
          context.initial ∧
        context.framework.entropyAmplificationSufficientForHorizon
          context.initial
  | .entropyResolutionCalculation =>
      context.framework.EntropyResolutionCalculation context.initial
  | .entropyResolvesBothProblems =>
      context.framework.mechanismProduces
          context.framework.inflationaryMechanism
          context.framework.standardModel context.initial
          context.framework.flatnessTarget ∧
        context.framework.mechanismProduces
          context.framework.inflationaryMechanism
          context.framework.standardModel context.initial
          context.framework.horizonTarget ∧
        context.framework.nearlyCriticalDensityProduced context.initial
  | .horizonMovedNotRemoved =>
      context.framework.horizonStillExists context.initial ∧
        context.framework.horizonMovedBeyondObservedScale context.initial

  | .falseVacuumSetup =>
      context.framework.firstOrderPhaseTransition context.phase ∧
        context.framework.lowNucleationRate context.rate context.phase ∧
        context.framework.supercoolsByRequiredAmount
          context.initial context.phase ∧
        context.framework.metastableFalseVacuum context.phase ∧
        context.framework.falseVacuumEnergyPositive context.phase ∧
        context.framework.falseVacuumEnergyDominates
          context.initial context.phase ∧
        context.framework.falseVacuumLorentzInvariant context.phase ∧
        context.framework.bubbleNucleationIsTunneling context.phase ∧
        context.framework.zeroTemperatureNucleationVerySmall
          context.rate context.phase
  | .falseVacuumMechanismCalculation =>
      context.framework.FalseVacuumMechanismCalculation
        context.initial context.phase context.rate
  | .falseVacuumExpansionSourceFormula =>
      context.framework.FalseVacuumExpansionSourceFormulaAt
        context.initial context.phase
  | .negativePressureAndExponentialExpansion =>
      context.framework.falseVacuumHasNegativePressure context.phase ∧
        context.framework.exponentialCooling context.initial ∧
        context.framework.exponentialExpansion context.initial ∧
        context.framework.mechanismApplies
          context.framework.inflationaryMechanism
          context.framework.standardModel context.initial
  | .reheatingAndEntropyProduction =>
      context.framework.latentHeatReleased context.phase ∧
        context.framework.reheatsNearCriticalTemperature
          context.initial context.phase ∧
        context.framework.entropyDensityAmplified
          context.initial context.phase ∧
        context.framework.equationThreeFourEntropyScaleFactorValueAt
          context.initial context.phase ∧
          context.framework.scaleFactorContinuousDuringReheating
            context.initial context.phase ∧
          context.framework.nonadiabaticEntropyProduction context.initial
  | .actualNucleationSetup =>
      context.framework.ActualNucleationSetupAt context.initial context.phase context.rate
  | .actualPoissonBirthProcess =>
      context.framework.randomBubbleFormation context.initial context.phase
  | .actualNucleationIntegration =>
      context.framework.ActualNucleationIntegrationAt context.initial context.phase
  | .actualNucleationSourceFormula =>
      context.framework.ActualNucleationSourceFormulaAt context.initial context.phase context.rate
  | .retainedNucleationSetup =>
      context.framework.RetainedNucleationSetupAt context.initial context.phase
  | .retainedNucleationProcess =>
      context.framework.RetainedNucleationProcessAt context.initial context.phase
  | .retainedNucleationCalculation =>
      context.framework.RetainedNucleationCalculationAt context.initial context.phase
  | .retainedNucleationSourceFormula =>
      context.framework.RetainedNucleationSourceFormulaAt context.initial context.phase
  | .tunnelingNucleationFormula =>
      context.framework.TunnelingNucleationFormulaAt context.initial context.phase
  | .tunnelingExpansionFormula =>
      context.framework.TunnelingExpansionFormulaAt context.initial context.phase
  | .inflationaryMechanismResolvesProblems =>
      context.framework.mechanismProduces
          context.framework.inflationaryMechanism
          context.framework.standardModel context.initial
          context.framework.flatnessTarget ∧
        context.framework.mechanismProduces
          context.framework.inflationaryMechanism
          context.framework.standardModel context.initial
          context.framework.horizonTarget ∧
        context.framework.mechanismApplies
          context.framework.inflationaryMechanism
          context.framework.standardModel context.initial ∧
        context.framework.nonadiabaticEntropyProduction context.initial
  | .hugeExpansionPlausibility =>
      context.framework.hugeExpansionBeforeTransitionPlausible
        context.initial context.phase /\
        context.framework.RetainedNucleationSourceFormulaAt context.initial context.phase /\
        context.framework.TunnelingExpansionFormulaAt context.initial context.phase

  | .localPatchSetup =>
      context.framework.chaoticGlobalInitialStateAllowed context.initial ∧
        context.framework.hotLocalRegion context.region context.initial
  | .localSmoothingInputs =>
      context.framework.localThermalizationExpected context.region ∧
        context.framework.anisotropyDampingImported context.region ∧
        context.framework.inhomogeneityDampingExpected context.region
  | .localPatchCalculation =>
      context.framework.LocalPatchCalculation context.initial context.region
  | .localPatchBecomesObservedRegion =>
      context.framework.locallyHomogeneous context.region ∧
        context.framework.locallyIsotropic context.region ∧
        context.framework.locallyThermal context.region ∧
        context.framework.localScaleBelowHorizon context.region ∧
        context.framework.inflationExpandsPatchBeyondObservedRegion
          context.region context.initial
  | .globalHomogeneityNotRequired =>
      ¬context.framework.globalInitialHomogeneityRequired context.initial

  | .conservedQuantitySetup =>
      context.framework.strictlyConserved context.quantity
  | .conservedQuantityDilutionCalculation =>
      context.framework.ConservedQuantityDilutionForPhase
        context.quantity context.initial context.phase
  | .conservedQuantityDiluted =>
      context.framework.dilutedBelowMeasurability
          context.quantity context.initial ∧
        ¬context.framework.presentValueMeasurable
          context.quantity context.initial
  | .baryonRecoverySetup =>
      context.quantity = context.framework.baryonNumber ∧
        (context.framework.exactBaryonConservation context.initial →
        context.framework.exactConservationMakesScenarioUntenable
          context.framework.baryonNumber context.initial) ∧
        context.framework.grandUnifiedBaryonViolation context.initial ∧
        context.framework.baryogenesisAfterReheating context.initial
  | .baryonRecoveryCalculation =>
      context.framework.BaryonRecoveryCalculation context.initial
  | .baryonQualification =>
      (context.framework.exactBaryonConservation context.initial →
        context.framework.exactConservationMakesScenarioUntenable
          context.framework.baryonNumber context.initial) ∧
        context.framework.baryonObjectionAvoided context.initial

  | .monopoleSetup =>
      context.framework.grandUnifiedTransition context.phase ∧
        context.framework.monopoleTopologicallyStable context.defect ∧
        context.framework.UncorrelatedHiggsBubbleFamily
          context.bubbleFamily context.phase ∧
        context.framework.bubbleFamilyCoalescesToFillSpace
          context.bubbleFamily context.phase ∧
        context.framework.monopoleAbsentInHighTemperaturePhase
          context.defect context.phase ∧
        context.framework.standardTransitionOverproducesMonopoles
          context.defect context.phase ∧
        context.framework.MonopoleHorizonSourceFormulaAt
          context.defect context.phase ∧
        context.framework.StrongTransitionMonopoleRevisionSourceFormulaAt
          context.initial context.phase ∧
        context.framework.sufficientSupercoolingForMonopoleBound
          context.initial context.phase
  | .monopoleHorizonSourceFormula =>
      context.framework.MonopoleHorizonSourceFormulaAt
        context.defect context.phase
  | .strongTransitionMonopoleRevisionSourceFormula =>
      context.framework.StrongTransitionMonopoleRevisionSourceFormulaAt
        context.initial context.phase
  | .monopoleProductionCalculation =>
      context.framework.KibbleMonopoleProductionCalculation
          context.bubbleFamily context.phase context.defect ∧
        context.framework.MonopoleCalculation
          context.initial context.phase context.defect context.rate
  | .monopoleSuppressionAndPressureForInflation =>
      context.framework.IsMagneticMonopole context.defect ∧
        ¬context.framework.higgsFieldsAlignUniformlyAcrossCoalescedFamily
          context.bubbleFamily context.phase ∧
        context.framework.coalescedBubbleFamilyProducesDefect
          context.bubbleFamily context.defect context.phase ∧
        context.framework.monopoleCreatedDuringTransition
            context.defect context.phase ∧
          context.framework.MonopoleCountComparableToBubbleCount
              context.defect context.phase ∧
            context.framework.monopoleAbundanceSuppressed
              context.defect context.initial ∧
            (context.framework.rapidNucleationAvoidsExponentialGrowth
                context.rate context.initial →
              context.framework.rapidNucleationOverproducesMonopoles
                context.rate context.defect context.initial) ∧
            context.framework.monopoleProblemFavorsInflation
              context.defect context.initial
  | .nucleationRateModelUncertainty =>
      context.framework.nucleationRatesParameterDependent context.phase ∧
        ¬context.framework.definitiveModelAnswerAvailable context.phase

  | .gracefulExitSetup =>
      context.framework.slowNucleationRelativeToExpansion
          context.rate context.initial ∧
        context.framework.randomBubbleFormation
          context.initial context.phase ∧
        context.framework.latentHeatInitiallyInBubbleWalls context.phase ∧
        context.framework.thermalizationRequiresManyWallCollisions
          context.phase ∧
        context.framework.enormousBubbleSizeRange
          context.initial context.phase ∧
        context.framework.admissibleInitial
          context.framework.standardModel context.initial ∧
        context.framework.unacceptable context.framework.standardModel
          context.framework.inhomogeneityConsequence
  | .integratedNucleationApproximation =>
      context.framework.IntegratedNucleationApproximationAt context.initial context.phase
  | .selectedSpatialAveraging =>
      context.framework.SelectedSpatialAveragingAt context.initial context.phase
  | .nearlyCompleteConvertedVolume =>
      context.framework.arbitrarilyLargeNewPhaseVolumeFraction context.initial context.phase
  | .percolationRegimeExpectation =>
      context.framework.PercolationRegimeAssessment
        context.initial context.phase context.rate
  | .percolationCalculation =>
      context.framework.PercolationCalculation
        context.initial context.phase context.rate
  | .largeConvertedFractionWithoutPercolation =>
      context.framework.arbitrarilyLargeNewPhaseVolumeFraction
          context.initial context.phase ∧
        ¬context.framework.newPhasePercolates
          context.initial context.phase
  | .noPercolationAndFiniteClusters =>
      ¬context.framework.newPhasePercolates
          context.initial context.phase ∧
        context.framework.finiteSeparatedNewPhaseClusters
          context.initial context.phase ∧
        context.framework.fewLargestBubblesPerFiniteCluster
          context.initial context.phase
  | .clusterThermalizationCalculation =>
      context.framework.ClusterThermalizationCalculation
        context.initial context.phase
  | .gracefulExitCalculation =>
      context.framework.GracefulExitAssessment
        context.initial context.phase
  | .noPercolationAndInsufficientThermalization =>
      context.framework.finiteSeparatedNewPhaseClusters
          context.initial context.phase ∧
        ¬context.framework.sufficientLargeBubbleCollisions
          context.initial context.phase
  | .grossInhomogeneityAndNoSmoothExit =>
      context.framework.grossInhomogeneityProduced context.initial ∧
        ¬context.framework.smoothExitFromInflation context.initial ∧
        context.framework.sideEffect
          context.framework.inflationaryMechanism
          context.framework.standardModel context.initial
          context.framework.inhomogeneityConsequence ∧
        context.framework.sideEffect
          context.framework.inflationaryMechanism
          context.framework.standardModel context.initial
          context.framework.incompleteTransitionConsequence
  | .originalScenarioNonviable =>
      ¬context.framework.selectedViabilityContext.Viable
        context.framework.inflationaryMechanism
          context.framework.standardModel

  | .modificationSetup =>
      context.framework.sharplyRisingNucleationRate
          context.rate context.phase ∧
        context.framework.colemanWeinbergCandidate context.phase
  | .modificationAssessment =>
      context.framework.ModificationAssessment
        context.initial context.phase context.rate
  | .modificationEstablishmentRequirements =>
      context.framework.ViableModificationEstablishmentRequirements
        context.initial context.phase
  | .conditionalUniformBubbleExit =>
      context.framework.approximatelyUniformBubbleSize
          context.initial context.phase ∧
        context.framework.bubblesFillSpace context.initial context.phase ∧
        context.framework.avoidsBubbleInhomogeneity context.initial
  | .requiredTriggerUnestablished =>
      ¬context.framework.requiredLateTriggerEstablished context.phase
  | .omittedParticleProduction =>
      ¬context.framework.gravitationalParticleProductionIncluded
          context.initial ∧
        context.framework.gravitationalParticleProductionMayMatter
          context.initial
  | .viableModificationOpen =>
      ¬context.framework.viableModificationEstablished context.initial ∧
        ¬context.framework.requiredLateTriggerEstablished context.phase ∧
        ¬context.framework.gravitationalParticleProductionIncluded
          context.initial ∧
        context.framework.gravitationalParticleProductionMayMatter
          context.initial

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

theorem standard_problems_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.interpretAtom .standardModelSetup)
    (calculation :
      context.framework.StandardProblemsCalculation context.initial)
    (identification :
      context.framework.StandardProblemTargetIdentification
        context.initial) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .standardProblems := by
  have setupClaim := atomClaim context .standardSetup .standardModelSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .standardCalculation
    .standardProblemsCalculation (by rfl) calculation
  have identificationClaim := atomClaim context .problemIdentification
    .standardProblemTargetIdentification (by rfl) identification
  have stepsSound :
      argument.StepsSound context.interpretAtom
        standardProblemsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStandardSetup, .stateStandardCalculation,
        .retainStandardFlatnessFormula, .retainStandardHorizonFormula,
        .deriveCausalDisconnection,
        .assessFineTuning,
        .stateProblemIdentification, .identifyStandardProblems]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateStandardSetup
        .standardSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateStandardCalculation
        .standardCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainStandardFlatnessFormula
        [.standardSetup, .standardCalculation] .flatnessFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.standardSetup, .standardCalculation] premises .standardSetup
          .standardModelSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.standardSetup, .standardCalculation] premises
          .standardCalculation .standardProblemsCalculation
            (by simp) (by rfl)
      rcases setupFromPremises with
        ⟨below, radiation, adiabatic, rwDescription, homogeneous, isotropic,
          thermal⟩
      exact atomClaim context .flatnessFormula .standardFlatnessSourceFormula
        (by rfl)
        (context.framework
          |>.standard_model_calculation_retains_flatness_source_formula
            context.initial below radiation adiabatic rwDescription
              homogeneous isotropic thermal calculationFromPremises)
    · apply certifyPremiseAwareStep context .retainStandardHorizonFormula
        [.standardSetup, .standardCalculation] .standardFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.standardSetup, .standardCalculation] premises .standardSetup
          .standardModelSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.standardSetup, .standardCalculation] premises
          .standardCalculation .standardProblemsCalculation
            (by simp) (by rfl)
      rcases setupFromPremises with
        ⟨below, radiation, adiabatic, rwDescription, homogeneous, isotropic,
          thermal⟩
      exact atomClaim context .standardFormula .standardHorizonSourceFormula
        (by rfl)
        (context.framework
          |>.standard_model_calculation_retains_horizon_source_formula
            context.initial below radiation adiabatic rwDescription
              homogeneous isotropic thermal calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveCausalDisconnection
        [.standardSetup, .standardCalculation] .causalDisconnection
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.standardSetup, .standardCalculation] premises .standardSetup
          .standardModelSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.standardSetup, .standardCalculation] premises
          .standardCalculation .standardProblemsCalculation
            (by simp) (by rfl)
      rcases setupFromPremises with
        ⟨below, radiation, adiabatic, rwDescription, homogeneous, isotropic,
          thermal⟩
      have result := calculationFromPremises below radiation adiabatic
        rwDescription homogeneous isotropic thermal
      exact atomClaim context .causalDisconnection .disconnectedPrecursors
        (by rfl) ⟨result.1, result.2.1⟩
    · apply certifyPremiseAwareStep context .assessFineTuning
        [.standardSetup, .standardCalculation] .fineTuning (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.standardSetup, .standardCalculation] premises .standardSetup
          .standardModelSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.standardSetup, .standardCalculation] premises
          .standardCalculation .standardProblemsCalculation
            (by simp) (by rfl)
      rcases setupFromPremises with
        ⟨below, radiation, adiabatic, rwDescription, homogeneous, isotropic,
          thermal⟩
      have result := calculationFromPremises below radiation adiabatic
        rwDescription homogeneous isotropic thermal
      exact atomClaim context .fineTuning .flatnessFineTuning
        (by rfl) ⟨result.2.2.1, result.2.2.2.1⟩
    · exact certifyPremiseFreeStep context .stateProblemIdentification
        .problemIdentification (by decide) identificationClaim
    · apply certifyPremiseAwareStep context .identifyStandardProblems
        [.causalDisconnection, .fineTuning, .problemIdentification]
          .standardProblems (by decide)
      intro premises
      have disconnectedFromPremises := atomOfPremise context
        [.causalDisconnection, .fineTuning, .problemIdentification]
          premises .causalDisconnection .disconnectedPrecursors
            (by simp) (by rfl)
      have fineTuningFromPremises := atomOfPremise context
        [.causalDisconnection, .fineTuning, .problemIdentification]
          premises .fineTuning .flatnessFineTuning (by simp) (by rfl)
      have identificationFromPremises := atomOfPremise context
        [.causalDisconnection, .fineTuning, .problemIdentification]
          premises .problemIdentification
            .standardProblemTargetIdentification (by simp) (by rfl)
      have horizonProblem : context.framework.HorizonProblem context.initial :=
        disconnectedFromPremises
      have flatnessProblem : context.framework.FlatnessProblem context.initial :=
        fineTuningFromPremises
      exact atomClaim context .standardProblems .horizonAndFlatnessProblems
        (by rfl)
        ⟨horizonProblem, flatnessProblem,
          identificationFromPremises.1.mpr horizonProblem,
          identificationFromPremises.2.mpr flatnessProblem⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds standardProblemsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .standardProblems standardProblemsRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem standard_problems_route_recovers_flatness_source_formula
    (context : SemanticContext T)
    (setup : context.interpretAtom .standardModelSetup)
    (calculation :
      context.framework.StandardProblemsCalculation context.initial) :
    context.interpretAtom .standardFlatnessSourceFormula := by
  rcases setup with
    ⟨below, radiation, adiabatic, rwDescription, homogeneous, isotropic,
      thermal⟩
  exact context.framework
    |>.standard_model_calculation_retains_flatness_source_formula
      context.initial below radiation adiabatic rwDescription homogeneous
        isotropic thermal calculation

theorem standard_problems_route_recovers_horizon_source_formula
    (context : SemanticContext T)
    (setup : context.interpretAtom .standardModelSetup)
    (calculation :
      context.framework.StandardProblemsCalculation context.initial) :
    context.interpretAtom .standardHorizonSourceFormula := by
  rcases setup with
    ⟨below, radiation, adiabatic, rwDescription, homogeneous, isotropic,
      thermal⟩
  exact context.framework
    |>.standard_model_calculation_retains_horizon_source_formula
      context.initial below radiation adiabatic rwDescription homogeneous
        isotropic thermal calculation

theorem entropy_resolution_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.interpretAtom .entropyIncreaseSetup)
    (calculation :
      context.framework.EntropyResolutionCalculation context.initial) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .entropyResolution := by
  have setupClaim := atomClaim context .entropySetup .entropyIncreaseSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .entropyCalculation
    .entropyResolutionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        entropyResolutionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEntropySetup, .stateEntropyCalculation,
        .deriveEntropyResolution, .retainDisplacedHorizon]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEntropySetup
        .entropySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateEntropyCalculation
        .entropyCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEntropyResolution
        [.entropySetup, .entropyCalculation] .entropyResolution (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.entropySetup, .entropyCalculation] premises .entropySetup
          .entropyIncreaseSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.entropySetup, .entropyCalculation] premises .entropyCalculation
          .entropyResolutionCalculation (by simp) (by rfl)
      rcases setupFromPremises with ⟨entropy, flatness, horizon⟩
      have result := calculationFromPremises entropy flatness horizon
      exact atomClaim context .entropyResolution .entropyResolvesBothProblems
        (by rfl) ⟨result.1, result.2.1, result.2.2.1⟩
    · apply certifyPremiseAwareStep context .retainDisplacedHorizon
        [.entropySetup, .entropyCalculation] .displacedHorizon (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.entropySetup, .entropyCalculation] premises .entropySetup
          .entropyIncreaseSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.entropySetup, .entropyCalculation] premises .entropyCalculation
          .entropyResolutionCalculation (by simp) (by rfl)
      rcases setupFromPremises with ⟨entropy, flatness, horizon⟩
      have result := calculationFromPremises entropy flatness horizon
      exact atomClaim context .displacedHorizon .horizonMovedNotRemoved
        (by rfl) ⟨result.2.2.2.1, result.2.2.2.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds entropyResolutionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .entropyResolution entropyResolutionRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem false_vacuum_mechanism_route_is_semantically_realized
    (context : SemanticContext T)
    (entropyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entropyResolution)
    (setup : context.interpretAtom .falseVacuumSetup)
    (calculation :
      context.framework.FalseVacuumMechanismCalculation
        context.initial context.phase context.rate)
    (nucleationSetup : context.interpretAtom .actualNucleationSetup)
    (poissonProcess : context.interpretAtom .actualPoissonBirthProcess)
    (nucleationIntegration : context.interpretAtom .actualNucleationIntegration)
    (retainedSetup : context.interpretAtom .retainedNucleationSetup)
    (retainedProcess : context.interpretAtom .retainedNucleationProcess)
    (retainedCalculation : context.interpretAtom .retainedNucleationCalculation)
    (tunnelingCalculation : context.interpretAtom .tunnelingNucleationFormula) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .falseVacuumMechanism := by
  have setupClaim := atomClaim context .vacuumSetup .falseVacuumSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .vacuumCalculation
    .falseVacuumMechanismCalculation (by rfl) calculation
  have nucleationSetupClaim := atomClaim context .nucleationSetup .actualNucleationSetup
    (by rfl) nucleationSetup
  have poissonProcessClaim := atomClaim context .poissonBirthProcess .actualPoissonBirthProcess
    (by rfl) poissonProcess
  have integrationClaim := atomClaim context .nucleationIntegration .actualNucleationIntegration
    (by rfl) nucleationIntegration
  have retainedSetupClaim := atomClaim context .retainedNucleationSetup .retainedNucleationSetup
    (by rfl) retainedSetup
  have retainedProcessClaim := atomClaim context .retainedNucleationProcess .retainedNucleationProcess
    (by rfl) retainedProcess
  have retainedCalculationClaim := atomClaim context .retainedNucleationCalculation .retainedNucleationCalculation
    (by rfl) retainedCalculation
  have tunnelingCalculationClaim := atomClaim context .tunnelingNucleationCalculation .tunnelingNucleationFormula
    (by rfl) tunnelingCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        falseVacuumMechanismRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateVacuumSetup, .stateVacuumCalculation,
        .retainVacuumSourceFormula, .deriveAcceleratedExpansion,
        .deriveReheatingEntropy,
        .stateNucleationSetup, .statePoissonBirthProcess,
        .stateNucleationIntegration, .deriveNucleationSourceFormula,
        .stateRetainedNucleationSetup, .stateRetainedNucleationProcess,
        .stateRetainedNucleationCalculation, .deriveRetainedNucleationFormula,
        .stateTunnelingNucleationCalculation, .deriveTunnelingExpansionFormula,
        .realizeProblemResolution, .assessExpansionPlausibility]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateVacuumSetup
        .vacuumSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateVacuumCalculation
        .vacuumCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainVacuumSourceFormula
        [.vacuumSetup, .vacuumCalculation] .vacuumSourceFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.vacuumSetup, .vacuumCalculation] premises .vacuumSetup
          .falseVacuumSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.vacuumSetup, .vacuumCalculation] premises .vacuumCalculation
          .falseVacuumMechanismCalculation (by simp) (by rfl)
      rcases setupFromPremises with
        ⟨transition, lowRate, supercooling, falseVacuum, positive,
          dominates, lorentz, tunneling, smallRate⟩
      exact atomClaim context .vacuumSourceFormula
        .falseVacuumExpansionSourceFormula (by rfl)
        (context.framework
          |>.false_vacuum_supercooling_retains_expansion_source_formula
            context.initial context.phase context.rate transition lowRate
              supercooling falseVacuum positive dominates lorentz tunneling
                smallRate calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveAcceleratedExpansion
        [.vacuumSetup, .vacuumCalculation] .acceleratedExpansion
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.vacuumSetup, .vacuumCalculation] premises .vacuumSetup
          .falseVacuumSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.vacuumSetup, .vacuumCalculation] premises .vacuumCalculation
          .falseVacuumMechanismCalculation (by simp) (by rfl)
      rcases setupFromPremises with
        ⟨transition, lowRate, supercooling, falseVacuum, positive,
          dominates, lorentz, tunneling, smallRate⟩
      have result := calculationFromPremises transition lowRate supercooling
        falseVacuum positive dominates lorentz tunneling smallRate
      exact atomClaim context .acceleratedExpansion
        .negativePressureAndExponentialExpansion (by rfl)
        ⟨result.2.2.2.2.2.1, result.2.2.2.2.2.2.1,
          result.2.2.2.2.2.2.2.1,
          result.2.2.2.2.2.2.2.2.2.1⟩
    · apply certifyPremiseAwareStep context .deriveReheatingEntropy
        [.vacuumSetup, .vacuumCalculation] .reheatingEntropy (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.vacuumSetup, .vacuumCalculation] premises .vacuumSetup
          .falseVacuumSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.vacuumSetup, .vacuumCalculation] premises .vacuumCalculation
          .falseVacuumMechanismCalculation (by simp) (by rfl)
      rcases setupFromPremises with
        ⟨transition, lowRate, supercooling, falseVacuum, positive,
          dominates, lorentz, tunneling, smallRate⟩
      have result := calculationFromPremises transition lowRate supercooling
        falseVacuum positive dominates lorentz tunneling smallRate
      exact atomClaim context .reheatingEntropy .reheatingAndEntropyProduction
        (by rfl)
        ⟨result.1, result.2.1, result.2.2.1,
          result.2.2.2.1, result.2.2.2.2.1,
          result.2.2.2.2.2.2.2.2.1⟩
    · exact certifyPremiseFreeStep context .stateNucleationSetup .nucleationSetup
        (by decide) nucleationSetupClaim
    · exact certifyPremiseFreeStep context .statePoissonBirthProcess .poissonBirthProcess
        (by decide) poissonProcessClaim
    · exact certifyPremiseFreeStep context .stateNucleationIntegration .nucleationIntegration
        (by decide) integrationClaim
    · apply certifyPremiseAwareStep context .deriveNucleationSourceFormula
        [.nucleationSetup, .poissonBirthProcess, .nucleationIntegration]
        .nucleationSourceFormula (by decide)
      intro premises
      have setupInput := atomOfPremise context
        [.nucleationSetup, .poissonBirthProcess, .nucleationIntegration]
        premises .nucleationSetup .actualNucleationSetup (by simp) (by rfl)
      have processInput := atomOfPremise context
        [.nucleationSetup, .poissonBirthProcess, .nucleationIntegration]
        premises .poissonBirthProcess .actualPoissonBirthProcess (by simp) (by rfl)
      have integralInput := atomOfPremise context
        [.nucleationSetup, .poissonBirthProcess, .nucleationIntegration]
        premises .nucleationIntegration .actualNucleationIntegration (by simp) (by rfl)
      exact atomClaim context .nucleationSourceFormula .actualNucleationSourceFormula (by rfl)
        (context.framework.actual_nucleation_inputs_derive_the_source_survival_formula
          context.initial context.phase context.rate setupInput processInput integralInput)
    · exact certifyPremiseFreeStep context .stateRetainedNucleationSetup .retainedNucleationSetup
        (by decide) retainedSetupClaim
    · exact certifyPremiseFreeStep context .stateRetainedNucleationProcess .retainedNucleationProcess
        (by decide) retainedProcessClaim
    · exact certifyPremiseFreeStep context .stateRetainedNucleationCalculation .retainedNucleationCalculation
        (by decide) retainedCalculationClaim
    · apply certifyPremiseAwareStep context .deriveRetainedNucleationFormula
        [.retainedNucleationSetup, .retainedNucleationProcess, .retainedNucleationCalculation]
        .retainedNucleationFormula (by decide)
      intro premises
      have setupInput := atomOfPremise context
        [.retainedNucleationSetup, .retainedNucleationProcess, .retainedNucleationCalculation]
        premises .retainedNucleationSetup .retainedNucleationSetup (by simp) (by rfl)
      have processInput := atomOfPremise context
        [.retainedNucleationSetup, .retainedNucleationProcess, .retainedNucleationCalculation]
        premises .retainedNucleationProcess .retainedNucleationProcess (by simp) (by rfl)
      have integralInput := atomOfPremise context
        [.retainedNucleationSetup, .retainedNucleationProcess, .retainedNucleationCalculation]
        premises .retainedNucleationCalculation .retainedNucleationCalculation (by simp) (by rfl)
      exact atomClaim context .retainedNucleationFormula .retainedNucleationSourceFormula (by rfl)
        (context.framework.retained_nucleation_inputs_derive_the_source_asymptotic_formula
          context.initial context.phase setupInput processInput integralInput)
    · exact certifyPremiseFreeStep context .stateTunnelingNucleationCalculation .tunnelingNucleationCalculation
        (by decide) tunnelingCalculationClaim
    · apply certifyPremiseAwareStep context .deriveTunnelingExpansionFormula
        [.tunnelingNucleationCalculation] .tunnelingExpansionFormula (by decide)
      intro premises
      have tunnelingInput := atomOfPremise context [.tunnelingNucleationCalculation]
        premises .tunnelingNucleationCalculation .tunnelingNucleationFormula (by simp) (by rfl)
      exact atomClaim context .tunnelingExpansionFormula .tunnelingExpansionFormula (by rfl)
        (context.framework.imported_tunneling_law_derives_double_exponential_parameter_dependence
          context.initial context.phase tunnelingInput)
    · apply certifyPremiseAwareStep context .realizeProblemResolution
        [.entropyResolution, .acceleratedExpansion, .reheatingEntropy]
          .mechanismResolution (by decide)
      intro premises
      have entropyFromPremises := atomOfPremise context
        [.entropyResolution, .acceleratedExpansion, .reheatingEntropy]
          premises .entropyResolution .entropyResolvesBothProblems
            (by simp) (by rfl)
      have expansionFromPremises := atomOfPremise context
        [.entropyResolution, .acceleratedExpansion, .reheatingEntropy]
          premises .acceleratedExpansion
            .negativePressureAndExponentialExpansion (by simp) (by rfl)
      have reheatingFromPremises := atomOfPremise context
        [.entropyResolution, .acceleratedExpansion, .reheatingEntropy]
          premises .reheatingEntropy .reheatingAndEntropyProduction
            (by simp) (by rfl)
      exact atomClaim context .mechanismResolution
        .inflationaryMechanismResolvesProblems (by rfl)
        ⟨entropyFromPremises.1, entropyFromPremises.2.1,
          expansionFromPremises.2.2.2,
          reheatingFromPremises.2.2.2.2.2⟩
    · apply certifyPremiseAwareStep context .assessExpansionPlausibility
        [.vacuumSetup, .vacuumCalculation, .retainedNucleationFormula,
          .tunnelingExpansionFormula] .expansionPlausibility
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.vacuumSetup, .vacuumCalculation, .retainedNucleationFormula,
          .tunnelingExpansionFormula] premises .vacuumSetup
          .falseVacuumSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.vacuumSetup, .vacuumCalculation, .retainedNucleationFormula,
          .tunnelingExpansionFormula] premises .vacuumCalculation
          .falseVacuumMechanismCalculation (by simp) (by rfl)
      have retainedFromPremises := atomOfPremise context
        [.vacuumSetup, .vacuumCalculation, .retainedNucleationFormula,
          .tunnelingExpansionFormula] premises .retainedNucleationFormula
          .retainedNucleationSourceFormula (by simp) (by rfl)
      have tunnelingFromPremises := atomOfPremise context
        [.vacuumSetup, .vacuumCalculation, .retainedNucleationFormula,
          .tunnelingExpansionFormula] premises .tunnelingExpansionFormula
          .tunnelingExpansionFormula (by simp) (by rfl)
      rcases setupFromPremises with
        ⟨transition, lowRate, supercooling, falseVacuum, positive,
          dominates, lorentz, tunneling, smallRate⟩
      have result := calculationFromPremises transition lowRate supercooling
        falseVacuum positive dominates lorentz tunneling smallRate
      exact atomClaim context .expansionPlausibility .hugeExpansionPlausibility
        (by rfl) ⟨result.2.2.2.2.2.2.2.2.2.2.1, retainedFromPremises, tunnelingFromPremises⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds falseVacuumMechanismRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.entropyResolution]
    intro routeId routeMem
    simp at routeMem
    simpa [routeMem] using entropyCertificate
  exact certifyRoute context .falseVacuumMechanism falseVacuumMechanismRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem false_vacuum_mechanism_route_exposes_source_formula
    (context : SemanticContext T)
    (setup : context.interpretAtom .falseVacuumSetup)
    (calculation :
      context.framework.FalseVacuumMechanismCalculation
        context.initial context.phase context.rate) :
    context.interpretAtom .falseVacuumExpansionSourceFormula := by
  rcases setup with
    ⟨transition, lowRate, supercooling, falseVacuum, positive,
      dominates, lorentz, tunneling, smallRate⟩
  exact context.framework
    |>.false_vacuum_supercooling_retains_expansion_source_formula
      context.initial context.phase context.rate transition lowRate
        supercooling falseVacuum positive dominates lorentz tunneling
          smallRate calculation

theorem local_patch_route_is_semantically_realized
    (context : SemanticContext T)
    (entropyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entropyResolution)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .falseVacuumMechanism)
    (patchSetup : context.interpretAtom .localPatchSetup)
    (smoothingInputs : context.interpretAtom .localSmoothingInputs)
    (calculation :
      context.framework.LocalPatchCalculation
        context.initial context.region) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localPatch := by
  have patchSetupClaim := atomClaim context .patchSetup .localPatchSetup
    (by rfl) patchSetup
  have smoothingClaim := atomClaim context .smoothingInputs
    .localSmoothingInputs (by rfl) smoothingInputs
  have calculationClaim := atomClaim context .patchCalculation
    .localPatchCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom localPatchRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePatchSetup, .stateSmoothingInputs,
        .statePatchCalculation, .deriveEnlargedPatch,
        .rejectGlobalHomogeneityRequirement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePatchSetup
        .patchSetup (by decide) patchSetupClaim
    · exact certifyPremiseFreeStep context .stateSmoothingInputs
        .smoothingInputs (by decide) smoothingClaim
    · exact certifyPremiseFreeStep context .statePatchCalculation
        .patchCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEnlargedPatch
        [.acceleratedExpansion, .patchSetup, .smoothingInputs,
          .patchCalculation]
          .enlargedPatch (by decide)
      intro premises
      have expansionFromPremises := atomOfPremise context
        [.acceleratedExpansion, .patchSetup, .smoothingInputs,
          .patchCalculation]
          premises .acceleratedExpansion
            .negativePressureAndExponentialExpansion (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.acceleratedExpansion, .patchSetup, .smoothingInputs,
          .patchCalculation]
          premises .patchSetup .localPatchSetup (by simp) (by rfl)
      have smoothingFromPremises := atomOfPremise context
        [.acceleratedExpansion, .patchSetup, .smoothingInputs,
          .patchCalculation]
          premises .smoothingInputs .localSmoothingInputs (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.acceleratedExpansion, .patchSetup, .smoothingInputs,
          .patchCalculation]
          premises .patchCalculation .localPatchCalculation (by simp) (by rfl)
      rcases setupFromPremises with ⟨chaotic, hot⟩
      rcases smoothingFromPremises with
        ⟨thermalization, anisotropy, inhomogeneity⟩
      have result := calculationFromPremises chaotic hot thermalization
        anisotropy inhomogeneity expansionFromPremises.2.2.1
      exact atomClaim context .enlargedPatch .localPatchBecomesObservedRegion
        (by rfl)
        ⟨result.1, result.2.1, result.2.2.1,
          result.2.2.2.1, result.2.2.2.2.1⟩
    · apply certifyPremiseAwareStep context
        .rejectGlobalHomogeneityRequirement
        [.acceleratedExpansion, .patchSetup, .smoothingInputs,
          .patchCalculation]
          .noGlobalHomogeneity (by decide)
      intro premises
      have expansionFromPremises := atomOfPremise context
        [.acceleratedExpansion, .patchSetup, .smoothingInputs,
          .patchCalculation]
          premises .acceleratedExpansion
            .negativePressureAndExponentialExpansion (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.acceleratedExpansion, .patchSetup, .smoothingInputs,
          .patchCalculation]
          premises .patchSetup .localPatchSetup (by simp) (by rfl)
      have smoothingFromPremises := atomOfPremise context
        [.acceleratedExpansion, .patchSetup, .smoothingInputs,
          .patchCalculation]
          premises .smoothingInputs .localSmoothingInputs (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.acceleratedExpansion, .patchSetup, .smoothingInputs,
          .patchCalculation]
          premises .patchCalculation .localPatchCalculation (by simp) (by rfl)
      rcases setupFromPremises with ⟨chaotic, hot⟩
      rcases smoothingFromPremises with
        ⟨thermalization, anisotropy, inhomogeneity⟩
      have result := calculationFromPremises chaotic hot thermalization
        anisotropy inhomogeneity expansionFromPremises.2.2.1
      exact atomClaim context .noGlobalHomogeneity
        .globalHomogeneityNotRequired (by rfl) result.2.2.2.2.2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds localPatchRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.falseVacuumMechanism, .entropyResolution]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact vacuumCertificate
    · exact entropyCertificate
  exact certifyRoute context .localPatch localPatchRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem conserved_quantities_route_is_semantically_realized
    (context : SemanticContext T)
    (entropyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entropyResolution)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .falseVacuumMechanism)
    (chargeSetup : context.interpretAtom .conservedQuantitySetup)
    (dilution :
      context.framework.ConservedQuantityDilutionForPhase
        context.quantity context.initial context.phase)
    (baryonSetup : context.interpretAtom .baryonRecoverySetup)
    (baryon :
      context.framework.BaryonRecoveryCalculation context.initial) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conservedQuantities := by
  have chargeSetupClaim := atomClaim context .chargeSetup
    .conservedQuantitySetup (by rfl) chargeSetup
  have dilutionClaim := atomClaim context .dilutionCalculation
    .conservedQuantityDilutionCalculation (by rfl) dilution
  have baryonSetupClaim := atomClaim context .baryonSetup
    .baryonRecoverySetup (by rfl) baryonSetup
  have baryonCalculationClaim := atomClaim context .baryonCalculation
    .baryonRecoveryCalculation (by rfl) baryon
  have stepsSound :
      argument.StepsSound context.interpretAtom
        conservedQuantitiesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateChargeSetup, .stateDilutionCalculation,
        .deriveDilutedCharge, .stateBaryonSetup,
        .stateBaryonCalculation, .deriveBaryonQualification]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateChargeSetup
        .chargeSetup (by decide) chargeSetupClaim
    · exact certifyPremiseFreeStep context .stateDilutionCalculation
        .dilutionCalculation (by decide) dilutionClaim
    · apply certifyPremiseAwareStep context .deriveDilutedCharge
        [.reheatingEntropy, .chargeSetup, .dilutionCalculation]
          .dilutedCharge (by decide)
      intro premises
      have reheatingFromPremises := atomOfPremise context
        [.reheatingEntropy, .chargeSetup, .dilutionCalculation]
          premises .reheatingEntropy .reheatingAndEntropyProduction
            (by simp) (by rfl)
      have conservedFromPremises := atomOfPremise context
        [.reheatingEntropy, .chargeSetup, .dilutionCalculation]
          premises .chargeSetup .conservedQuantitySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.reheatingEntropy, .chargeSetup, .dilutionCalculation]
          premises .dilutionCalculation
            .conservedQuantityDilutionCalculation (by simp) (by rfl)
      have result := calculationFromPremises conservedFromPremises
        reheatingFromPremises.2.2.1
      exact atomClaim context .dilutedCharge .conservedQuantityDiluted
        (by rfl) result
    · exact certifyPremiseFreeStep context .stateBaryonSetup
        .baryonSetup (by decide) baryonSetupClaim
    · exact certifyPremiseFreeStep context .stateBaryonCalculation
        .baryonCalculation (by decide) baryonCalculationClaim
    · apply certifyPremiseAwareStep context .deriveBaryonQualification
        [.dilutedCharge, .baryonSetup, .baryonCalculation]
          .baryonQualification (by decide)
      intro premises
      have dilutedFromPremises := atomOfPremise context
        [.dilutedCharge, .baryonSetup, .baryonCalculation]
          premises .dilutedCharge .conservedQuantityDiluted
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.dilutedCharge, .baryonSetup, .baryonCalculation]
          premises .baryonSetup .baryonRecoverySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.dilutedCharge, .baryonSetup, .baryonCalculation]
          premises .baryonCalculation .baryonRecoveryCalculation
            (by simp) (by rfl)
      rcases setupFromPremises with
        ⟨quantityIsBaryon, exactFailure, violation, regeneration⟩
      have baryonDiluted :
          context.framework.dilutedBelowMeasurability
            context.framework.baryonNumber context.initial := by
        simpa [quantityIsBaryon] using dilutedFromPremises.1
      have result := calculationFromPremises baryonDiluted violation
        regeneration
      exact atomClaim context .baryonQualification .baryonQualification
        (by rfl) ⟨exactFailure, result⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds conservedQuantitiesRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.falseVacuumMechanism, .entropyResolution]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact vacuumCertificate
    · exact entropyCertificate
  exact certifyRoute context .conservedQuantities conservedQuantitiesRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem monopoles_route_is_semantically_realized
    (context : SemanticContext T)
    (monopoleSetup : context.interpretAtom .monopoleSetup)
    (monopoleCalculation :
      context.interpretAtom .monopoleProductionCalculation)
    (rateUncertainty :
      context.interpretAtom .nucleationRateModelUncertainty) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .monopoles := by
  have setupClaim := atomClaim context .monopoleSetup .monopoleSetup
    (by rfl) monopoleSetup
  have calculationClaim := atomClaim context .monopoleCalculation
    .monopoleProductionCalculation (by rfl) monopoleCalculation
  have uncertaintyClaim := atomClaim context .rateUncertainty
    .nucleationRateModelUncertainty (by rfl) rateUncertainty
  have stepsSound :
      argument.StepsSound context.interpretAtom monopolesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMonopoleSetup, .retainMonopoleHorizonFormula,
        .retainStrongTransitionMonopoleRevisionFormula,
        .stateMonopoleCalculation,
        .deriveMonopoleConclusion, .retainRateUncertainty]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMonopoleSetup
        .monopoleSetup (by decide) setupClaim
    · apply certifyPremiseAwareStep context .retainMonopoleHorizonFormula
        [.monopoleSetup] .monopoleHorizonFormula (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.monopoleSetup] premises .monopoleSetup .monopoleSetup
          (by simp) (by rfl)
      rcases setupFromPremises with
        ⟨_gut, _stable, _uncorrelated, _coalescence, _absent,
          _overproduction, bound, _revision, _supercooling⟩
      exact atomClaim context .monopoleHorizonFormula
        .monopoleHorizonSourceFormula (by rfl) bound
    · apply certifyPremiseAwareStep context
        .retainStrongTransitionMonopoleRevisionFormula
        [.monopoleSetup] .strongTransitionMonopoleRevisionFormula (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.monopoleSetup] premises .monopoleSetup .monopoleSetup
          (by simp) (by rfl)
      rcases setupFromPremises with
        ⟨_gut, _stable, _uncorrelated, _coalescence, _absent,
          _overproduction, _bound, revision, _supercooling⟩
      exact atomClaim context .strongTransitionMonopoleRevisionFormula
        .strongTransitionMonopoleRevisionSourceFormula (by rfl) revision
    · exact certifyPremiseFreeStep context .stateMonopoleCalculation
        .monopoleCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMonopoleConclusion
        [.monopoleSetup, .monopoleHorizonFormula,
          .strongTransitionMonopoleRevisionFormula, .monopoleCalculation]
        .monopoleConclusion
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.monopoleSetup, .monopoleHorizonFormula,
          .strongTransitionMonopoleRevisionFormula, .monopoleCalculation]
        premises .monopoleSetup
          .monopoleSetup (by simp) (by rfl)
      have horizonFromPremises := atomOfPremise context
        [.monopoleSetup, .monopoleHorizonFormula,
          .strongTransitionMonopoleRevisionFormula, .monopoleCalculation]
        premises .monopoleHorizonFormula .monopoleHorizonSourceFormula
          (by simp) (by rfl)
      have revisionFromPremises := atomOfPremise context
        [.monopoleSetup, .monopoleHorizonFormula,
          .strongTransitionMonopoleRevisionFormula, .monopoleCalculation]
        premises .strongTransitionMonopoleRevisionFormula
          .strongTransitionMonopoleRevisionSourceFormula
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.monopoleSetup, .monopoleHorizonFormula,
          .strongTransitionMonopoleRevisionFormula, .monopoleCalculation]
        premises
          .monopoleCalculation .monopoleProductionCalculation
            (by simp) (by rfl)
      rcases setupFromPremises with
        ⟨gut, stable, uncorrelated, coalescence, absent, overproduction,
          _bound, _revision, supercooling⟩
      rcases calculationFromPremises with ⟨kibbleCalculation, calculation⟩
      have result :=
        context.framework.monopole_production_problem_also_favors_inflation
          context.initial context.phase context.bubbleFamily context.defect
            context.rate gut stable uncorrelated coalescence
              kibbleCalculation absent overproduction horizonFromPremises
                revisionFromPremises supercooling calculation
      exact atomClaim context .monopoleConclusion
        .monopoleSuppressionAndPressureForInflation (by rfl) result
    · exact certifyPremiseFreeStep context .retainRateUncertainty
        .rateUncertainty (by decide) uncertaintyClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds monopolesRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .monopoles monopolesRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem monopoles_route_recovers_horizon_source_formula
    (context : SemanticContext T)
    (setup : context.interpretAtom .monopoleSetup) :
    context.interpretAtom .monopoleHorizonSourceFormula := by
  rcases setup with
    ⟨_gut, _stable, _uncorrelated, _coalescence, _absent, _overproduction,
      bound, _revision, _supercooling⟩
  exact bound

theorem monopoles_route_recovers_strong_transition_revision_formula
    (context : SemanticContext T)
    (setup : context.interpretAtom .monopoleSetup) :
    context.interpretAtom .strongTransitionMonopoleRevisionSourceFormula := by
  rcases setup with
    ⟨_gut, _stable, _uncorrelated, _coalescence, _absent, _overproduction,
      _bound, revision, _supercooling⟩
  exact revision

theorem graceful_exit_route_is_semantically_realized
    (context : SemanticContext T)
    (entropyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entropyResolution)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .falseVacuumMechanism)
    (exitSetup : context.interpretAtom .gracefulExitSetup)
    (integratedApproximation : context.interpretAtom .integratedNucleationApproximation)
    (spatialAveraging : context.interpretAtom .selectedSpatialAveraging)
    (regimeAssessment :
      context.framework.PercolationRegimeAssessment
        context.initial context.phase context.rate)
    (percolationCalculation :
      context.framework.PercolationCalculation
        context.initial context.phase context.rate)
    (thermalizationCalculation :
      context.framework.ClusterThermalizationCalculation
        context.initial context.phase)
    (exitAssessment :
      context.framework.GracefulExitAssessment
        context.initial context.phase) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gracefulExit := by
  have setupClaim := atomClaim context .exitSetup .gracefulExitSetup
    (by rfl) exitSetup
  have integratedClaim := atomClaim context .integratedNucleationApproximation
    .integratedNucleationApproximation (by rfl) integratedApproximation
  have spatialClaim := atomClaim context .selectedSpatialAveraging
    .selectedSpatialAveraging (by rfl) spatialAveraging
  have percolationExpectationClaim := atomClaim context
    .percolationExpectation .percolationRegimeExpectation
      (by rfl) regimeAssessment
  have percolationCalculationClaim := atomClaim context
    .percolationCalculation .percolationCalculation
      (by rfl) percolationCalculation
  have clusterCalculationClaim := atomClaim context .clusterCalculation
    .clusterThermalizationCalculation (by rfl) thermalizationCalculation
  have calculationClaim := atomClaim context .exitCalculation
    .gracefulExitCalculation (by rfl) exitAssessment
  have stepsSound :
      argument.StepsSound context.interpretAtom gracefulExitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExitSetup, .stateIntegratedNucleationApproximation,
        .stateSelectedSpatialAveraging, .deriveNearlyCompleteConvertedVolume,
        .statePercolationExpectation,
        .statePercolationCalculation,
        .deriveVolumeConnectivityDistinction,
        .derivePercolationOutcome,
        .stateClusterCalculation, .stateExitCalculation,
        .deriveClusterFailure, .deriveInhomogeneousExit,
        .assessOriginalNonviability]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateExitSetup
        .exitSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateIntegratedNucleationApproximation
        .integratedNucleationApproximation (by decide) integratedClaim
    · exact certifyPremiseFreeStep context .stateSelectedSpatialAveraging
        .selectedSpatialAveraging (by decide) spatialClaim
    · apply certifyPremiseAwareStep context .deriveNearlyCompleteConvertedVolume
        [.nucleationSourceFormula, .retainedNucleationFormula,
          .integratedNucleationApproximation, .selectedSpatialAveraging]
        .nearlyCompleteConvertedVolume (by decide)
      intro premises
      have actualFromPremises := atomOfPremise context
        [.nucleationSourceFormula, .retainedNucleationFormula,
          .integratedNucleationApproximation, .selectedSpatialAveraging]
        premises .nucleationSourceFormula .actualNucleationSourceFormula (by simp) (by rfl)
      have retainedFromPremises := atomOfPremise context
        [.nucleationSourceFormula, .retainedNucleationFormula,
          .integratedNucleationApproximation, .selectedSpatialAveraging]
        premises .retainedNucleationFormula .retainedNucleationSourceFormula (by simp) (by rfl)
      have integratedFromPremises := atomOfPremise context
        [.nucleationSourceFormula, .retainedNucleationFormula,
          .integratedNucleationApproximation, .selectedSpatialAveraging]
        premises .integratedNucleationApproximation .integratedNucleationApproximation (by simp) (by rfl)
      have spatialFromPremises := atomOfPremise context
        [.nucleationSourceFormula, .retainedNucleationFormula,
          .integratedNucleationApproximation, .selectedSpatialAveraging]
        premises .selectedSpatialAveraging .selectedSpatialAveraging (by simp) (by rfl)
      exact atomClaim context .nearlyCompleteConvertedVolume .nearlyCompleteConvertedVolume (by rfl)
        (context.framework.source_survival_and_selected_spatial_averaging_give_large_converted_fraction
          context.initial context.phase context.rate actualFromPremises
          retainedFromPremises integratedFromPremises spatialFromPremises)
    · exact certifyPremiseFreeStep context .statePercolationExpectation
        .percolationExpectation (by decide) percolationExpectationClaim
    · exact certifyPremiseFreeStep context .statePercolationCalculation
        .percolationCalculation (by decide) percolationCalculationClaim
    · apply certifyPremiseAwareStep context
        .deriveVolumeConnectivityDistinction
        [.nearlyCompleteConvertedVolume, .exitSetup, .percolationExpectation, .percolationCalculation]
          .volumeConnectivityDistinction (by decide)
      intro premises
      have volumeFromPremises := atomOfPremise context
        [.nearlyCompleteConvertedVolume, .exitSetup, .percolationExpectation, .percolationCalculation]
          premises .nearlyCompleteConvertedVolume .nearlyCompleteConvertedVolume (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.nearlyCompleteConvertedVolume, .exitSetup, .percolationExpectation, .percolationCalculation]
          premises .exitSetup .gracefulExitSetup (by simp) (by rfl)
      have expectationFromPremises := atomOfPremise context
        [.nearlyCompleteConvertedVolume, .exitSetup, .percolationExpectation, .percolationCalculation]
          premises .percolationExpectation .percolationRegimeExpectation
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.nearlyCompleteConvertedVolume, .exitSetup, .percolationExpectation, .percolationCalculation]
          premises .percolationCalculation .percolationCalculation
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.presumed_subcritical_rate_allows_large_fraction_without_percolation
            context.initial context.phase context.rate volumeFromPremises setupFromPremises.1
              expectationFromPremises calculationFromPremises
      exact atomClaim context .volumeConnectivityDistinction
        .largeConvertedFractionWithoutPercolation (by rfl) result
    · apply certifyPremiseAwareStep context .derivePercolationOutcome
        [.exitSetup, .percolationExpectation, .percolationCalculation]
          .percolationOutcome (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.exitSetup, .percolationExpectation, .percolationCalculation]
          premises .exitSetup .gracefulExitSetup (by simp) (by rfl)
      have expectationFromPremises := atomOfPremise context
        [.exitSetup, .percolationExpectation, .percolationCalculation]
          premises .percolationExpectation .percolationRegimeExpectation
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.exitSetup, .percolationExpectation, .percolationCalculation]
          premises .percolationCalculation .percolationCalculation
            (by simp) (by rfl)
      have result :=
        context.framework.presumed_subcritical_rate_yields_finite_clusters
          context.initial context.phase context.rate setupFromPremises.1
            expectationFromPremises calculationFromPremises
      exact atomClaim context .percolationOutcome
        .noPercolationAndFiniteClusters (by rfl) result
    · exact certifyPremiseFreeStep context .stateClusterCalculation
        .clusterCalculation (by decide) clusterCalculationClaim
    · exact certifyPremiseFreeStep context .stateExitCalculation
        .exitCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveClusterFailure
        [.exitSetup, .percolationOutcome, .clusterCalculation]
          .clusterFailure (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.exitSetup, .percolationOutcome, .clusterCalculation]
          premises .exitSetup .gracefulExitSetup (by simp) (by rfl)
      have percolationFromPremises := atomOfPremise context
        [.exitSetup, .percolationOutcome, .clusterCalculation]
          premises .percolationOutcome .noPercolationAndFiniteClusters
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.exitSetup, .percolationOutcome, .clusterCalculation]
          premises .clusterCalculation .clusterThermalizationCalculation
            (by simp) (by rfl)
      have insufficient :=
        context.framework.finite_clusters_block_large_bubble_thermalization
          context.initial context.phase setupFromPremises.2.2.1
            setupFromPremises.2.2.2.1 setupFromPremises.2.2.2.2.1
              percolationFromPremises.2.1 percolationFromPremises.2.2
                calculationFromPremises
      exact atomClaim context .clusterFailure
        .noPercolationAndInsufficientThermalization (by rfl)
        ⟨percolationFromPremises.2.1, insufficient⟩
    · apply certifyPremiseAwareStep context .deriveInhomogeneousExit
        [.exitSetup, .exitCalculation, .clusterFailure]
          .inhomogeneousExit (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.exitSetup, .exitCalculation, .clusterFailure]
          premises .exitSetup .gracefulExitSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.exitSetup, .exitCalculation, .clusterFailure]
          premises .exitCalculation .gracefulExitCalculation
            (by simp) (by rfl)
      have clusterFromPremises := atomOfPremise context
        [.exitSetup, .exitCalculation, .clusterFailure]
          premises .clusterFailure .noPercolationAndInsufficientThermalization
            (by simp) (by rfl)
      have result :=
        context.framework.failed_large_bubble_thermalization_yields_inhomogeneous_exit
          context.initial context.phase setupFromPremises.2.1
            clusterFromPremises.2 calculationFromPremises
      exact atomClaim context .inhomogeneousExit
        .grossInhomogeneityAndNoSmoothExit (by rfl) result
    · apply certifyPremiseAwareStep context .assessOriginalNonviability
        [.exitSetup, .acceleratedExpansion, .inhomogeneousExit]
          .nonviableOriginalScenario (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.exitSetup, .acceleratedExpansion, .inhomogeneousExit]
          premises .exitSetup .gracefulExitSetup (by simp) (by rfl)
      have expansionFromPremises := atomOfPremise context
        [.exitSetup, .acceleratedExpansion, .inhomogeneousExit]
          premises .acceleratedExpansion
            .negativePressureAndExponentialExpansion (by simp) (by rfl)
      have exitFromPremises := atomOfPremise context
        [.exitSetup, .acceleratedExpansion, .inhomogeneousExit]
          premises .inhomogeneousExit .grossInhomogeneityAndNoSmoothExit
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.unacceptable_graceful_exit_effect_makes_original_scenario_nonviable
            context.initial setupFromPremises.2.2.2.2.2.1
              expansionFromPremises.2.2.2 exitFromPremises.2.2.1
                setupFromPremises.2.2.2.2.2.2
      exact atomClaim context .nonviableOriginalScenario
        .originalScenarioNonviable (by rfl) result
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gracefulExitRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.falseVacuumMechanism, .entropyResolution]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact vacuumCertificate
    · exact entropyCertificate
  exact certifyRoute context .gracefulExit gracefulExitRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem modification_outlook_route_is_semantically_realized
    (context : SemanticContext T)
    (entropyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entropyResolution)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .falseVacuumMechanism)
    (exitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gracefulExit)
    (modificationSetup : context.interpretAtom .modificationSetup)
    (assessment :
      context.framework.ModificationAssessment
        context.initial context.phase context.rate)
    (requirements :
      context.framework.ViableModificationEstablishmentRequirements
        context.initial context.phase) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modificationOutlook := by
  have setupClaim := atomClaim context .modificationSetup
    .modificationSetup (by rfl) modificationSetup
  have calculationClaim := atomClaim context .modificationCalculation
    .modificationAssessment (by rfl) assessment
  have requirementsClaim := atomClaim context .modificationRequirements
    .modificationEstablishmentRequirements (by rfl) requirements
  have stepsSound :
      argument.StepsSound context.interpretAtom
        modificationOutlookRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateModificationSetup, .stateModificationCalculation,
        .stateModificationRequirements,
        .deriveConditionalRepair, .retainTriggerObligation,
        .retainParticleProductionOmission,
        .retainModificationObligation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateModificationSetup
        .modificationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateModificationCalculation
        .modificationCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateModificationRequirements
        .modificationRequirements (by decide) requirementsClaim
    · apply certifyPremiseAwareStep context .deriveConditionalRepair
        [.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation]
          .conditionalRepair (by decide)
      intro premises
      have nonviableFromPremises := atomOfPremise context
        [.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation]
          premises .nonviableOriginalScenario .originalScenarioNonviable
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation]
          premises .modificationSetup .modificationSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation]
          premises .modificationCalculation .modificationAssessment
            (by simp) (by rfl)
      rcases setupFromPremises with ⟨sharp, candidate⟩
      have result := calculationFromPremises nonviableFromPremises sharp
        candidate
      exact atomClaim context .conditionalRepair .conditionalUniformBubbleExit
        (by rfl) ⟨result.1, result.2.1, result.2.2.1⟩
    · apply certifyPremiseAwareStep context .retainTriggerObligation
        [.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation]
          .triggerOpen (by decide)
      intro premises
      have nonviableFromPremises := atomOfPremise context
        [.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation]
          premises .nonviableOriginalScenario .originalScenarioNonviable
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation]
          premises .modificationSetup .modificationSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation]
          premises .modificationCalculation .modificationAssessment
            (by simp) (by rfl)
      rcases setupFromPremises with ⟨sharp, candidate⟩
      have result := calculationFromPremises nonviableFromPremises sharp
        candidate
      exact atomClaim context .triggerOpen .requiredTriggerUnestablished
        (by rfl) result.2.2.2.1
    · apply certifyPremiseAwareStep context
        .retainParticleProductionOmission
        [.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation]
          .particleProductionOpen (by decide)
      intro premises
      have nonviableFromPremises := atomOfPremise context
        [.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation]
          premises .nonviableOriginalScenario .originalScenarioNonviable
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation]
          premises .modificationSetup .modificationSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation]
          premises .modificationCalculation .modificationAssessment
            (by simp) (by rfl)
      rcases setupFromPremises with ⟨sharp, candidate⟩
      have result := calculationFromPremises nonviableFromPremises sharp
        candidate
      exact atomClaim context .particleProductionOpen
        .omittedParticleProduction (by rfl)
        ⟨result.2.2.2.2.1, result.2.2.2.2.2⟩
    · apply certifyPremiseAwareStep context .retainModificationObligation
        [.modificationRequirements, .triggerOpen, .particleProductionOpen]
          .modificationOpen (by decide)
      intro premises
      have requirementsFromPremises := atomOfPremise context
        [.modificationRequirements, .triggerOpen, .particleProductionOpen]
          premises .modificationRequirements
            .modificationEstablishmentRequirements (by simp) (by rfl)
      have triggerFromPremises := atomOfPremise context
        [.modificationRequirements, .triggerOpen, .particleProductionOpen]
          premises .triggerOpen .requiredTriggerUnestablished
            (by simp) (by rfl)
      have particleFromPremises := atomOfPremise context
        [.modificationRequirements, .triggerOpen, .particleProductionOpen]
          premises .particleProductionOpen .omittedParticleProduction
            (by simp) (by rfl)
      have triggerObstruction :=
        context.framework.missing_required_trigger_blocks_established_modification
          context.initial context.phase requirementsFromPremises
            triggerFromPremises
      have particleObstruction :=
        context.framework
          |>.omitted_relevant_particle_production_blocks_established_modification
            context.initial context.phase requirementsFromPremises
              particleFromPremises.1 particleFromPremises.2
      exact atomClaim context .modificationOpen .viableModificationOpen
        (by rfl)
        ⟨(And.intro triggerObstruction particleObstruction).1,
          triggerFromPremises, particleFromPremises.1,
          particleFromPremises.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds modificationOutlookRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.gracefulExit, .falseVacuumMechanism, .entropyResolution]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact exitCertificate
    · exact vacuumCertificate
    · exact entropyCertificate
  exact certifyRoute context .modificationOutlook modificationOutlookRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (standardSetup : context.interpretAtom .standardModelSetup)
    (standardCalculation :
      context.framework.StandardProblemsCalculation context.initial)
    (problemIdentification :
      context.framework.StandardProblemTargetIdentification context.initial)
    (entropySetup : context.interpretAtom .entropyIncreaseSetup)
    (entropyCalculation :
      context.framework.EntropyResolutionCalculation context.initial)
    (vacuumSetup : context.interpretAtom .falseVacuumSetup)
    (vacuumCalculation :
      context.framework.FalseVacuumMechanismCalculation
        context.initial context.phase context.rate)
    (nucleationSetup : context.interpretAtom .actualNucleationSetup)
    (poissonProcess : context.interpretAtom .actualPoissonBirthProcess)
    (nucleationIntegration : context.interpretAtom .actualNucleationIntegration)
    (retainedSetup : context.interpretAtom .retainedNucleationSetup)
    (retainedProcess : context.interpretAtom .retainedNucleationProcess)
    (retainedCalculation : context.interpretAtom .retainedNucleationCalculation)
    (tunnelingCalculation : context.interpretAtom .tunnelingNucleationFormula)
    (patchSetup : context.interpretAtom .localPatchSetup)
    (smoothingInputs : context.interpretAtom .localSmoothingInputs)
    (patchCalculation :
      context.framework.LocalPatchCalculation context.initial context.region)
    (chargeSetup : context.interpretAtom .conservedQuantitySetup)
    (dilutionCalculation :
      context.framework.ConservedQuantityDilutionForPhase
        context.quantity context.initial context.phase)
    (baryonSetup : context.interpretAtom .baryonRecoverySetup)
    (baryonCalculation :
      context.framework.BaryonRecoveryCalculation context.initial)
    (monopoleSetup : context.interpretAtom .monopoleSetup)
    (monopoleCalculation :
      context.interpretAtom .monopoleProductionCalculation)
    (rateUncertainty :
      context.interpretAtom .nucleationRateModelUncertainty)
    (exitSetup : context.interpretAtom .gracefulExitSetup)
    (integratedApproximation : context.interpretAtom .integratedNucleationApproximation)
    (spatialAveraging : context.interpretAtom .selectedSpatialAveraging)
    (percolationExpectation :
      context.framework.PercolationRegimeAssessment
        context.initial context.phase context.rate)
    (percolationCalculation :
      context.framework.PercolationCalculation
        context.initial context.phase context.rate)
    (clusterCalculation :
      context.framework.ClusterThermalizationCalculation
        context.initial context.phase)
    (exitCalculation :
      context.framework.GracefulExitAssessment context.initial context.phase)
    (modificationSetup : context.interpretAtom .modificationSetup)
    (modificationCalculation :
      context.framework.ModificationAssessment
        context.initial context.phase context.rate)
    (modificationRequirements :
      context.framework.ViableModificationEstablishmentRequirements
        context.initial context.phase) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have standardCertificate :=
    standard_problems_route_is_semantically_realized context standardSetup
      standardCalculation problemIdentification
  have entropyCertificate :=
    entropy_resolution_route_is_semantically_realized context entropySetup
      entropyCalculation
  have vacuumCertificate :=
    false_vacuum_mechanism_route_is_semantically_realized context
      entropyCertificate vacuumSetup vacuumCalculation nucleationSetup poissonProcess
      nucleationIntegration retainedSetup retainedProcess retainedCalculation tunnelingCalculation
  have patchCertificate :=
    local_patch_route_is_semantically_realized context entropyCertificate
      vacuumCertificate patchSetup smoothingInputs patchCalculation
  have chargesCertificate :=
    conserved_quantities_route_is_semantically_realized context
      entropyCertificate vacuumCertificate chargeSetup dilutionCalculation
        baryonSetup baryonCalculation
  have monopolesCertificate :=
    monopoles_route_is_semantically_realized context monopoleSetup
      monopoleCalculation rateUncertainty
  have exitCertificate :=
    graceful_exit_route_is_semantically_realized context entropyCertificate
      vacuumCertificate exitSetup integratedApproximation spatialAveraging percolationExpectation
        percolationCalculation clusterCalculation exitCalculation
  have outlookCertificate :=
    modification_outlook_route_is_semantically_realized context
      entropyCertificate vacuumCertificate exitCertificate
        modificationSetup modificationCalculation modificationRequirements
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.standardProblems, .entropyResolution, .falseVacuumMechanism,
      .localPatch, .conservedQuantities, .monopoles, .gracefulExit,
      .modificationOutlook]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact standardCertificate
  · exact entropyCertificate
  · exact vacuumCertificate
  · exact patchCertificate
  · exact chargesCertificate
  · exact monopolesCertificate
  · exact exitCertificate
  · exact outlookCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (standardSetup : context.interpretAtom .standardModelSetup)
    (standardCalculation :
      context.framework.StandardProblemsCalculation context.initial)
    (problemIdentification :
      context.framework.StandardProblemTargetIdentification context.initial)
    (entropySetup : context.interpretAtom .entropyIncreaseSetup)
    (entropyCalculation :
      context.framework.EntropyResolutionCalculation context.initial)
    (vacuumSetup : context.interpretAtom .falseVacuumSetup)
    (vacuumCalculation :
      context.framework.FalseVacuumMechanismCalculation
        context.initial context.phase context.rate)
    (nucleationSetup : context.interpretAtom .actualNucleationSetup)
    (poissonProcess : context.interpretAtom .actualPoissonBirthProcess)
    (nucleationIntegration : context.interpretAtom .actualNucleationIntegration)
    (retainedSetup : context.interpretAtom .retainedNucleationSetup)
    (retainedProcess : context.interpretAtom .retainedNucleationProcess)
    (retainedCalculation : context.interpretAtom .retainedNucleationCalculation)
    (tunnelingCalculation : context.interpretAtom .tunnelingNucleationFormula)
    (patchSetup : context.interpretAtom .localPatchSetup)
    (smoothingInputs : context.interpretAtom .localSmoothingInputs)
    (patchCalculation :
      context.framework.LocalPatchCalculation context.initial context.region)
    (chargeSetup : context.interpretAtom .conservedQuantitySetup)
    (dilutionCalculation :
      context.framework.ConservedQuantityDilutionForPhase
        context.quantity context.initial context.phase)
    (baryonSetup : context.interpretAtom .baryonRecoverySetup)
    (baryonCalculation :
      context.framework.BaryonRecoveryCalculation context.initial)
    (monopoleSetup : context.interpretAtom .monopoleSetup)
    (monopoleCalculation :
      context.interpretAtom .monopoleProductionCalculation)
    (rateUncertainty :
      context.interpretAtom .nucleationRateModelUncertainty)
    (exitSetup : context.interpretAtom .gracefulExitSetup)
    (integratedApproximation : context.interpretAtom .integratedNucleationApproximation)
    (spatialAveraging : context.interpretAtom .selectedSpatialAveraging)
    (percolationExpectation :
      context.framework.PercolationRegimeAssessment
        context.initial context.phase context.rate)
    (percolationCalculation :
      context.framework.PercolationCalculation
        context.initial context.phase context.rate)
    (clusterCalculation :
      context.framework.ClusterThermalizationCalculation
        context.initial context.phase)
    (exitCalculation :
      context.framework.GracefulExitAssessment context.initial context.phase)
    (modificationSetup : context.interpretAtom .modificationSetup)
    (modificationCalculation :
      context.framework.ModificationAssessment
        context.initial context.phase context.rate)
    (modificationRequirements :
      context.framework.ViableModificationEstablishmentRequirements
        context.initial context.phase) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context standardSetup
    standardCalculation problemIdentification entropySetup entropyCalculation
      vacuumSetup vacuumCalculation nucleationSetup poissonProcess nucleationIntegration
        retainedSetup retainedProcess retainedCalculation tunnelingCalculation patchSetup smoothingInputs
        patchCalculation chargeSetup dilutionCalculation baryonSetup
          baryonCalculation monopoleSetup monopoleCalculation rateUncertainty
            exitSetup integratedApproximation spatialAveraging percolationExpectation percolationCalculation
              clusterCalculation exitCalculation modificationSetup
                modificationCalculation modificationRequirements

end SemanticContext

end PhysicsLogic.Papers.Guth1981
